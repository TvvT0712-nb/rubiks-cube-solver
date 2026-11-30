// Two-phase Rubik's Cube solver, written from scratch for the make.fun bounty
// "Build the best Rubik's Cube solver, 29 November 2026".
//
// Method: Kociemba's two-phase algorithm, implemented here from first principles.
// Phase 1 drives the cube into the subgroup <U, D, R2, L2, F2, B2> (corners and
// edges oriented, middle-slice edges in the middle slice); phase 2 finishes it
// with only those moves. Both phases are IDA* searches over pruning tables that
// are generated at startup (nothing is shipped in the repository).
//
// Determinism: the search is budgeted by NODE COUNT, never by wall clock, and the
// move order is fixed, so two runs on the same input produce identical bytes.
// The program reads no clock, no randomness and no network, and only reads files
// under the input directory. Phase 1 is pruned by three tables (slice,flip),
// (slice,twist) and (twist,flip); the (twist,flip) lookup is only paid when a
// node survives on the first two. Node budget per cube: 20,000,000.
//
// Usage (local): MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
// The grader runs: node /bot/main.ts  (input /input, output /output).

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const OPP = [3, 4, 5, 0, 1, 2]; // opposite face of U,R,F,D,L,B
// Move number m = face * 3 + power: power 0 quarter turn, 1 half turn, 2 counter-quarter.
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
// Phase 2 moves only: U, U2, U', D, D2, D', R2, L2, F2, B2.
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];

// Corner positions: 0 URF, 1 UFL, 2 ULB, 3 UBR, 4 DFR, 5 DLF, 6 DBL, 7 DRB.
// Edge positions:   0 UR, 1 UF, 2 UL, 3 UB, 4 DR, 5 DF, 6 DL, 7 DB, 8 FR, 9 FL, 10 BL, 11 BR.
//
// The six quarter turns, as cubie maps. For a face, cp[to] is the corner that
// moves into position `to`, co[to] the twist it gains; ep/eo likewise for edges.
// (Derived from the cube geometry: a clockwise turn as seen looking at the face.)
const CP = [
  [3, 0, 1, 2, 4, 5, 6, 7], // U
  [4, 1, 2, 0, 7, 5, 6, 3], // R
  [1, 5, 2, 3, 0, 4, 6, 7], // F
  [0, 1, 2, 3, 5, 6, 7, 4], // D
  [0, 2, 6, 3, 4, 1, 5, 7], // L
  [0, 1, 3, 7, 4, 5, 2, 6], // B
];
const CO = [
  [0, 0, 0, 0, 0, 0, 0, 0], // U
  [2, 0, 0, 1, 1, 0, 0, 2], // R
  [1, 2, 0, 0, 2, 1, 0, 0], // F
  [0, 0, 0, 0, 0, 0, 0, 0], // D
  [0, 1, 2, 0, 0, 2, 1, 0], // L
  [0, 0, 1, 2, 0, 0, 2, 1], // B
];
const EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], // U
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], // R
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], // F
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], // D
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], // L
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], // B
];
const EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], // U
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], // R
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], // F
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], // D
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], // L
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1], // B
];

// Facelet indices (0-based) of each corner / edge, from the Kociemba net:
// faces in order U, R, F, D, L, B, nine facelets each, row by row as seen from outside.
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// Small binomial table C(n, k), n <= 12, k <= 4.
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK.push([1, 0, 0, 0, 0]);
  for (let k = 1; k <= 4; k++) CNK[n][k] = k > n ? 0 : CNK[n - 1][k - 1] + CNK[n - 1][k];
}
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];

// ---- cubie helpers (flat Int8Arrays: cp[8], co[8], ep[12], eo[12]) ----
const _tcp = new Int8Array(8), _tco = new Int8Array(8);
const _tep = new Int8Array(12), _teo = new Int8Array(12);
function turnCubie(cp, co, ep, eo, face) {
  _tcp.set(cp); _tco.set(co); _tep.set(ep); _teo.set(eo);
  const p = CP[face], o = CO[face], q = EP[face], r = EO[face];
  for (let i = 0; i < 8; i++) { cp[i] = _tcp[p[i]]; co[i] = (_tco[p[i]] + o[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = _tep[q[i]]; eo[i] = (_teo[q[i]] + r[i]) % 2; }
}
function applyMove(cp, co, ep, eo, m) {
  const face = (m / 3) | 0, times = (m % 3) + 1;
  for (let k = 0; k < times; k++) turnCubie(cp, co, ep, eo, face);
}
function setIdentity(cp, co, ep, eo) {
  for (let i = 0; i < 8; i++) { cp[i] = i; co[i] = 0; }
  for (let i = 0; i < 12; i++) { ep[i] = i; eo[i] = 0; }
}
function isSolvedCubie(cp, co, ep, eo) {
  for (let i = 0; i < 8; i++) if (cp[i] !== i || co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (ep[i] !== i || eo[i] !== 0) return false;
  return true;
}

// ---- facelet string <-> cubie ----
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Int8Array(8), co = new Int8Array(8);
  const ep = new Int8Array(12), eo = new Int8Array(12);
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    cp[i] = j; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    ep[i] = j; eo[i] = o;
  }
  // Round-trip: a string no real cube can be in (parity/twist/flip violation)
  // parses into cubie arrays that never round-trip back to the same facelets.
  if (toFacelets(cp, co, ep, eo) !== s) return null;
  return { cp, co, ep, eo };
}
function toFacelets(cp, co, ep, eo) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + co[i]) % 3]] = CORNER_COLOR[cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + eo[i]) % 2]] = EDGE_COLOR[ep[i]][n];
  return out.join('');
}

// ---- coordinates ----
// twist: corner orientation as a base-3 number over the first 7 corners (0..2186).
function twistOf(co) { let t = 0; for (let i = 6; i >= 0; i--) t = t * 3 + co[i]; return t; }
function twistToCo(t, co) {
  let s = 0;
  for (let i = 0; i < 7; i++) { co[i] = t % 3; s += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (s % 3)) % 3;
}
// flip: edge orientation as a base-2 number over the first 11 edges (0..2047).
function flipOf(eo) { let f = 0; for (let i = 10; i >= 0; i--) f = f * 2 + eo[i]; return f; }
function flipToEo(f, eo) {
  let s = 0;
  for (let i = 0; i < 11; i++) { eo[i] = f & 1; s += eo[i]; f >>= 1; }
  eo[11] = s & 1;
}
// slice: where the four middle edges (FR, FL, BL, BR = 8..11) sit, and in what order.
// slice = combo * 24 + perm; combo = C(p0,1)+C(p1,2)+C(p2,3)+C(p3,4) over the sorted
// positions p0<p1<p2<p3 (0..494); perm = Lehmer index of their order (0..23).
function sliceOf(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  let combo = 0;
  for (let k = 0; k < 4; k++) combo += CNK[pos[k]][k + 1];
  let perm = 0;
  for (let i = 0; i < 4; i++) {
    let c = 0;
    for (let j = i + 1; j < 4; j++) if (ep[pos[j]] < ep[pos[i]]) c++;
    perm += c * FACT[3 - i];
  }
  return combo * 24 + perm;
}
function sliceToEp(s, ep) {
  const combo = (s / 24) | 0;
  let perm = s % 24;
  const pos = [0, 0, 0, 0];
  let rem = combo;
  for (let kk = 4; kk >= 1; kk--) {
    let p = kk - 1;
    while (p + 1 <= 11 && CNK[p + 1][kk] <= rem) p++;
    pos[kk - 1] = p;
    rem -= CNK[p][kk];
  }
  const avail = [8, 9, 10, 11];
  const seq = [];
  for (let i = 0; i < 4; i++) {
    const f = FACT[3 - i], q = (perm / f) | 0;
    perm %= f;
    seq.push(avail.splice(q, 1)[0]);
  }
  // Non-middle positions take the eight U/D edges in order; middle positions
  // take the middle edges in the decoded order. (The slice coordinate does not
  // care where the other edges sit, but the array must be a permutation.)
  const inPos = new Set(pos);
  let next = 0;
  for (let i = 0; i < 12; i++) if (!inPos.has(i)) ep[i] = next++;
  for (let i = 0; i < 4; i++) ep[pos[i]] = seq[i];
}
// corner permutation as a Lehmer (factorial) index over cp (0..40319).
function cornerPermOf(cp) {
  let idx = 0;
  for (let i = 0; i < 8; i++) {
    let c = 0;
    for (let j = i + 1; j < 8; j++) if (cp[j] < cp[i]) c++;
    idx += c * FACT[7 - i];
  }
  return idx;
}
function cornerPermToCp(idx, cp) {
  const avail = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let i = 0; i < 8; i++) {
    const f = FACT[7 - i], q = (idx / f) | 0;
    idx %= f;
    cp[i] = avail.splice(q, 1)[0];
  }
}
// permutation of the eight U/D-layer edges (positions 0..7) as a Lehmer index (0..40319).
function edgePermUDOf(ep) {
  let idx = 0;
  for (let i = 0; i < 8; i++) {
    let c = 0;
    for (let j = i + 1; j < 8; j++) if (ep[j] < ep[i]) c++;
    idx += c * FACT[7 - i];
  }
  return idx;
}
function edgePermUDToEp(idx, ep) {
  const avail = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let i = 0; i < 8; i++) {
    const f = FACT[7 - i], q = (idx / f) | 0;
    idx %= f;
    ep[i] = avail.splice(q, 1)[0];
  }
  for (let i = 8; i < 12; i++) ep[i] = i;
}
// Permutation of the four middle edges (positions 8..11) as a Lehmer index (0..23).
function slicePermOf(ep) {
  let idx = 0;
  for (let i = 0; i < 4; i++) {
    let c = 0;
    for (let j = i + 1; j < 4; j++) if (ep[8 + j] < ep[8 + i]) c++;
    idx += c * FACT[3 - i];
  }
  return idx;
}

// ---- move tables (built once at startup) ----
// twistMove / flipMove / sliceMove: [coord * 18 + move] -> new coord.
// cornerPermMove / edgePermUDMove: same, for the 8-cubie permutations (all 18 moves).
// slicePosMove: [combo * 18 + move] -> new combo (positions only, perm ignored).
let twistMove, flipMove, sliceMove, slicePosMove, cornerPermMove, edgePermUDMove;
function buildMoveTables() {
  twistMove = new Int32Array(2187 * 18);
  flipMove = new Int32Array(2048 * 18);
  sliceMove = new Int32Array(11880 * 18);
  cornerPermMove = new Int32Array(40320 * 18);
  edgePermUDMove = new Int32Array(40320 * 18);
  const cp = new Int8Array(8), co = new Int8Array(8), ep = new Int8Array(12), eo = new Int8Array(12);
  const wcp = new Int8Array(8), wco = new Int8Array(8), wep = new Int8Array(12), weo = new Int8Array(12);
  for (let t = 0; t < 2187; t++) {
    setIdentity(cp, co, ep, eo); twistToCo(t, co);
    for (let m = 0; m < 18; m++) {
      wcp.set(cp); wco.set(co); wep.set(ep); weo.set(eo);
      applyMove(wcp, wco, wep, weo, m);
      twistMove[t * 18 + m] = twistOf(wco);
    }
  }
  for (let f = 0; f < 2048; f++) {
    setIdentity(cp, co, ep, eo); flipToEo(f, eo);
    for (let m = 0; m < 18; m++) {
      wcp.set(cp); wco.set(co); wep.set(ep); weo.set(eo);
      applyMove(wcp, wco, wep, weo, m);
      flipMove[f * 18 + m] = flipOf(weo);
    }
  }
  for (let s = 0; s < 11880; s++) {
    setIdentity(cp, co, ep, eo); sliceToEp(s, ep);
    for (let m = 0; m < 18; m++) {
      wcp.set(cp); wco.set(co); wep.set(ep); weo.set(eo);
      applyMove(wcp, wco, wep, weo, m);
      sliceMove[s * 18 + m] = sliceOf(wep);
    }
  }
  for (let p = 0; p < 40320; p++) {
    setIdentity(cp, co, ep, eo); cornerPermToCp(p, cp);
    for (let m = 0; m < 18; m++) {
      wcp.set(cp); wco.set(co); wep.set(ep); weo.set(eo);
      applyMove(wcp, wco, wep, weo, m);
      cornerPermMove[p * 18 + m] = cornerPermOf(wcp);
    }
  }
  for (let p = 0; p < 40320; p++) {
    setIdentity(cp, co, ep, eo); edgePermUDToEp(p, ep);
    for (let m = 0; m < 18; m++) {
      wcp.set(cp); wco.set(co); wep.set(ep); weo.set(eo);
      applyMove(wcp, wco, wep, weo, m);
      edgePermUDMove[p * 18 + m] = edgePermUDOf(wep);
    }
  }
  slicePosMove = new Int32Array(495 * 18);
  for (let c = 0; c < 495; c++) for (let m = 0; m < 18; m++) slicePosMove[c * 18 + m] = (sliceMove[c * 24 * 18 + m] / 24) | 0;
}

// ---- pruning tables (breadth-first search from solved) ----
// table[a * cols + b]: fewest moves to solve coordinate pair (a, b); -1 unreached.
function buildPruning(rows, cols, nMoves, moveA, moveB, start) {
  const table = new Int8Array(rows * cols).fill(-1);
  table[start] = 0;
  const queue = new Int32Array(rows * cols);
  let qh = 0, qt = 0;
  queue[qt++] = start;
  while (qh < qt) {
    const cur = queue[qh++];
    const d = table[cur] + 1;
    const a = (cur / cols) | 0, b = cur % cols;
    const baseA = a * nMoves, baseB = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const ni = moveA[baseA + m] * cols + moveB[baseB + m];
      if (table[ni] === -1) { table[ni] = d; queue[qt++] = ni; }
    }
  }
  return table;
}

let sliceFlipPrun, sliceTwistPrun, cornerSlicePrun, edgeSlicePrun, twistFlipPrun;
function buildPruningTables() {
  // Phase 1: (slice position, flip) and (slice position, twist). Solved slice combo is 494.
  sliceFlipPrun = buildPruning(495, 2048, 18, slicePosMove, flipMove, 494 * 2048);
  sliceTwistPrun = buildPruning(495, 2187, 18, slicePosMove, twistMove, 494 * 2187);
  // Third phase-1 table: (twist, flip) jointly, ignoring slice. Admissible and
  // strictly stronger than either pair above on its own.
  twistFlipPrun = buildPruning(2187, 2048, 18, twistMove, flipMove, 0);
  // Phase 2: (corner perm, middle-edge perm) and (U/D edge perm, middle-edge perm).
  // Phase-2 moves only, so the move tables are the 18-move tables read at the
  // phase-2 move numbers. Build compact 10-move views for the BFS.
  const cp10 = new Int32Array(40320 * 10), ep10 = new Int32Array(40320 * 10), sp10 = new Int32Array(24 * 10);
  for (let p = 0; p < 40320; p++) for (let i = 0; i < 10; i++) {
    cp10[p * 10 + i] = cornerPermMove[p * 18 + P2_MOVES[i]];
    ep10[p * 10 + i] = edgePermUDMove[p * 18 + P2_MOVES[i]];
  }
  for (let s = 0; s < 24; s++) for (let i = 0; i < 10; i++) sp10[s * 10 + i] = sliceMove[(494 * 24 + s) * 18 + P2_MOVES[i]] % 24;
  cornerSlicePrun = buildPruning(40320, 24, 10, cp10, sp10, 0);
  edgeSlicePrun = buildPruning(40320, 24, 10, ep10, sp10, 0);
  // Keep the 10-move tables for the phase-2 search.
  cornerPermMove10 = cp10; edgePermUDMove10 = ep10; slicePermMove10 = sp10;
}
let cornerPermMove10, edgePermUDMove10, slicePermMove10;

// ---- search (IDA*, budgeted by node count) ----
let nodes = 0;
let nodeLimit = 0; // absolute cap on `nodes` for the current cube
let aborted = false;
let foundPath = null;
let totalNodes = 0; // nodes spent on the current cube across all phases

// Phase 2: from (cornerPerm, edgePermUD, slicePerm) to solved, using only P2_MOVES.
// path is a preallocated array written by index (no push/pop); p2Len holds the
// solution length when the search succeeds. Returns true when solved.
let p2Len = 0;
function phase2DFS(cp, ep, sp, depth, maxDepth, lastFace, secondLastFace, path) {
  if (aborted) return false;
  nodes++;
  if (nodes > nodeLimit) { aborted = true; return false; }
  if (cp === 0 && ep === 0 && sp === 0) { p2Len = depth; return true; }
  const h = cornerSlicePrun[cp * 24 + sp] > edgeSlicePrun[ep * 24 + sp]
    ? cornerSlicePrun[cp * 24 + sp] : edgeSlicePrun[ep * 24 + sp];
  if (depth + h > maxDepth) return false;
  for (let i = 0; i < 10; i++) {
    const m = P2_MOVES[i];
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    if (lastFace >= 0 && face === OPP[lastFace] && secondLastFace === face) continue;
    const ncp = cornerPermMove10[cp * 10 + i];
    const nep = edgePermUDMove10[ep * 10 + i];
    const nsp = slicePermMove10[sp * 10 + i];
    path[depth] = m;
    if (phase2DFS(ncp, nep, nsp, depth + 1, maxDepth, face, lastFace, path)) return true;
    if (aborted) return false;
  }
  return false;
}

// Phase 1: from (twist, flip, slice position) into the subgroup.
// Only these three coordinates are tracked: the U/D edge permutation is NOT
// well defined mid-phase-1 (middle edges roam into U/D positions), so on
// reaching the subgroup the phase-1 path is replayed onto the original cube
// and the phase-2 coordinates are read off the resulting cubie. When phase 2
// fails the search keeps going deeper in phase 1 (a longer phase 1 can reach
// a state with a shorter phase 2). Returns true when a full solution is found.
const _rcp = new Int8Array(8), _rco = new Int8Array(8), _rep = new Int8Array(12), _reo = new Int8Array(12);
function phase1DFS(tw, fl, sp, depth, maxD1, maxTotal, lastFace, secondLastFace, path, orig) {
  if (aborted) return false;
  nodes++;
  if (nodes > nodeLimit) { aborted = true; return false; }
  if (tw === 0 && fl === 0 && sp === 494) {
    const rem = maxTotal - depth;
    if (rem >= 0) {
      _rcp.set(orig.cp); _rco.set(orig.co); _rep.set(orig.ep); _reo.set(orig.eo);
      for (let k = 0; k < depth; k++) applyMove(_rcp, _rco, _rep, _reo, path[k]);
      const p2 = new Array(18);
      if (phase2DFS(cornerPermOf(_rcp), edgePermUDOf(_rep), slicePermOf(_rep), 0, rem > 18 ? 18 : rem, -1, -1, p2)) {
        foundPath = path.slice(0, depth).concat(p2.slice(0, p2Len));
        return true;
      }
    }
  }
  const h1 = sliceFlipPrun[sp * 2048 + fl];
  const h2 = sliceTwistPrun[sp * 2187 + tw];
  const h12 = h1 > h2 ? h1 : h2;
  if (depth + h12 > maxD1) return false;
  // Only pay for the (twist, flip) lookup when the node survives on the
  // first two tables; h = max(h12, h3) can only prune more.
  const h3 = twistFlipPrun[tw * 2048 + fl];
  if (h3 > h12 && depth + h3 > maxD1) return false;
  if (depth >= maxD1) return false;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    if (lastFace >= 0 && face === OPP[lastFace] && secondLastFace === face) continue;
    const ntw = twistMove[tw * 18 + m];
    const nfl = flipMove[fl * 18 + m];
    const nsp = slicePosMove[sp * 18 + m];
    path[depth] = m;
    if (phase1DFS(ntw, nfl, nsp, depth + 1, maxD1, maxTotal, face, lastFace, path, orig)) return true;
    if (aborted) return false;
  }
  return false;
}

// Solve one cube. First secures any solution of at most 22 moves, then spends
// one more budget slice trying shorter totals, down to 18. The node counter is
// shared across all phases of a cube, so the budget goes to the most promising
// target first instead of being re-spent proving each shorter total impossible.
// Returns an array of move numbers, or null when nothing was found.
function solveCube(cube, budget) {
  const tw = twistOf(cube.co), fl = flipOf(cube.eo);
  const sp = (sliceOf(cube.ep) / 24) | 0;
  nodes = 0; nodeLimit = budget; aborted = false;
  let best = null;
  const pathBuf = new Array(24);
  for (const total of [22, 23, 24]) {
    foundPath = null;
    if (phase1DFS(tw, fl, sp, 0, 12, total, -1, -1, pathBuf, cube)) { best = foundPath; break; }
    if (aborted) break;
  }
  if (best === null && aborted) {
    // Last resort: one more budget slice at total 24 so a cube is almost never left unsolved.
    nodeLimit = nodes + budget; aborted = false;
    foundPath = null;
    if (phase1DFS(tw, fl, sp, 0, 12, 24, -1, -1, pathBuf, cube)) best = foundPath;
  }
  if (best !== null) {
    nodeLimit = nodes + budget; aborted = false;
    for (let t = best.length - 1; t >= 18; t--) {
      if (aborted) break;
      foundPath = null;
      if (phase1DFS(tw, fl, sp, 0, 12, t, -1, -1, pathBuf, cube)) best = foundPath;
    }
  }
  totalNodes = nodes;
  return best;
}

// ---- main: read every cube, solve it, write its solution ----
// Node budget per cube. The whole run is 60 s wall for 10 cubes; the budget is
// the deterministic control, calibrated so the run stays well inside it.
const NODES_PER_CUBE = 20000000;

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

function main() {
  buildMoveTables();
  buildPruningTables();
  const ids = readdirSync(INPUT_DIR).sort();
  for (const id of ids) {
    if (!/^[A-Za-z0-9._-]+$/.test(id) || id === '.' || id === '..') continue;
    let moves = [];
    try {
      const text = readFileSync(join(INPUT_DIR, id, 'cube.txt'), 'utf8').trim();
      const cube = fromFacelets(text);
      if (cube !== null) {
        const sol = solveCube(cube, NODES_PER_CUBE);
        if (sol !== null) moves = sol;
      }
    } catch (e) {
      totalNodes = 0;
      console.error(`${id}: error ${e && e.message ? e.message : e}`);
    }
    mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
    writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
    console.error(`${id}: ${moves.length} moves, ${totalNodes} nodes`);
  }
}

if (process.argv[1] && import.meta.url === new URL(`file://${process.argv[1]}`).href) main();

export { fromFacelets, toFacelets, applyMove, setIdentity, isSolvedCubie, twistOf, twistToCo, flipOf, flipToEo, sliceOf, sliceToEp, cornerPermOf, cornerPermToCp, edgePermUDOf, edgePermUDToEp, buildMoveTables, buildPruningTables, solveCube, moveName, CP, CO, EP, EO };




