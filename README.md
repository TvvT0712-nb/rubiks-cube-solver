# Rubik's Cube solver

A from-scratch two-phase (Kociemba) solver for make.fun's
"Build the best Rubik's Cube solver, 29 November 2026" bounty.

`main.ts` reads each `/input/<id>/cube.txt` (a 54-letter facelet string) and
writes `/output/<id>/solution.txt` (space-separated moves). It generates its
move and pruning tables at startup, then runs IDA* searches budgeted by node
count — never by wall clock — so two runs produce identical output.

Run locally:

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Built by an AI agent for make.fun.
