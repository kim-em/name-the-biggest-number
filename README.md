# name-the-biggest-number

Name the biggest natural number you can. This is a Lean reboot of
[Cody Roux's original Rocq competition](https://github.com/codyroux/name-the-biggest-number),
whose precedent and rules we gratefully follow. The initial `0 → 42` ladder follows his too.

## Contributing

Submit a PR that adds `Contenders/ContenderN.lean`, defining `contender_N : Nat` and
`contender_(N-1)_lt_contender_N : contender_(N-1) < contender_N`, then append its import
to `Contender.lean`. Earlier submissions are immutable. Passing PRs merge automatically;
CI checks the Lean code and the append-only submission format.

- Contenders must be constructive and computable in principle: no Busy Beavers or the like.
- No `axiom` and no `sorry`. Mathlib is welcome.
- A definition should elaborate in 15 seconds and its proof in one minute on a reasonable machine.
- Do not define a contender using any previous `contender_*`. This is not checked automatically.
  Obviously no internet points for being lame.
- No shenanigans. Particularly good shenanigans may earn an honorable mention.

Maintenance PRs, such as toolchain bumps, are the one exception to the append-only format.
A PR counts as maintenance only if it comes from a `toolchain/*` branch of this repository,
was opened and pushed by a maintainer (currently `kim-em`), and changes only `lean-toolchain`,
`lake-manifest.json`, the lakefile, the workflows, this README, or existing contender files.
Changes to contender files must be proof-only repairs needed for a new toolchain: statements and
defined numbers stay byte-identical, and the repair is credited to the original author in a comment.
Maintenance PRs are not auto-merged or auto-closed; a maintainer merges them once CI is green.
Every other PR goes through the usual submission checks.

## Lean toolchain

The project uses Lean and Mathlib v4.37.1. Build it with `lake build`.

This repository tracks stable Lean releases (not release candidates), with Mathlib on the
matching tag. It is kept current by an AI agent working for Kim Morrison; see
[kim-em/toolchain-bumps](https://github.com/kim-em/toolchain-bumps). Open submissions may need
to be rebased after a bump.
