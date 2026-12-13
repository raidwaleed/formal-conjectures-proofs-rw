# Formal Conjectures proofs (Raidh Shaaz Waleed)

Sorry-free Lean 4 (v4.36.0) / Mathlib proofs of twelve `research solved` statements from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures).
The proofs were first submitted inline in Formal Conjectures pull requests; the maintainers asked
for proofs longer than 25–50 lines to be hosted externally and registered on
[Palomar](https://palomar-registry.org/). This repository is that external home, laid out for a
single Palomar entry. Submissions go through https://submit.palomar-registry.org/.

| Formal Conjectures PR | Declaration | Proof module |
|---|---|---|
| [#10135](https://github.com/google-deepmind/formal-conjectures/pull/10135) | `Green22.green_22.variants.lower_nine` | `FormalConjecturesProofs/GreensOpenProblems/Green22LowerNine.lean` |
| [#10141](https://github.com/google-deepmind/formal-conjectures/pull/10141) | `Erdos1127.erdos_1127.variants.erdos_hajnal` | `FormalConjecturesProofs/ErdosProblems/Erdos1127.lean` |
| [#10137](https://github.com/google-deepmind/formal-conjectures/pull/10137) | `Erdos590.erdos_590.variants.ge_three_false` | `FormalConjecturesProofs/ErdosProblems/Erdos590GeThreeFalse.lean` |
| [#10138](https://github.com/google-deepmind/formal-conjectures/pull/10138) | `Erdos877.erdos_877.variants.cameron_erdos` | `FormalConjecturesProofs/ErdosProblems/Erdos877CameronErdos.lean` |
| [#10143](https://github.com/google-deepmind/formal-conjectures/pull/10143) | `WrittenOnTheWallII.GraphConjecture255.conjecture255.variants.fixed_total_domination_sharp` | `FormalConjecturesProofs/WrittenOnTheWallII/GraphConjecture255Sharp.lean` |
| [#10144](https://github.com/google-deepmind/formal-conjectures/pull/10144) | `Erdos762.erdos_762.variants.steiner` | `FormalConjecturesProofs/ErdosProblems/Erdos762Steiner.lean` |
| [#10145](https://github.com/google-deepmind/formal-conjectures/pull/10145) | `WrittenOnTheWallII.GraphConjecture401a.conjecture401a` | `FormalConjecturesProofs/WrittenOnTheWallII/GraphConjecture401a.lean` |
| [#10146](https://github.com/google-deepmind/formal-conjectures/pull/10146) | `Erdos214.erdos_214.variants.egmrss` | `FormalConjecturesProofs/ErdosProblems/Erdos214.lean` |
| [#10149](https://github.com/google-deepmind/formal-conjectures/pull/10149) | `Erdos214.erdos_214.variants.juhasz_twelve_points` | `FormalConjecturesProofs/ErdosProblems/Erdos214.lean` |
| [#10147](https://github.com/google-deepmind/formal-conjectures/pull/10147) | `Erdos1100.erdos_1100.variants.erdos_tenenbaum_g` | `FormalConjecturesProofs/ErdosProblems/Erdos1100Tenenbaum.lean` |
| [#10148](https://github.com/google-deepmind/formal-conjectures/pull/10148) | `Erdos860.erdos_860.variants.erdos_selfridge_lower` | `FormalConjecturesProofs/ErdosProblems/Erdos860SelfridgeLower.lean` |
| [#10150](https://github.com/google-deepmind/formal-conjectures/pull/10150) | `Erdos1041.exists_connected_component_contains_two_roots` | `FormalConjecturesProofs/ErdosProblems/Erdos1041TwoRoots.lean` |

## Layout

- `Challenge.lean`: the twelve statements with `sorry`, importing only Mathlib. The statements and
  every definition they use are copied verbatim from Formal Conjectures at commit
  `3ec29122e751ba3cff96fdc3a82ac45673ea6336` (from the problem files and from
  `FormalConjecturesForMathlib`), under the same names.
- `Solution.lean`: re-exports the proof modules.
- `FormalConjecturesProofs/`: the proofs. `FormalConjecturesProofs/Shared/` holds copies of the
  `FormalConjecturesForMathlib` files the proofs import (`Geometry/2d.lean` is renamed
  `Geometry/Plane2D.lean`), adapted only as Lean 4.36 required: module paths, `public import`
  visibility, and two `Sym2` lemmas removed because Mathlib now has them.
- `comparator.json`: the twelve compared theorems; permitted axioms `propext`, `Quot.sound`,
  `Classical.choice`.
- `formalization.yaml`: Palomar / mathlib-initiative v0.4 metadata, with the mathematical
  sources of each result.
- `AxiomAudit.lean`: `#print axioms` for every compared theorem.
- `.github/workflows/palomar-preflight.yml`: Palomar's reusable submission workflow, run by hand.

## The results

1. **Green's Problem 22.** If every `r`-colouring (`r ≥ 1`) of `{1, …, N}` has `x, y ≥ 3` with
   `x + y` and `xy` the same colour, then `N ≥ 9`. Elementary: `xy ≥ 9`.
2. **Erdős Problem 1127 (Erdős–Hajnal).** If `ℵ₁ < 𝔠`, `ℝ` is not a countable union of sets each
   with pairwise distinct distances.
3. **Erdős Problem 590 (Specker 1957).** `¬ OrdinalCardinalRamsey (ω ^ n) (ω ^ n) 3` for `n ≥ 3`.
4. **Erdős Problem 877 (Cameron–Erdős 1990).** For all large `n`, `{1, …, n}` has more than
   `2^(n/4)` maximal sum-free subsets.
5. **WOWII Conjecture 255, sharpness.** For every `t ≥ 2` and `c > t/(t−1)` there is a connected
   graph with total domination number `t` and `t · max_e |N(e)| < c · |centres|`.
6. **Erdős Problem 762 (Steiner 2024).** Some finite graph has clique number 4, cochromatic
   number 4 and chromatic number 7 (here the complement of the circulant `C₁₃(1, 5)`).
7. **WOWII Conjecture 401a is false** (Zixuan He's 19-vertex counterexample).
8. **Erdős Problem 214 (EGMRSS 1975).** `3 ≤ k ≤ 10^12`.
9. **Erdős Problem 214 (Juhász 1979).** `¬ HasRedCopies 12`.
10. **Erdős Problem 1100 (Erdős–Tenenbaum 1989).** `g k ≤ 3 · (3 / 2^(2/3))^k`.
11. **Erdős Problem 860 (Erdős–Selfridge).** For every `ε > 0`, `(3 − ε) n ≤ h n` for infinitely
    many `n`.
12. **Erdős Problem 1041 (Erdős–Herzog–Piranian 1958).** A monic polynomial of degree `n ≥ 2` with
    all roots in the open unit disc has a connected subset of `{z : |f z| < 1}` containing at
    least two roots counted with multiplicity.

The sources and the relation of each proof to them are recorded in `formalization.yaml`.
Results 3, 4 and 12 are also proved, independently and with different code, in the registered
Palomar entries PALOMAR-2026-12-12-000038 and PALOMAR-2026-12-13-000001
(ChironTheCentaur/formal-conjectures-proofs), which also contains proofs of results 8, 9 and 11.

## Build and check

```bash
lake exe cache get
lake build                    # builds Challenge, Solution, the proofs and AxiomAudit
lake comparator               # Linux with bubblewrap; see `lake comparator --help`
```

Every compared theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Authorship and AI use

Author and maintainer: Raidh Shaaz Waleed ([@raidwaleed](https://github.com/raidwaleed)).
The proofs were developed with substantial help from AI coding agents (OpenAI Codex and Gemini
for the original Formal Conjectures pull requests; Claude for this Palomar packaging). All proofs
are checked by Lean's kernel.

## Licence

Apache-2.0 (see `LICENSE`), matching Formal Conjectures. Files under
`FormalConjecturesProofs/Shared/` and the definitions reproduced in `Challenge.lean` are copied
from Formal Conjectures (Copyright The Formal Conjectures Authors, Apache-2.0); the changes to the
shared files are listed under Layout.
