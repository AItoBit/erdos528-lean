# Erdős 528: known limit-existence theorem

**This does not solve Erdős 528.** The problem asks to determine the connective
constants. This project formalizes the known theorem that the limit exists,
using a finite signed-direction encoding, submultiplicativity, and Fekete's lemma.
The complete limit-existence proof passed [kernel verification and axiom
checks](https://github.com/AItoBit/erdos528-lean/actions/runs/38033406343).
Its main declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.
An independent AI audit checked the statement, prefix/suffix injection, positivity,
and logarithmic limit argument.

Sources:
- [Erdős 528](https://www.erdosproblems.com/528)
- Hammersley and Morton, *Poor man's Monte Carlo*, J. Roy. Statist. Soc. Ser. B
  (1954), 23–38; discussion 61–75.
- [Grimmett–Li, §1.1](https://arxiv.org/html/1704.05884v2), which records the
  submultiplicativity argument and explains that the square-grid value is unknown.

Lean and Mathlib: 4.33.1. Run `lake exe cache get`, `lake --wfail build Erdos528`,
then `lake env lean PrintAxioms.lean`. CI checks that the final declarations use
only `propext`, `Classical.choice`, and `Quot.sound`.

Developed with AI assistance using the Erdős Research Lab plugin. No claim of a
new mathematical result is made.

## Palomar package

This branch ports the existing proof to Lean/Mathlib 4.35.0-rc2 (Mathlib
commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`). The earlier audit above
refers to the old Lean/Mathlib 4.33.1 revision. The statement of
`Erdos528.erdos_528.variants.limit_exists` is in `Challenge.lean`;
`Solution.lean` exports the proof in `Erdos528.lean`. The
`comparator.json` selects only the limit-existence theorem.

The proof splits each self-avoiding walk into a prefix and a translated
suffix, giving an injection into the product of the shorter walk sets.
A straight walk makes the counts positive. Applying Fekete's lemma to
their logarithms and exponentiating proves convergence. No connective
constant is evaluated, and no new mathematical result is claimed.

Reproduce with:

```sh
lake exe cache get Mathlib.Algebra.BigOperators.Fin Mathlib.Data.Finset.Card Mathlib.Analysis.Subadditive Mathlib.Analysis.SpecialFunctions.Pow.Real
lake --wfail build Solution
lake build Challenge
lake env lean Fidelity.lean
lake env lean PrintAxioms.lean
lake comparator --config comparator.json
```

The Challenge's one intentional placeholder is not used by the Solution.
`Fidelity.lean` checks the same theorem with independent copies of the walk
definitions. The selected Solution theorem uses only `propext`,
`Classical.choice`, and `Quot.sound`.
