/-
Copyright 2026 AItoBit.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Solution

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Erdős Problem 528: existence of the connective constant

The target is the known existence theorem for every positive dimension.
It does not determine the value in any dimension.
-/

namespace StatementAudit
/-- A signed coordinate direction in $\mathbb Z^k$. -/
abbrev Direction (k : ℕ) := Fin k × Bool

/-- The unit displacement associated with a signed coordinate direction. -/
def displacement {k : ℕ} (d : Direction k) : Fin k → ℤ :=
  fun i => if i = d.1 then if d.2 then 1 else -1 else 0

/-- The $n+1$ visited vertices of a direction word of length $n$, starting at zero. -/
def vertices {k n : ℕ} (w : Fin n → Direction k) (t : Fin (n + 1)) : Fin k → ℤ :=
  ∑ j : Fin n, if j.val < t.val then displacement (w j) else 0

/-- A direction word is self-avoiding when all its visited vertices are distinct. -/
def IsSelfAvoiding {k n : ℕ} (w : Fin n → Direction k) : Prop :=
  Function.Injective (vertices w)

instance {k n : ℕ} (w : Fin n → Direction k) : Decidable (IsSelfAvoiding w) :=
  inferInstanceAs (Decidable (Function.Injective (vertices w)))

/-- The number of self-avoiding walks of $n$ steps from the origin in $\mathbb Z^k$.
Each walk is encoded by its sequence of signed coordinate directions. -/
def walkCount (n k : ℕ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Direction k => IsSelfAvoiding w)).card

/-- The positive-dimensional self-avoiding walk connective constant exists. -/
theorem erdos_528.variants.limit_exists (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, Filter.Tendsto (fun n : ℕ => (walkCount n k : ℝ) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds C) :=
  Erdos528.erdos_528.variants.limit_exists k hk

end StatementAudit
