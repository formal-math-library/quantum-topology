/-
Functions that wind around the origin.
-/
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.Separation.Lemmas

/-!
# Functions that wind around the origin

* `HeegaardFloer.ModelDisk.neg_pi_div_two_le_pi_div_two`: the number `-(π / 2)` is at most `π / 2`.
* `HeegaardFloer.ModelDisk.pi_div_two_le_three_pi_div_two`: the number `π / 2` is at most `3  π /
  2`.
-/

noncomputable section

namespace HeegaardFloer

namespace ModelDisk

open Set Metric Complex

open scoped Real ComplexConjugate

/-- The function `g` *winds `n` times* around the origin along the unit circle: there are
continuous real functions `ϑ₁` on `[-π/2, π/2]` and `ϑ₂` on `[π/2, 3π/2]` with
`exp (i ϑ t) = g (exp (i t)) / |g (exp (i t))|` whose increases along the two intervals add up
to `2 π n`.  In particular `g` has no zeros on the circle. -/
def HasWinding (g : ℂ → ℂ) (n : ℤ) : Prop :=
  ∃ ϑ₁ ϑ₂ : ℝ → ℝ, ContinuousOn ϑ₁ (Icc (-(π / 2)) (π / 2)) ∧
    ContinuousOn ϑ₂ (Icc (π / 2) (3 * π / 2)) ∧
    (∀ t ∈ Icc (-(π / 2)) (π / 2),
      Complex.exp (ϑ₁ t * I) = g (Complex.exp (t * I)) / ‖g (Complex.exp (t * I))‖) ∧
    (∀ t ∈ Icc (π / 2) (3 * π / 2),
      Complex.exp (ϑ₂ t * I) = g (Complex.exp (t * I)) / ‖g (Complex.exp (t * I))‖) ∧
    (ϑ₁ (π / 2) - ϑ₁ (-(π / 2))) + (ϑ₂ (3 * π / 2) - ϑ₂ (π / 2)) = 2 * π * n

/-- The number `-(π / 2)` is at most `π / 2`. -/
theorem neg_pi_div_two_le_pi_div_two : -(π / 2) ≤ π / 2 := neg_le_self
    (div_nonneg Real.pi_pos.le zero_le_two)

/-- The number `π / 2` is at most `3 * π / 2`. -/
theorem pi_div_two_le_three_pi_div_two : π / 2 ≤ 3 * π / 2 := by linarith [Real.pi_pos]

end ModelDisk

end HeegaardFloer
