import Canon.Lemmas.ColoredJones.Invariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.MortonSum
import Canon.Published3.ColoredJones.MortonSum

/-!
# Morton's sum for torus knots

The proofs on torus knots use Morton's sum without the denominator `A² - A⁻²`, and their index of
summation runs in the opposite direction in the first of the two terms.

## Main results

* `Published3.Links.mortonSum_eq`: the sum of the proofs is `A² - A⁻²` times the official one.
-/

open LaurentPolynomial Finset

namespace Published3.Links

open Canon.TorusKnotJones (weightAt weightAt_reflect)

/-- **Morton's sum of the proofs** is `A² - A⁻²` times the official sum. -/
theorem mortonSum_eq (p q : ℤ) (n : ℕ) :
    Canon.TorusKnotJones.mortonSum p q n = (T 2 - T (-2)) * mortonSum p q n := by
  have key (m : ℤ) : (T 2 - T (-2)) * (T (p * q * m ^ 2 - 2 * p * m) *
      QuantumGroup.qInt ColoredJones.v (1 - q * m)) =
      T (p * q * m ^ 2 + 2 * (p + q) * -m + 2) - T (p * q * m ^ 2 + 2 * (q - p) * m - 2) := by
    rw [mul_left_comm, ← ColoredJones.brace_eq_qInt, ColoredJones.brace, mul_sub, ← T_add, ← T_add]
    congr 2 <;> ring
  rw [Canon.TorusKnotJones.mortonSum, mortonSum, mul_left_comm]
  refine congrArg₂ (· * ·) (congrArg T (by ring)) ?_
  rw [mul_sum, sum_sub_distrib, ← sum_range_reflect, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [weightAt_reflect (mem_range.1 hj), neg_sq]
  exact (key (weightAt n j)).symm

end Published3.Links
