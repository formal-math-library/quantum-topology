import Canon.KnotResurgence.QDifference
import Mathlib.Tactic.Ring

/-!
# The q-difference equations of the knots `4₁` and `5₂`

## Main results

* `QDifference.isSolution_figureEight_iff`, `QDifference.isSolution_fiveTwo_iff`
-/

open LaurentPolynomial

namespace QDifference

variable {q : ℂˣ} {y : ℤ → ℂ}

/-- **The equation of the figure-eight knot** is `y (m + 1) - (2 - q ^ m) y m + y (m - 1) = 0`. -/
theorem isSolution_figureEight_iff : IsSolution ![1, C (T 1) * T 1 - 2, 1] q y ↔
    ∀ m : ℤ, y (m + 1) - (2 - (q : ℂ) ^ m) * y m + y (m - 1) = 0 := by
  refine (Equiv.subRight (1 : ℤ)).forall_congr_right.symm.trans (forall_congr' fun m => ?_)
  rw [Fin.sum_univ_three]
  simp only [Equiv.subRight_apply]
  rw [← sub_add_cancel m 1, zpow_add_one₀ q.ne_zero]
  simp [coefficientAt, map_ofNat, add_assoc]
  ring_nf

/-- **The equation of the knot `5₂`** is
`y m - 3 y (m + 1) + (3 - q ^ (2 + m)) y (m + 2) - y (m + 3) = 0`. -/
theorem isSolution_fiveTwo_iff : IsSolution ![1, -3, 3 - C (T 2) * T 1, -1] q y ↔
    ∀ m : ℤ, y m - 3 * y (m + 1) + (3 - (q : ℂ) ^ (2 + m)) * y (m + 2) - y (m + 3) = 0 := by
  refine forall_congr' fun m => ?_
  rw [Fin.sum_univ_four, zpow_add₀ q.ne_zero]
  simp [coefficientAt, map_ofNat, zpow_ofNat, sub_eq_add_neg]

end QDifference
