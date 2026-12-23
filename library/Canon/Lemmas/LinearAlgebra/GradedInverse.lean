/-
The inverse of a matrix that pairs opposite degrees.
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The inverse of a graded pairing

## Main results

* `BVBFV.degree_add_eq_zero_of_inv_ne_zero`: it pairs opposite degrees too.
-/

namespace BVBFV

/-- The inverse of a matrix pairing opposite degrees pairs opposite degrees. -/
theorem degree_add_eq_zero_of_inv_ne_zero {m : ℕ} {deg : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ}
    (hdet : q.det ≠ 0) (hq : ∀ r s, q r s ≠ 0 → deg r + deg s = 0) {r s : Fin m}
    (h : q⁻¹ r s ≠ 0) : deg r + deg s = 0 := by
  by_contra hne
  refine h ?_
  set M : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun r s => if deg r + deg s = 0 then q⁻¹ r s else 0
  have hM : q * M = 1 := by
    ext a c
    rw [← Matrix.mul_nonsing_inv q (Ne.isUnit hdet), Matrix.mul_apply, Matrix.mul_apply]
    by_cases hac : deg a = deg c
    · refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hat : q a t = 0
      · simp [hat]
      · simp [M, show deg t + deg c = 0 by have := hq a t hat; omega]
    · have h1 : (q * q⁻¹) a c = 0 := by
        rw [Matrix.mul_nonsing_inv q (Ne.isUnit hdet),
          Matrix.one_apply_ne fun he => hac (by rw [he])]
      rw [Matrix.mul_apply] at h1
      rw [h1]
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases hat : q a t = 0
      · simp [hat]
      · simp [M, show ¬deg t + deg c = 0 by have := hq a t hat; omega]
  rw [Matrix.inv_eq_right_inv hM]
  simp [M, hne]

end BVBFV
