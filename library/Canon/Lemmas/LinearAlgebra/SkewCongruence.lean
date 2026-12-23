/-
The determinants of the symmetric and of the skew part of an integer matrix.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The symmetric and the skew part of an integer matrix

* `Matrix.isUnit_det_sub_transpose_congr`: a unimodular congruence keeps `det (V - Vᵀ)` a unit.
* `LinkPoly.odd_det_add_transpose_iff`: `det (S + Sᵀ)` and `det (S - Sᵀ)` have the same parity.
-/

namespace Matrix

variable {n : ℕ}

/-- A unimodular congruence keeps `det (V - Vᵀ)` a unit. -/
theorem isUnit_det_sub_transpose_congr {S P : Matrix (Fin n) (Fin n) ℤ} (hP : IsUnit P.det)
    (hS : IsUnit (S - S.transpose).det) :
    IsUnit (P.transpose * S * P - (P.transpose * S * P).transpose).det := by
  rw [show P.transpose * S * P - (P.transpose * S * P).transpose =
      P.transpose * (S - S.transpose) * P by
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc],
    det_mul, det_mul, det_transpose]
  exact (hP.mul hS).mul hP

end Matrix

namespace LinkPoly

open Matrix

/-- For a square integer matrix `S`, the determinants of `S + Sᵀ` and of `S - Sᵀ` have the same
parity. -/
theorem odd_det_add_transpose_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℤ) :
    Odd (S + Sᵀ).det ↔ Odd (S - Sᵀ).det := by
  have hmap : (S + Sᵀ).map (Int.castRingHom (ZMod 2)) =
      (S - Sᵀ).map (Int.castRingHom (ZMod 2)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply,
      eq_intCast, Int.cast_add, Int.cast_sub]
    generalize ((S j i : ℤ) : ZMod 2) = b
    generalize ((S i j : ℤ) : ZMod 2) = a
    revert a b
    decide
  have h1 := (Int.castRingHom (ZMod 2)).map_det (S + Sᵀ)
  have h2 := (Int.castRingHom (ZMod 2)).map_det (S - Sᵀ)
  rw [← ZMod.intCast_eq_one_iff_odd, ← ZMod.intCast_eq_one_iff_odd]
  rw [eq_intCast] at h1 h2
  rw [h1, h2, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hmap]

end LinkPoly
