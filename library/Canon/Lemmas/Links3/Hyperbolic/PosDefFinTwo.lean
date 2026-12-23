/-
Positive definite Hermitian two by two matrices.
-/
import Mathlib.Analysis.Matrix.PosDef

/-!
# Positive definite Hermitian two by two matrices

A Hermitian matrix `(a, b; conj b, d)` with `d > 0` and `|b|² < a d` is positive definite.
-/

open Matrix

open scoped ComplexOrder

namespace Published3.HermitianPoint

/-- A Hermitian matrix with positive lower diagonal entry and positive determinant is positive
definite. -/
theorem posDef_of_pos {a d : ℝ} {b : ℂ} (hd : 0 < d) (h : Complex.normSq b < a * d) :
    (!![(a : ℂ), b; (starRingEnd ℂ) b, d] : Matrix _ _ ℂ).PosDef := by
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  have key : (!![(a : ℂ), b; (starRingEnd ℂ) b, d] : Matrix _ _ ℂ) =
      !![1, b / d; 0, 1] * diagonal ![((a - Complex.normSq b / d : ℝ) : ℂ), d] *
        (!![1, b / d; 0, 1])ᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mul_apply, Fin.sum_univ_two, vecMul_diagonal, hd']
    · rw [← Complex.mul_conj]
      field_simp
      ring
    · field_simp
  rw [key]
  refine PosDef.mul_mul_conjTranspose_same (PosDef.diagonal fun i => ?_)
    (vecMul_injective_of_isUnit ?_)
  · fin_cases i
    · have : 0 < a - Complex.normSq b / d := by
        rw [sub_pos, div_lt_iff₀ hd]
        exact h
      exact Complex.zero_lt_real.2 this
    · exact Complex.zero_lt_real.2 hd
  · rw [isUnit_iff_isUnit_det, det_fin_two_of]
    simp

end Published3.HermitianPoint
