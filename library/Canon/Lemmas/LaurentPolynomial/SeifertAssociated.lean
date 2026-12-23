/-
The two forms of the Alexander determinant of a Seifert matrix are associates.
-/
import Canon.Knot.SeifertAlexander

/-!
# The two forms of the Alexander determinant

For a square integer matrix `S`, the determinants of `t S - Sᵀ` and `S - t Sᵀ` over the Laurent
polynomials differ by a sign.

## Main results

* `Matrix.associated_seifertAlexander`: `det (t S - Sᵀ)` and the Alexander determinant of `S`
  are associates.
-/

open LaurentPolynomial
open scoped LaurentPolynomial Matrix

namespace Matrix

/-- `det (S - t Sᵀ)` is `± det (t S - Sᵀ)`. -/
theorem associated_seifertAlexander {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) :
    Associated ((T 1 : ℤ[T;T⁻¹]) • S.map C - Sᵀ.map C).det S.seifertAlexander := by
  refine ⟨((-1 : ℤ[T;T⁻¹]ˣ)) ^ r, ?_⟩
  rw [← det_transpose, transpose_sub, transpose_smul, ← transpose_map, ← transpose_map,
    transpose_transpose, seifertAlexander, ← neg_sub, det_neg, Fintype.card_fin]
  push_cast
  ring_nf
  simp

end Matrix
