import Canon.Knot.SeifertAlexander
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.SeifertAlexander

/-!
# The determinant of a Seifert matrix

For a Seifert matrix `V` of size `2h` the Laurent polynomial `t⁻ʰ det (t V - Vᵀ)` is the Alexander
polynomial `det (V - t Vᵀ)` multiplied by `t⁻ʰ`.
-/

open scoped LaurentPolynomial
open LaurentPolynomial Matrix

namespace Published3.Links

/-- **The two determinants of a Seifert matrix** differ by the power `t⁻ʰ` that makes the first one
symmetric. -/
theorem seifertDet_eq {h : ℕ} (V : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℤ) :
    FiniteTypeFoundations.seifertDet V = T (-(h : ℤ)) * V.seifertAlexander := by
  have hV : V.map C - (T 1 : ℤ[T;T⁻¹]) • Vᵀ.map C = -((T 1 : ℤ[T;T⁻¹]) • V.map C - Vᵀ.map C)ᵀ := by
    ext i j
    simp
  rw [FiniteTypeFoundations.seifertDet, Matrix.seifertAlexander, hV, det_neg, det_transpose,
    Fintype.card_sum, Fintype.card_fin, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

end Published3.Links
