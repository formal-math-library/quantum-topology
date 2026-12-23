/-
The signature of a Seifert matrix of the unknot.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Alexander.SeifertFormula
import Canon.Lemmas.Inertia.SeifertPencil
import Canon.Lemmas.Knot.SeifertMatrixIsotopy
import Canon.Lemmas.Knot.SeifertMatrixUnknotHandle
import Canon.Lemmas.Knot.Signature.Phase

/-!
# The signature of the unknot

For each Seifert matrix `S` with `2 g` rows of a knot isotopic to the unknot,
`det (t S - Sᵀ) = t ^ g`: the Alexander polynomial is the same for all Seifert matrices and `1`
for that of the torus with one hole.  Hence the signature of `S + Sᵀ` is `0`.

## Main results

* `Knot.IsSeifertMatrix.det_sub_transpose_eq_one_of_unknot`: the Alexander polynomial.
* `Knot.IsSeifertMatrix.signature_eq_zero_of_isotopicB_unknot`: the signature.
-/

open scoped Manifold
open LaurentPolynomial Matrix

namespace Knot

/-- For every Seifert matrix `S` of a knot isotopic to the unknot,
`det (T S - T⁻¹ Sᵀ) = 1`. -/
theorem IsSeifertMatrix.det_sub_transpose_eq_one_of_unknot
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsotopicB unknot) {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix K S) :
    ((LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • S.map LaurentPolynomial.C -
      (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) • Sᵀ.map LaurentPolynomial.C).det = 1 := by
  obtain ⟨F, ν, ⟨hF, hint, hedge, hν, h1, ho⟩, hon⟩ := hS
  have hS' : IsSeifertMatrix unknot S :=
    exists_seifertSurface_of_isotopic hK hF hint hedge hν h1 ho hon
  have hI : unknot.toSphere.IsotopicB unknot.toSphere := Link.IsotopicB.refl _
  obtain ⟨⟨Δ, hΔ, hΔn⟩, hS1⟩ :=
    Alexander.conwayNormalized_eq_det_of_isSeifertMatrix _ _ hI S hS'
  rw [← hS1 Δ hΔ hΔn, (Alexander.conwayNormalized_eq_det_of_isSeifertMatrix _ _ hI _
    isSeifertMatrix_unknot_handleSurface).2 Δ hΔ hΔn, det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_zero, map_neg, map_one, smul_eq_mul, mul_zero, sub_zero,
    mul_neg, mul_one, sub_neg_eq_add, zero_add, ← LaurentPolynomial.T_add, Int.reduceAdd, LaurentPolynomial.T_zero]

/-- **The signature of the unknot.**  The symmetrisation of a Seifert matrix of a knot isotopic
to the unknot has signature `0`. -/
theorem IsSeifertMatrix.signature_eq_zero_of_isotopicB_unknot
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsotopicB unknot) {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix K S) :
    ((S + Sᵀ).map (Int.cast : ℤ → ℝ)).signature = 0 := by
  have hone := hS.det_sub_transpose_eq_one_of_unknot hK
  obtain ⟨g, rfl, hdet⟩ := hS.exists_eq_two_mul_and_det_sub_transpose
  have hodd : Odd (S + Sᵀ).det :=
    (LinkPoly.odd_det_add_transpose_iff S).2 (by rw [hdet]; exact odd_one)
  have hmap : (S + Sᵀ).map (Int.cast : ℤ → ℝ) =
      S.map (Int.cast : ℤ → ℝ) + (S.map (Int.cast : ℤ → ℝ))ᵀ := by
    ext i j
    simp
  rw [hmap]
  refine signature_add_transpose_eq_zero_of_det_pencil (Fintype.card_fin _) (fun t ht => ?_) ?_
  · have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
    let u : ℝˣ := Units.mk0 (Real.sqrt t) hs
    have h := congrArg (eval₂ (Int.castRingHom ℝ) u) hone
    rw [map_one, RingHom.map_det] at h
    have hM : (eval₂ (Int.castRingHom ℝ) u).mapMatrix
        ((LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • S.map LaurentPolynomial.C -
          (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) • Sᵀ.map LaurentPolynomial.C) =
        (Real.sqrt t)⁻¹ • (t • S.map (Int.cast : ℤ → ℝ) - (S.map (Int.cast : ℤ → ℝ))ᵀ) := by
      ext i j
      simp [u, Units.val_inv_eq_inv_val]
      field_simp
      rw [Real.sq_sqrt ht.le]
    rw [hM, det_smul, Fintype.card_fin, pow_mul, inv_pow, Real.sq_sqrt ht.le, inv_pow,
      inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ ht.ne'), mul_one] at h
    exact h
  · rw [← hmap, det_map_intCast_real]
    exact Int.cast_ne_zero.2 fun h => by rw [h] at hodd; simp at hodd

end Knot
