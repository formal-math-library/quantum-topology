/-
The Alexander polynomial ends at most at the genus.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Lemmas.Alexander.SeifertFormula
import Canon.Lemmas.Alexander.SeifertInjective
import Canon.Lemmas.Knot.SeifertExistence
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.SeifertMatrixExistence

/-!
# The genus bounds the Alexander polynomial

A Seifert matrix of a surface of genus `g` has size `2 g`, so the normalised Alexander polynomial
`T ^ (-g) det (T S - Sᵀ)` has no term beyond `T ^ g`.

## Main results

* `Knot.le_genus_of_coeff_ne_zero`
-/

open scoped Manifold ContDiff LaurentPolynomial
open LaurentPolynomial Metric Set

namespace Knot

/-- **The genus bounds the exponents of the normalised Alexander polynomial.** -/
theorem le_genus_of_coeff_ne_zero
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {Δ : ℤ[T;T⁻¹]}
    (hnorm : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) {i : ℤ}
    (hi : Δ.coeff i ≠ 0) : i ≤ (genus K : ℤ) := by
  obtain ⟨k, hk⟩ := Link.exists_isotopic_toSphere K
  obtain ⟨F₀, hF₀⟩ := exists_isSeifertSurface_sphere k.toSphere
  obtain ⟨F₁, hF₁⟩ := exists_isSeifertSurface_of_toSphere hF₀
  obtain ⟨F, h, hg⟩ := exists_isSeifertSurface_genus hF₁
  rw [genus_eq_of_isotopic_sphere hk, genus_toSphere]
  set g := genus k
  obtain ⟨ν, S, hor, hOn⟩ := h.exists_isSeifertMatrixOn hg
  have hSM : IsSeifertMatrix k S := ⟨F, ν, hor, hOn⟩
  obtain ⟨-, hint, hedge, hν, hunit, ho⟩ := hor
  have hdet : (S - S.transpose).det = 1 := by
    obtain ⟨x₀, a, b, hsm, hb, hSev⟩ := id hOn
    exact (det_seifertMatrix_sub_transpose k.isClosed_carrier h.isCompact hint hedge hν hunit
      (fun γ w h1 h2 => (ho γ w h1 h2).1) hg (fun p => h.isPlanarAt_iff p) a hsm b hb S hSev).2
  have heq := (Alexander.conwayNormalized_eq_det_of_isSeifertMatrix K k hk.symm S hSM).2 Δ
    hnorm.1 ⟨hnorm.2.1, hnorm.2.2⟩
  rw [← (Alexander.isConwayNormalized_det_seifert S hdet).2] at heq
  rw [LaurentPolynomial.mapDomain_two_mul_injective heq, LaurentPolynomial.T,
    AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (i + g) fun m _ => by omega, one_mul] at hi
  have hpoly : (T 1 : ℤ[T;T⁻¹]) • S.map C - S.transpose.map C =
      Polynomial.toLaurent.mapMatrix ((Polynomial.X : Polynomial ℤ) • S.map Polynomial.C +
        (-S.transpose).map Polynomial.C) := by
    ext a b
    simp [Matrix.map_apply, Polynomial.toLaurent_X, sub_eq_add_neg]
  rw [hpoly, ← RingHom.map_det] at hi
  by_contra hlt
  obtain ⟨n, hn⟩ : ∃ n : ℕ, i + (g : ℤ) = n :=
    ⟨(i + g).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  refine hi ?_
  rw [hn, LaurentPolynomial.coeff_toLaurent]
  refine (Finsupp.mapDomain_apply (Nat.castEmbedding : ℕ ↪ ℤ).injective _ n).trans
    (Polynomial.coeff_eq_zero_of_natDegree_lt
      ((Polynomial.natDegree_det_X_add_C_le S (-S.transpose)).trans_lt ?_))
  rw [Fintype.card_fin]
  omega

end Knot
