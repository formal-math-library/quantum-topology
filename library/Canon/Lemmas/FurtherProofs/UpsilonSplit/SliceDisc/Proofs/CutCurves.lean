/-
The curves along which a Seifert surface with trivial Alexander polynomial is cut.
-/
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.RealisedMetaboliser
import Canon.Lemmas.SEquivalence.TrivialAlexander

/-!
# Cut curves for trivial Alexander polynomial

On a Seifert surface of a knot with Seifert matrix `S` such that `det (S - Sᵀ) = 1` and
`det (T S - Sᵀ)` is a unit, there are paired curves `(b i, a i)` such that the `a i` are the
ovals of a cut model, the linking numbers of the `a i` with their push-offs vanish and the two
matrices of linking numbers `lk (a i, b j⁺)`, `lk (b j, a i⁺)` give a unit determinant.

## Main results

* `Knot.exists_cutCurves_of_isUnit_det`: the curves.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff Matrix LaurentPolynomial
open LaurentPolynomial

noncomputable section

namespace FurtherProofs.UpsilonSplit.Knot

open _root_.Knot

variable {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **Cut curves.**  For a Seifert matrix `S` with `det (S - Sᵀ) = 1` and `det (T S - Sᵀ)` a unit,
the ovals `c (inr k)` and duals `c (inl k)` of a cut model have a matrix `W` of linking numbers
with standard skew part, vanishing on the ovals and even on the diagonal of the duals, with
`det (T W₂₁ - W₁₂ᵀ)` a unit. -/
theorem exists_cutCurves_of_isUnit_det
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hor : IsSeifertMatrix.IsOrientedSurface K F ν) {g : ℕ} (hg : Surface.IsOfType F g 1 0)
    {S : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ} (hon : IsSeifertMatrix.OnSurface F ν S)
    (hS1 : (S - Sᵀ).det = 1)
    (hunit : IsUnit ((T 1 : ℤ[T;T⁻¹]) • S.map C - Sᵀ.map C).det) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 2) F, letI := cs
      IsManifold (𝓡∂ 2) ∞ F ∧
      Manifold.IsSmoothDomain (𝓡∂ 2) (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) ∧
      (∀ x : F, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (Subtype.val : F → EuclideanSpace ℝ (Fin 3)) x)) ∧
      (𝓡∂ 2).boundary F = Subtype.val ⁻¹' K.carrier ∧
      ∃ (j : F → Surface.standard g) (c : Fin g ⊕ Fin g → C(Circle, F))
        (W : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
        ContMDiff (𝓡∂ 2) (𝓡 2) ∞ j ∧ IsEmbedding j ∧
        (∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) j x)) ∧
        range j = {q : Surface.standard g |
          (q : EuclideanSpace ℝ (Fin 3)) 0 ≤ Surface.StandardCut.level g} ∧
        j '' (𝓡∂ 2).boundary F = {q : Surface.standard g |
          (q : EuclideanSpace ℝ (Fin 3)) 0 = Surface.StandardCut.level g} ∧
        (∀ k z, j (c (.inr k) z) = Surface.standardPairs g (.inr k) z) ∧
        (∀ x, j '' range (c x) = range (Surface.standardPairs g x)) ∧
        Surface.IsPairedCurves 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun x => (⟨Subtype.val, continuous_subtype_val⟩ :
            C(F, EuclideanSpace ℝ (Fin 3))).comp (c x)) ∧
        (∀ x z, (c x z : EuclideanSpace ℝ (Fin 3)) ∉ K.carrier) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x y,
          curveLinkingNumber (fun t => (c x (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
              (IsSeifertMatrix.pushOff ν ε
                fun t => (c y (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) = W x y) ∧
        W - Wᵀ = Matrix.fromBlocks 0 1 (-1) 0 ∧ W.toBlocks₂₂ = 0 ∧
        (∀ i, Even (W (.inl i) (.inl i))) ∧
        IsUnit ((T 1 : ℤ[T;T⁻¹]) • W.toBlocks₂₁.map C - W.toBlocks₁₂ᵀ.map C).det := by
  have hAlex : IsUnit S.seifertAlexander := by
    have e : S.map C - (T 1 : ℤ[T;T⁻¹]) • Sᵀ.map C =
        -((T 1 : ℤ[T;T⁻¹]) • S.map C - Sᵀ.map C)ᵀ := by
      ext i j
      simp
    rw [Matrix.seifertAlexander, e, Matrix.det_neg, Matrix.det_transpose]
    exact ((isUnit_one.neg).pow _).mul hunit
  obtain ⟨g', P, Q, A, B, W₂, hPQ, hQP, hW, hAB, hdet⟩ :=
    Matrix.exists_metabolic_of_isUnit_seifertAlexander S (by rw [hS1]; exact isUnit_one) hAlex
  obtain rfl : g' = g := by
    let e : (Fin g' ⊕ Fin g' → ℤ) ≃ₗ[ℤ] (Fin (2 * g) → ℤ) :=
      LinearEquiv.ofLinearMap (Matrix.toLin' P) (Matrix.toLin' Q)
        (by rw [← Matrix.toLin'_mul, hPQ, Matrix.toLin'_one])
        (by rw [← Matrix.toLin'_mul, hQP, Matrix.toLin'_one])
    have h := e.finrank_eq
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h
    omega
  have hskew : Pᵀ * (S - Sᵀ) * P =
      Matrix.fromBlocks 0 1 (-1) (W₂ - W₂ᵀ) := by
    have e : Pᵀ * (S - Sᵀ) * P = Pᵀ * S * P - (Pᵀ * S * P)ᵀ := by
      simp [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have h2 : Bᵀ - Aᵀ = -1 := by
      rw [← Matrix.transpose_sub, ← neg_sub, hAB, Matrix.transpose_neg, Matrix.transpose_one]
    rw [e, hW, Matrix.fromBlocks_transpose, sub_eq_iff_eq_add, Matrix.fromBlocks_add,
      Matrix.fromBlocks_inj]
    refine ⟨by simp, ?_, ?_, by simp⟩
    · rw [← hAB, Matrix.transpose_transpose]
      abel
    · rw [← h2]
      abel
  have hPu : IsUnit (Pᵀ * (S - Sᵀ) * P).det := by
    rw [hskew]
    refine (Matrix.isUnit_iff_isUnit_det _).1
      (IsUnit.of_mul_eq_one (Matrix.fromBlocks (W₂ - W₂ᵀ) (-1) 1 0) ?_)
    simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  obtain ⟨cs, hm, hsd, hinj, hbd, j, c, W, hj, hje, hjd, hjr, hjb, hinr, hrange, hpair, hoff,
    hlk, hWskew, h22, heven, h21⟩ := exists_embedding_standardCut_of_metabolic hor hg hon P hPu
      (by rw [hW, Matrix.toBlocks_fromBlocks₁₁])
  refine ⟨cs, hm, hsd, hinj, hbd, j, c, W, hj, hje, hjd, hjr, hjb, hinr, hrange, hpair, hoff,
    hlk, hWskew, h22, heven, ?_⟩
  rw [hW, Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₁, Matrix.transpose_transpose,
    hAB, inv_one, Matrix.mul_one] at h21
  have h12 : W.toBlocks₁₂ᵀ = -B := by
    have h := congrArg Matrix.toBlocks₁₂ hWskew
    rw [Matrix.toBlocks_fromBlocks₁₂] at h
    have h' : W.toBlocks₁₂ - W.toBlocks₂₁ᵀ = 1 := h
    rw [h21, sub_eq_iff_eq_add] at h'
    rw [h', Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_transpose, ← hAB]
    abel
  rw [h21, h12, show (T 1 : ℤ[T;T⁻¹]) • (-A).map C - (-B).map C =
    -((T 1 : ℤ[T;T⁻¹]) • A.map C - B.map C) by ext i j; simp; ring, Matrix.det_neg]
  exact ((isUnit_one.neg).pow _).mul hdet

end FurtherProofs.UpsilonSplit.Knot
