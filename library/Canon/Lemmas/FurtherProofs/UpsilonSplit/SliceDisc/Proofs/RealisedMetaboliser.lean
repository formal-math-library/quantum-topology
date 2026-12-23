/-
A metaboliser of the Seifert form is realised by the meridians of the cut standard surface.
-/
import Canon.Lemmas.Algebra.SymplecticCompletion
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.RealisedBasis

/-!
# Realised metabolisers

If a Seifert matrix of a surface `F` vanishes on the first half of a frame, `F` is the standard
surface without its cap by an embedding under which the ovals `x = c_k, y > 0` come from curves
carrying this half, with vanishing linking numbers, and the rims from dual curves.

## Main results

* `Knot.exists_embedding_standardCut_of_metabolic`: the embedding and the curves.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff Matrix

noncomputable section

namespace FurtherProofs.UpsilonSplit.Knot

open _root_.Knot

variable {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **Realised metabolisers.**  Let `S` be a Seifert matrix on a Seifert surface `F` of genus `g`
and `P` a frame on which `S - Sᵀ` is unimodular and with vanishing first block of `Pᵀ S P`.  In
a smooth structure of `F` an embedding onto the standard surface without its cap pulls the rims
and ovals back to paired curves of `ℝ³` off the knot whose matrix `W` of linking numbers with
push-offs has standard symplectic skew part, vanishes on the ovals and is even on the diagonal of
the rims; its block of ovals with rims is minus `A N`, for the block `A` of `Pᵀ S P` and the
inverse `N` of `A - B`. -/
theorem exists_embedding_standardCut_of_metabolic
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hor : IsSeifertMatrix.IsOrientedSurface K F ν) {g : ℕ} (hg : Surface.IsOfType F g 1 0)
    {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ} (hon : IsSeifertMatrix.OnSurface F ν S)
    (P : Matrix (Fin r) (Fin g ⊕ Fin g) ℤ) (hP : IsUnit (Pᵀ * (S - Sᵀ) * P).det)
    (h₀ : (Pᵀ * S * P).toBlocks₁₁ = 0) :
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
        W.toBlocks₂₁ = -((Pᵀ * S * P).toBlocks₁₂ *
          ((Pᵀ * S * P).toBlocks₁₂ - (Pᵀ * S * P).toBlocks₂₁ᵀ)⁻¹) := by
  obtain ⟨x₀, a, b, hsm, hb, hS⟩ := hon
  choose γ hγ hbγ using hb
  obtain ⟨R₀, hR₀, -, h22₀, h21₀⟩ := Matrix.exists_symplectic_of_isotropic S P hP h₀
  obtain ⟨R, hR, h22, h21, heven⟩ := Matrix.exists_symplectic_even_diag S R₀ hR₀ h22₀
  rw [h21₀] at h21
  set w : Fin g ⊕ Fin g → Additive (Abelianization (FundamentalGroup F x₀)) :=
    fun x => ∑ i, R i x • b i with hw
  have hval : ∀ (M : Matrix (Fin r) (Fin r) ℤ) x y,
      Matrix.toLinearMap₂ b b M (w x) (w y) = (Rᵀ * M * R) x y := fun M x y => by
    simp only [hw, map_sum, map_zsmul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      Matrix.toLinearMap₂_apply_basis, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
      Finset.mul_sum, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  obtain ⟨cs, hm, hsd, hinj, hbd, j, c, hj, hje, hjd, hjr, hjb, hinr, hrange, hpair, hoff, -,
      hlk⟩ := exists_embedding_standardCut_of_symplectic hor hg a γ hγ hsm b hbγ S hS w
    fun x y => by rw [hval, hR]
  refine ⟨cs, hm, hsd, hinj, hbd, j, c, Rᵀ * S * R, hj, hje, hjd, hjr, hjb, hinr, hrange, hpair,
    hoff, ?_, ?_, h22, heven, h21⟩
  · filter_upwards [hlk] with ε hε x y
    rw [hε x y, hval]
  · rw [← hR]
    simp [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

end FurtherProofs.UpsilonSplit.Knot
