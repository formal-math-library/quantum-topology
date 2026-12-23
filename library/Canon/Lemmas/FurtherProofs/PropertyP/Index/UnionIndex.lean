/-
The index of the deformation operator with two sets of ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ProductFredholm
import Canon.Lemmas.FurtherProofs.PropertyP.Index.UnionFredholm

/-!
# The index with two product ends

On a framed four-manifold with two disjoint product ends consider the deformation operator of the
zero connection plus a bounded operator of order zero with limits on the slices of both ends.  If
the operators on the slices have no kernels, it is Fredholm, and the index changes by the sum of the
spectral flows on the slices.

## Main results

* `FurtherProofs.PropertyP.IsTimeUnion.isFredholm_of_hasSliceLimit`: the Fredholm property.
* `FurtherProofs.PropertyP.IsTimeUnion.index_sub_index_eq_boundedFlow_add`: the index.
-/

open scoped Manifold ContDiff ENNReal Matrix Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Module
open ContinuousLinearMap (IsFredholm adjoint)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow

section Abstract

variable {X 𝓗 𝓔 𝓕 𝓖 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [NormedAddCommGroup 𝓔] [NormedSpace ℝ 𝓔]
  [NormedAddCommGroup 𝓕] [InnerProductSpace ℝ 𝓕] [NormedAddCommGroup 𝓖] [InnerProductSpace ℝ 𝓖]
  {b : 𝓗 →ₗ[ℝ] HalfLineL2 →ₗ[ℝ] 𝓕} {b' : 𝓗 →ₗ[ℝ] HalfLineL2 →ₗ[ℝ] 𝓖} {j T : X →L[ℝ] 𝓗}
  {i : 𝓔 →L[ℝ] 𝓕} {D C : 𝓔 →L[ℝ] 𝓖}

/-- Operators with values off the end do not matter on the end. -/
theorem IsEndOperator.add_of_inner_eq_zero (hD : IsEndOperator b b' j T i D)
    (hC : ∀ v f u, ⟪b' v f, C u⟫ = 0) : IsEndOperator b b' j T i (D + C) := fun a h u => by
  rw [_root_.add_apply, inner_add_right, hD, hC, add_zero]

end Abstract

section End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y}
  {τ τ' : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {S S' : N → V →L[ℝ] V}

namespace IsProductEnd

variable (h : IsProductEnd G f e τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
  (he : IsLocalFrameOn I E ∞ e univ) (hS : IsTurnField J S r V₀) (hS' : IsTurnField J S' r V₀)

/-- Products vanish off the end. -/
theorem inner_twistedProduct_eq_zero {z : TwistedLp r V₀ 2 (frameVolume e)}
    (hz : ∀ᵐ x ∂frameVolume e, 0 < τ x → z.1 x = 0) (v : ↥(twistedLp r V₀ 2 (frameVolume f)))
    (g : HalfLineL2) : ⟪h.twistedProduct hf he hS v g, z⟫ = 0 := by
  show ⟪h.endProduct hf he hS v.1 g, z.1⟫ = 0
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hz, h.coeFn_endProduct hf he hS v.1 g] with x h1 h2
  rw [Pi.zero_apply]
  by_cases hx : 0 < τ x
  · rw [h1 hx, inner_zero_right]
  · rw [h2, endFunction_of_nonpos hx, inner_zero_left]

variable {K : ↥(twistedLp r V₀ 2 (frameVolume f)) →L[ℝ] ↥(twistedLp r V₀ 2 (frameVolume f))}
  {B : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp r V₀ 2 (frameVolume e)}
  (hB : IsSliceOperator (h.twistedProduct hf he hS) (h.twistedProduct hf he hS') K B)
include hB

/-- Operators on the slices vanish on functions off the end. -/
theorem sliceOperator_apply_eq_zero {u : TwistedLp r V₀ 2 (frameVolume e)}
    (hu : ∀ᵐ x ∂frameVolume e, 0 < τ x → u.1 x = 0) : B u = 0 := by
  refine (inner_self_eq_zero (𝕜 := ℝ)).1 (hB.eq_zero _ u fun v g => ?_)
  rw [hB.inner_eq, h.inner_twistedProduct_eq_zero hf he hS hu]

/-- The values of operators on the slices vanish off the end. -/
theorem inner_sliceOperator_eq_zero {z : TwistedLp r V₀ 2 (frameVolume e)}
    (hz : ∀ᵐ x ∂frameVolume e, 0 < τ x → z.1 x = 0) (u : TwistedLp r V₀ 2 (frameVolume e)) :
    ⟪z, B u⟫ = 0 :=
  hB.eq_zero z u (h.inner_twistedProduct_eq_zero hf he hS' hz)

/-- Operators on the slices of an end commute with functions of a time on other ends. -/
theorem isLayeredAbove_of_disjoint (hττ' : ∀ x, 0 < τ x → τ' x ≤ 0)
    (hτG : ∀ (g : G) (x : M), τ' (g • x) = τ' x) : IsLayeredAbove 1 τ' B :=
  fun ψ hψ h0 u u' hu => by
    set m : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp r V₀ 2 (frameVolume e) :=
      twistedSmul hψ fun g x => by rw [hτG]
    have hm : ∀ w : TwistedLp r V₀ 2 (frameVolume e),
        ∀ᵐ x ∂frameVolume e, 0 < τ x → (m w).1 x = 0 := fun w => by
      filter_upwards [coeFn_lpSmul hψ w.1] with x h1 hx
      exact h1.trans (by rw [h0 _ ((hττ' x hx).trans zero_le_one), zero_smul])
    have h1 : B u' = 0 := by
      rw [show u' = m u from Subtype.ext hu]
      exact h.sliceOperator_apply_eq_zero hf he hS hS' hB (hm u)
    have h2 : m (B u) = 0 := by
      refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
      have h3 : ⟪m (B u), m (B u)⟫ = ⟪m (m (B u)), B u⟫ :=
        (inner_lpSmul hψ (m (B u)).1 (B u).1).symm
      rw [h3]
      exact h.inner_sliceOperator_eq_zero hf he hS hS' hB (hm _) u
    rw [h1]
    exact (congrArg Subtype.val h2).symm

end IsProductEnd

end End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {J₁ : ModelWithCorners ℝ E₁ H₁}
  {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold J₁ ∞ N₁]
  [BoundarylessManifold J₁ N₁] [CompactSpace N₁] [T2Space N₁] [MeasurableSpace N₁] [BorelSpace N₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {J₂ : ModelWithCorners ℝ E₂ H₂}
  {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace H₂ N₂] [IsManifold J₂ ∞ N₂]
  [BoundarylessManifold J₂ N₂] [CompactSpace N₂] [T2Space N₂] [MeasurableSpace N₂] [BorelSpace N₂]
  {G : Type*} [Group G] [MulAction G N₁] [MulAction G N₂] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f₁ : Fin 3 → (y : N₁) → TangentSpace J₁ y}
  {f₂ : Fin 3 → (y : N₂) → TangentSpace J₂ y}
  {τ₁ τ₂ τ : M → ℝ} {R₁ : N₁ → Matrix (Fin 4) (Fin 4) ℝ} {R₂ : N₂ → Matrix (Fin 4) (Fin 4) ℝ}
  {j₁ : OpenPartialHomeomorph (ℝ × N₁) M} {j₂ : OpenPartialHomeomorph (ℝ × N₂) M}
  {h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ])}
  {K₁ K₁' : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f₁)) →L[ℝ]
    ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f₁))}
  {K₂ K₂' : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f₂)) →L[ℝ]
    ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f₂))}
  {B B' B₁ B₁' B₂ : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} {C : ℝ}

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] [T2Space N₁] in
/-- Products on one end vanish on the other one. -/
private theorem ae_twistedProduct_eq_zero (hd : ∀ x, 0 < τ₂ x → τ₁ x ≤ 0)
    (h₁ : IsProductEnd G f₁ e τ₁ R₁ j₁) (hf₁ : IsLocalFrameOn J₁ E₁ ∞ f₁ univ)
    (he : IsLocalFrameOn I E ∞ e univ) {S : N₁ → FormSpace →L[ℝ] FormSpace}
    (hS : IsTurnField J₁ S (twistForm q) imaginaryForms)
    (v : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f₁))) (g : HalfLineL2) :
    ∀ᵐ x ∂frameVolume e, 0 < τ₂ x → (h₁.twistedProduct hf₁ he hS v g).1 x = 0 := by
  filter_upwards [h₁.coeFn_endProduct hf₁ he hS v.1 g] with x h1 hx
  exact h1.trans (endFunction_of_nonpos (hd x hx).not_gt)

omit [T2Space N₂] in
/-- The operator on one of two ends. -/
private theorem isEndOperator_aux (hd : ∀ x, 0 < τ₂ x → τ₁ x ≤ 0)
    (h₁ : IsProductEnd G f₁ e τ₁ R₁ j₁) (h₂ : IsProductEnd G f₂ e τ₂ R₂ j₂)
    (hf₁ : IsLocalFrameOn J₁ E₁ ∞ f₁ univ) (hf₂ : IsLocalFrameOn J₂ E₂ ∞ f₂ univ)
    (he : IsLocalFrameOn I E ∞ e univ) {hm : MemLp (deformationPotential he 0) ∞ (frameVolume e)}
    (ht : IsTwist e q) (ht₁ : IsTwist f₁ q) (ht₂ : IsTwist f₂ q) (hτ : IsExhaustion e τ)
    (hC : ∀ x i j k, |structureFunction he i j k x| ≤ C)
    (hB₁ : IsSliceOperator (h₁.formProduct hf₁ he ht ht₁) (h₁.valueProduct hf₁ he ht ht₁) K₁ B₁)
    (hB₂ : IsSliceOperator (h₂.formProduct hf₂ he ht ht₂) (h₂.valueProduct hf₂ he ht ht₂) K₂ B₂) :
    IsEndOperator (h₁.formProduct hf₁ he ht ht₁) (h₁.valueProduct hf₁ he ht ht₁)
        (twistedValue (twistForm q) imaginaryForms hf₁) (perturbed (twistedValue (twistForm q)
          imaginaryForms hf₁) (sliceOperator ht₁ hf₁) K₁)
        (twistedValue (twistForm q) imaginaryForms he)
        (deformationOperator ht h0 hm +
          (B₁ + B₂) ∘L twistedValue (twistForm q) imaginaryForms he) ∧
      IsEndOperator (h₁.valueProduct hf₁ he ht ht₁) (h₁.formProduct hf₁ he ht ht₁)
        (twistedValue (twistForm q) imaginaryForms hf₁) (-perturbed (twistedValue (twistForm q)
          imaginaryForms hf₁) (sliceOperator ht₁ hf₁) K₁)
        (twistedValue (twistForm q) imaginaryForms he)
        (-(deformationAdjoint ht h0 hC hm +
          adjoint (B₁ + B₂) ∘L twistedValue (twistForm q) imaginaryForms he)) := by
  obtain ⟨hD, hD'⟩ := h₁.isEndOperator_deformationOperator hf₁ he ht ht₁ (h0 := h0) (hm := hm) hτ hC
  have hb₂ := h₂.isProductMap_twistedProduct hf₂ he (h₂.isTurnField he ht ht₂).1
  have hb₂' := h₂.isProductMap_twistedProduct hf₂ he (h₂.isTurnField_value he ht ht₂).1
  have hb₁ := h₁.isProductMap_twistedProduct hf₁ he (h₁.isTurnField he ht ht₁).1
  have hb₁' := h₁.isProductMap_twistedProduct hf₁ he (h₁.isTurnField_value he ht ht₁).1
  rw [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.add_comp, ← add_assoc, ← add_assoc,
    neg_add]
  exact ⟨(hD.add_sliceOperator hB₁).add_of_inner_eq_zero fun v g u =>
      h₂.inner_sliceOperator_eq_zero hf₂ he _ _ hB₂
        (ae_twistedProduct_eq_zero hd h₁ hf₁ he _ v g) _,
    (hD'.neg_add_sliceOperator (hB₁.adjoint hb₁ hb₁')).add_of_inner_eq_zero fun v g u => by
      rw [_root_.neg_apply, inner_neg_right, neg_eq_zero]
      exact h₂.inner_sliceOperator_eq_zero hf₂ he _ _ (hB₂.adjoint hb₂ hb₂')
        (ae_twistedProduct_eq_zero hd h₁ hf₁ he _ v g) _⟩

omit [T2Space N₂] in
/-- The lower bounds on one of two ends. -/
private theorem isCoerciveFarOut_aux (hd : ∀ x, 0 < τ₂ x → τ₁ x ≤ 0)
    (h₁ : IsProductEnd G f₁ e τ₁ R₁ j₁) (h₂ : IsProductEnd G f₂ e τ₂ R₂ j₂)
    (hf₁ : IsLocalFrameOn J₁ E₁ ∞ f₁ univ) (hf₂ : IsLocalFrameOn J₂ E₂ ∞ f₂ univ)
    (he : IsLocalFrameOn I E ∞ e univ) {hm : MemLp (deformationPotential he 0) ∞ (frameVolume e)}
    (ht : IsTwist e q) (ht₁ : IsTwist f₁ q) (ht₂ : IsTwist f₂ q) (hτ : IsExhaustion e τ)
    (hC : ∀ x i j k, |structureFunction he i j k x| ≤ C)
    (hB₁ : IsSliceOperator (h₁.formProduct hf₁ he ht ht₁) (h₁.valueProduct hf₁ he ht ht₁) K₁ B₁)
    (hB₂ : IsSliceOperator (h₂.formProduct hf₂ he ht ht₂) (h₂.valueProduct hf₂ he ht ht₂) K₂ B₂)
    (hinj : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf₁)
      (sliceOperator ht₁ hf₁) K₁)) :
    IsCoerciveFarOut τ₁ (deformationOperator ht h0 hm +
        (B₁ + B₂) ∘L twistedValue (twistForm q) imaginaryForms he) ∧
      IsCoerciveFarOut τ₁ (deformationAdjoint ht h0 hC hm +
        adjoint (B₁ + B₂) ∘L twistedValue (twistForm q) imaginaryForms he) := by
  have hr := ht.isIsometricAction_twistForm
  have := completeSpace_frameSobolevJets (V := FormSpace) hf₁
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms hf₁) :=
    (isClosed_twistedJets hf₁ imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  obtain ⟨h3, h4⟩ := isEndOperator_aux hd h₁ h₂ hf₁ hf₂ he (h0 := h0) (hm := hm) ht ht₁ ht₂ hτ hC
    hB₁ hB₂
  have hT := compactResolvent_perturbed (compactResolvent_sliceOperator ht₁ hf₁) hB₁.symm
  refine ⟨h₁.isCoerciveFarOut_of_isEndOperator hf₁ he _ _ ht ht₁ hr hT hinj h3, ?_⟩
  obtain ⟨R, C, h5⟩ := h₁.isCoerciveFarOut_of_isEndOperator hf₁ he
    (h₁.isTurnField_value he ht ht₁).1 (h₁.isTurnField he ht ht₁).1 ht ht₁ hr
    (compactResolvent_neg hT) (neg_injective.comp hinj) h4
  exact ⟨R, C, fun A hA => (h5 A hA).trans_eq (by rw [_root_.neg_apply, norm_neg])⟩

namespace IsTimeUnion

variable (h : IsTimeUnion τ₁ τ₂ τ) (h₁ : IsProductEnd G f₁ e τ₁ R₁ j₁)
  (h₂ : IsProductEnd G f₂ e τ₂ R₂ j₂) (hf₁ : IsLocalFrameOn J₁ E₁ ∞ f₁ univ)
  (hf₂ : IsLocalFrameOn J₂ E₂ ∞ f₂ univ) (he : IsLocalFrameOn I E ∞ e univ)
  {hm : MemLp (deformationPotential he 0) ∞ (frameVolume e)} (ht : IsTwist e q)
  (ht₁ : IsTwist f₁ q) (ht₂ : IsTwist f₂ q) (hτ : IsExhaustion e τ)
  (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (hc₁ : Continuous τ₁) (hc₂ : Continuous τ₂)
  (hG₁ : ∀ (g : G) (x : M), τ₁ (g • x) = τ₁ x) (hG₂ : ∀ (g : G) (x : M), τ₂ (g • x) = τ₂ x)
  (hC : ∀ x i j k, |structureFunction he i j k x| ≤ C)
include h hτ hτG hc₁ hc₂ hG₁ hG₂ hC

/-- The Fredholm property for operators on the slices. -/
private theorem isFredholm_add_sliceOperator
    (hB₁ : IsSliceOperator (h₁.formProduct hf₁ he ht ht₁) (h₁.valueProduct hf₁ he ht ht₁) K₁ B₁)
    (hB₂ : IsSliceOperator (h₂.formProduct hf₂ he ht ht₂) (h₂.valueProduct hf₂ he ht ht₂) K₂ B₂)
    (hinj₁ : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf₁)
      (sliceOperator ht₁ hf₁) K₁))
    (hinj₂ : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf₂)
      (sliceOperator ht₂ hf₂) K₂)) :
    IsFredholm (deformationOperator ht h0 hm +
      (B₁ + B₂) ∘L twistedValue (twistForm q) imaginaryForms he) := by
  set b₀ := twistedField (frameVolume e) _ hm (ht.isTwistedField_deformationPotential h0)
  have hs := ht.isTwistedSymbol_deformationSymbol
  have h3 : deformationOperator ht h0 hm + (B₁ + B₂) ∘L
      twistedValue (twistForm q) imaginaryForms he = twistedOperator ht hs he (b₀ + (B₁ + B₂)) :=
    (twistedOperator_add ht hs b₀ (B₁ + B₂)).symm
  have h4 : twistedAdjoint ht hs hC (b₀ + (B₁ + B₂)) = deformationAdjoint ht h0 hC hm +
      adjoint (B₁ + B₂) ∘L twistedValue (twistForm q) imaginaryForms he :=
    twistedAdjoint_add ht hs hC b₀ (B₁ + B₂)
  obtain ⟨h5, h5'⟩ := isCoerciveFarOut_aux h.symm.disjoint h₁ h₂ hf₁ hf₂ he (h0 := h0) (hm := hm)
    ht ht₁ ht₂ hτ hC hB₁ hB₂ hinj₁
  obtain ⟨h6, h6'⟩ := isCoerciveFarOut_aux h.disjoint h₂ h₁ hf₂ hf₁ he (h0 := h0) (hm := hm)
    ht ht₂ ht₁ hτ hC hB₂ hB₁ hinj₂
  rw [add_comm B₂] at h6 h6'
  rw [h3] at h5 h6 ⊢
  rw [← h4] at h5' h6'
  refine h.isFredholm_twistedOperator hc₁ hc₂ hG₁ hG₂ hτ hτG ht hs hC ?_ ?_ h5 h6 h5' h6'
  · exact (isLayeredAbove_twistedField hm _ 1 τ₁).add
      ((h₁.isLayeredAbove_sliceOperator hf₁ he _ _ hG₁ hB₁ 1).add
        (h₂.isLayeredAbove_of_disjoint hf₂ he _ _ hB₂ h.symm.disjoint hG₁))
  · exact (isLayeredAbove_twistedField hm _ 1 τ₂).add
      ((h₁.isLayeredAbove_of_disjoint hf₁ he _ _ hB₁ h.disjoint hG₂).add
        (h₂.isLayeredAbove_sliceOperator hf₂ he _ _ hG₂ hB₂ 1))

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] [T2Space N₁]
  [T2Space N₂] hτG hC in
/-- An operator with limits on both ends is close to the sum of the operators on the slices. -/
private theorem isSmallFarOut_sub
    (hB₁ : IsSliceOperator (h₁.formProduct hf₁ he ht ht₁) (h₁.valueProduct hf₁ he ht ht₁) K₁ B₁)
    (hB₂ : IsSliceOperator (h₂.formProduct hf₂ he ht ht₂) (h₂.valueProduct hf₂ he ht ht₂) K₂ B₂)
    (h₁' : IsSmallFarOut τ₁ (B - B₁)) (h₂' : IsSmallFarOut τ₂ (B - B₂)) :
    IsSmallFarOut τ (B - (B₁ + B₂)) := fun ε hε => by
  obtain ⟨r₁, hr₁⟩ := h₁' (ε / 2) (half_pos hε)
  obtain ⟨r₂, hr₂⟩ := h₂' (ε / 2) (half_pos hε)
  have h0 : ∀ t ≤ (1 : ℝ), 1 - stepCutoff 1 t = 0 := fun t ht => by
    rw [stepCutoff_eq_one ht, sub_self]
  have hψ := hτ.isBoundedCutoff_one_sub_step 1
  have hψ₁ := h.isBoundedCutoff (ψ := fun t => 1 - stepCutoff 1 t) hc₁ hψ h0
  have hψ₂ := h.symm.isBoundedCutoff (ψ := fun t => 1 - stepCutoff 1 t) hc₂ hψ h0
  set m₁ : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
      twistedSmul hψ₁ fun g x => by rw [hG₁]
  set m₂ : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
      twistedSmul hψ₂ fun g x => by rw [hG₂]
  have hm : ∀ {σ : M → ℝ} (hσ : IsBoundedCutoff e fun x => 1 - stepCutoff 1 (σ x))
      (u : Lp FormSpace 2 (frameVolume e)), ‖lpSmul FormSpace hσ u‖ ≤ ‖u‖ := fun {σ} hσ u => by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [coeFn_lpSmul hσ u] with x hx
    rw [hx, norm_smul, Real.norm_eq_abs]
    refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [stepCutoff_nonneg 1 (σ x), stepCutoff_le_one 1 (σ x)]
  refine ⟨max 2 (max r₁ r₂), fun u hu => ?_⟩
  have h3 : u = m₁ u + m₂ u := by
    refine Subtype.ext (Eq.trans ?_ (h.lpSmul_eq_add (ψ := fun t => 1 - stepCutoff 1 t) h0 hψ hψ₁
      hψ₂ u.1))
    refine Lp.ext ?_
    filter_upwards [coeFn_lpSmul hψ u.1, hu] with x a1 a2
    rw [a1]
    rcases le_or_gt (τ x) 2 with hx | hx
    · rw [a2 (hx.trans (le_max_left _ _)), smul_zero]
    · rw [stepCutoff_eq_zero (by linarith), sub_zero, one_smul]
  have h4 : B₂ (m₁ u) = 0 := h₂.sliceOperator_apply_eq_zero hf₂ he _ _ hB₂ (by
    filter_upwards [coeFn_lpSmul hψ₁ u.1] with x a1 hx
    exact a1.trans (by rw [h0 _ ((h.symm.disjoint x hx).trans zero_le_one), zero_smul]))
  have h5 : B₁ (m₂ u) = 0 := h₁.sliceOperator_apply_eq_zero hf₁ he _ _ hB₁ (by
    filter_upwards [coeFn_lpSmul hψ₂ u.1] with x a1 hx
    exact a1.trans (by rw [h0 _ ((h.disjoint x hx).trans zero_le_one), zero_smul]))
  have h6 : (B - (B₁ + B₂)) u = (B - B₁) (m₁ u) + (B - B₂) (m₂ u) := by
    conv_lhs => rw [h3]
    simp only [map_add, _root_.sub_apply, _root_.add_apply, h4, h5]
    abel
  rw [h6]
  refine (norm_add_le _ _).trans ((add_le_add (hr₁ _ ?_) (hr₂ _ ?_)).trans ?_)
  · filter_upwards [coeFn_lpSmul hψ₁ u.1, hu] with x a1 a2 hx
    refine a1.trans ?_
    rcases le_or_gt (τ₁ x) 0 with h7 | h7
    · rw [h0 _ (h7.trans zero_le_one), zero_smul]
    · rw [a2 ((h.left x h7).trans_le (hx.trans ((le_max_left _ _).trans (le_max_right _ _)))),
        smul_zero]
  · filter_upwards [coeFn_lpSmul hψ₂ u.1, hu] with x a1 a2 hx
    refine a1.trans ?_
    rcases le_or_gt (τ₂ x) 0 with h7 | h7
    · rw [h0 _ (h7.trans zero_le_one), zero_smul]
    · rw [a2 ((h.right x h7).trans_le (hx.trans ((le_max_right _ _).trans (le_max_right _ _)))),
        smul_zero]
  · have h7 : ‖m₁ u‖ ≤ ‖u‖ := hm hψ₁ u.1
    have h8 : ‖m₂ u‖ ≤ ‖u‖ := hm hψ₂ u.1
    nlinarith [norm_nonneg u]

/-- The index and the flow on the slices of one end. -/
private theorem index_aux
    (hB₁ : IsSliceOperator (h₁.formProduct hf₁ he ht ht₁) (h₁.valueProduct hf₁ he ht ht₁) K₁ B₁)
    (hB₁' : IsSliceOperator (h₁.formProduct hf₁ he ht ht₁) (h₁.valueProduct hf₁ he ht ht₁) K₁' B₁')
    (hB₂ : IsSliceOperator (h₂.formProduct hf₂ he ht ht₂) (h₂.valueProduct hf₂ he ht ht₂) K₂ B₂)
    (hinj₁ : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf₁)
      (sliceOperator ht₁ hf₁) K₁))
    (hinj₁' : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf₁)
      (sliceOperator ht₁ hf₁) K₁'))
    (hinj₂ : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf₂)
      (sliceOperator ht₂ hf₂) K₂)) :
    (deformationOperator ht h0 hm +
        (B₁' + B₂) ∘L twistedValue (twistForm q) imaginaryForms he).toLinearMap.index -
      (deformationOperator ht h0 hm +
        (B₁ + B₂) ∘L twistedValue (twistForm q) imaginaryForms he).toLinearMap.index =
      boundedFlow (twistedValue (twistForm q) imaginaryForms hf₁) (sliceOperator ht₁ hf₁)
        K₁ K₁' := by
  have := completeSpace_frameSobolevJets (V := FormSpace) he
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms he) :=
    (isClosed_twistedJets he imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  have := completeSpace_frameSobolevJets (V := FormSpace) hf₁
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms hf₁) :=
    (isClosed_twistedJets hf₁ imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  have h3 : ∀ B, deformationOperator ht h0 hm +
      (B + B₂) ∘L twistedValue (twistForm q) imaginaryForms he = deformationOperator ht h0 hm +
        B₂ ∘L twistedValue (twistForm q) imaginaryForms he +
          B ∘L twistedValue (twistForm q) imaginaryForms he := fun B => by
    rw [add_comm B, ContinuousLinearMap.add_comp, add_assoc]
  rw [h3, h3]
  refine FurtherProofs.PropertyP.index_sub_index_eq_boundedFlow
    (compactResolvent_sliceOperator ht₁ hf₁) (h₁.isProductMap_twistedProduct hf₁ he _)
    (h₁.isProductMap_twistedProduct hf₁ he _)
    ((h₁.isEndOperator_deformationOperator hf₁ he ht ht₁ hτ hC).1.add_of_inner_eq_zero
      fun v g u => h₂.inner_sliceOperator_eq_zero hf₂ he _ _ hB₂
        (ae_twistedProduct_eq_zero h.symm.disjoint h₁ hf₁ he _ v g) _)
    (fun K B hB hK => ?_) hB₁ hB₁' hinj₁ hinj₁'
  rw [← h3]
  exact h.isFredholm_add_sliceOperator h₁ h₂ hf₁ hf₂ he ht ht₁ ht₂ hτ hτG hc₁ hc₂ hG₁ hG₂ hC hB hB₂
    hK hinj₂

/-- The index is that for the operators on the slices. -/
private theorem isFredholm_aux
    (hB₁ : IsSliceOperator (h₁.formProduct hf₁ he ht ht₁) (h₁.valueProduct hf₁ he ht ht₁) K₁ B₁)
    (hB₂ : IsSliceOperator (h₂.formProduct hf₂ he ht ht₂) (h₂.valueProduct hf₂ he ht ht₂) K₂ B₂)
    (h₁' : IsSmallFarOut τ₁ (B - B₁)) (h₂' : IsSmallFarOut τ₂ (B - B₂))
    (hinj₁ : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf₁)
      (sliceOperator ht₁ hf₁) K₁))
    (hinj₂ : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf₂)
      (sliceOperator ht₂ hf₂) K₂)) :
    IsFredholm (deformationOperator ht h0 hm +
        B ∘L twistedValue (twistForm q) imaginaryForms he) ∧
      (deformationOperator ht h0 hm +
          B ∘L twistedValue (twistForm q) imaginaryForms he).toLinearMap.index =
        (deformationOperator ht h0 hm +
          (B₁ + B₂) ∘L twistedValue (twistForm q) imaginaryForms he).toLinearMap.index := by
  have := completeSpace_frameSobolevJets (V := FormSpace) he
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms he) :=
    (isClosed_twistedJets he imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  have h3 := FloerAnalysis.isFredholm_add_compact (h.isFredholm_add_sliceOperator h₁ h₂ hf₁ hf₂ he
    (h0 := h0) (hm := hm) ht ht₁ ht₂ hτ hτG hc₁ hc₂ hG₁ hG₂ hC hB₁ hB₂ hinj₁ hinj₂)
    ((h.isSmallFarOut_sub h₁ h₂ hf₁ hf₂ he ht ht₁ ht₂ hτ hc₁ hc₂ hG₁ hG₂ hB₁ hB₂ h₁'
      h₂').isCompactOperator (he := he) hτ hτG)
  have h4 : deformationOperator ht h0 hm + (B₁ + B₂) ∘L twistedValue (twistForm q) imaginaryForms
      he + (B - (B₁ + B₂)) ∘L twistedValue (twistForm q) imaginaryForms he =
        deformationOperator ht h0 hm + B ∘L twistedValue (twistForm q) imaginaryForms he := by
    rw [add_assoc, ← ContinuousLinearMap.add_comp, add_sub_cancel]
  rwa [h4] at h3

variable (hB₁ : h₁.HasSliceLimit hf₁ he ht ht₁ B K₁) (hB₂ : h₂.HasSliceLimit hf₂ he ht ht₂ B K₂)
  (hinj₁ : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf₁)
    (sliceOperator ht₁ hf₁) K₁))
  (hinj₂ : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf₂)
    (sliceOperator ht₂ hf₂) K₂))
include hB₁ hB₂ hinj₁ hinj₂

/-- **The Fredholm property** if the limits on the slices of both ends have no kernel. -/
theorem isFredholm_of_hasSliceLimit : IsFredholm (deformationOperator ht h0 hm +
    B ∘L twistedValue (twistForm q) imaginaryForms he) := by
  obtain ⟨B₁, hB₁, h₁'⟩ := hB₁
  obtain ⟨B₂, hB₂, h₂'⟩ := hB₂
  exact (h.isFredholm_aux h₁ h₂ hf₁ hf₂ he ht ht₁ ht₂ hτ hτG hc₁ hc₂ hG₁ hG₂ hC hB₁ hB₂ h₁' h₂'
    hinj₁ hinj₂).1

/-- **The index and the flows on the slices of two ends.** -/
theorem index_sub_index_eq_boundedFlow_add (hB₁' : h₁.HasSliceLimit hf₁ he ht ht₁ B' K₁')
    (hB₂' : h₂.HasSliceLimit hf₂ he ht ht₂ B' K₂')
    (hinj₁' : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf₁)
      (sliceOperator ht₁ hf₁) K₁'))
    (hinj₂' : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf₂)
      (sliceOperator ht₂ hf₂) K₂')) :
    (deformationOperator ht h0 hm +
        B' ∘L twistedValue (twistForm q) imaginaryForms he).toLinearMap.index -
      (deformationOperator ht h0 hm +
        B ∘L twistedValue (twistForm q) imaginaryForms he).toLinearMap.index =
      boundedFlow (twistedValue (twistForm q) imaginaryForms hf₁) (sliceOperator ht₁ hf₁) K₁ K₁' +
        boundedFlow (twistedValue (twistForm q) imaginaryForms hf₂) (sliceOperator ht₂ hf₂)
          K₂ K₂' := by
  obtain ⟨B₁, hB₁, h₁'⟩ := hB₁
  obtain ⟨B₂, hB₂, h₂'⟩ := hB₂
  obtain ⟨B₁', hB₁', h₁''⟩ := hB₁'
  obtain ⟨B₂', hB₂', h₂''⟩ := hB₂'
  rw [(h.isFredholm_aux h₁ h₂ hf₁ hf₂ he ht ht₁ ht₂ hτ hτG hc₁ hc₂ hG₁ hG₂ hC hB₁ hB₂ h₁' h₂'
      hinj₁ hinj₂).2,
    (h.isFredholm_aux h₁ h₂ hf₁ hf₂ he ht ht₁ ht₂ hτ hτG hc₁ hc₂ hG₁ hG₂ hC hB₁' hB₂' h₁'' h₂''
      hinj₁' hinj₂').2,
    ← h.index_aux h₁ h₂ hf₁ hf₂ he (h0 := h0) (hm := hm) ht ht₁ ht₂ hτ hτG hc₁ hc₂ hG₁ hG₂ hC hB₁
      hB₁' hB₂ hinj₁ hinj₁' hinj₂,
    ← h.symm.index_aux h₂ h₁ hf₂ hf₁ he (h0 := h0) (hm := hm) ht ht₂ ht₁ hτ hτG hc₂ hc₁ hG₂ hG₁ hC
      hB₂ hB₂' hB₁' hinj₂ hinj₂' hinj₁', add_comm B₂', add_comm B₂]
  ring

end IsTimeUnion

end FurtherProofs.PropertyP
