/-
The index with small slice terms on two ends is that with a weight.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndParameter.Weight
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Sum
import Canon.Lemmas.FurtherProofs.PropertyP.Held.NegativeTerms
import Canon.Lemmas.FurtherProofs.PropertyP.Held.PeakOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Index.UnionLinearization

/-!
# Slice terms on two ends and the index

On a framed four-manifold with two product ends let the perturbation be a small multiple of slice
terms on both ends, whose functions are largest at the limits of a connection.  If these terms
remove the kernels on the slices, then the linearised equation is Fredholm, and its index is that of
the deformation operator with the weight `exp (δ τ)`, if no eigenvalue on the slices lies between
zero and `δ`.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.operator_smul`: multiples of slice terms.
* `FurtherProofs.PropertyP.IsTimeUnion.exists_forall_index_eq`: the index.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow

/-- **Multiples of slice terms** have multiples of the derivative. -/
theorem SliceTerm.operator_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
    [BorelSpace N] [BoundarylessManifold I N] [CompactSpace N] [T2Space N]
    {G : Type*} [Group G] [MulAction G N] [Fintype G]
    {f : Fin 3 → (x : N) → TangentSpace I x} {hf : IsLocalFrameOn I E ∞ f univ} {q : G → ℍ[ℝ]}
    {S : SliceTerm hf q} {β : Fin 3 → N → ℍ[ℝ]} (ht : IsTwist f q) (hβ : IsConnection I q β)
    (c : ℝ) : (c • S).operator hβ = c • S.operator hβ := by
  refine DFunLike.coe_injective ((denseRange_smoothForm (he := hf) ht).equalizer
    ((c • S).operator hβ).continuous (c • S.operator hβ).continuous (funext fun w => ?_))
  refine Subtype.ext (Lp.ext ?_)
  have h1 := Lp.coeFn_smul c (S.operator hβ (smoothForm hf q w)).1
  filter_upwards [coeFn_operator (S := c • S) ht hβ w.2 (coeFn_smoothForm w),
    coeFn_operator (S := S) ht hβ w.2 (coeFn_smoothForm w), h1] with x h2 h3 h4
  refine h2.trans (Eq.trans ?_ h4.symm)
  rw [Pi.smul_apply, h3, formDeriv, formDeriv, SliceTerm.smul_deriv, selfDualForm_smul]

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
  {hf₁ : IsLocalFrameOn J₁ E₁ ∞ f₁ univ} {hf₂ : IsLocalFrameOn J₂ E₂ ∞ f₂ univ}
  {he : IsLocalFrameOn I E ∞ e univ} {S₁ : SliceTerm hf₁ q} {S₂ : SliceTerm hf₂ q}
  {ρ₁ ρ₂ : ℝ → ℝ} {β₁ : Fin 3 → N₁ → ℍ[ℝ]} {β₂ : Fin 3 → N₂ → ℍ[ℝ]} {K₀ : ℝ≥0} {c : ℝ}

/-- **The index with small slice terms on two ends** is that with a weight, if the functions of the
terms are largest at the limits and the terms remove the kernels on the slices. -/
theorem IsTimeUnion.exists_forall_index_eq (h : IsTimeUnion τ₁ τ₂ τ)
    (h₁ : IsProductEnd G f₁ e τ₁ R₁ j₁) (h₂ : IsProductEnd G f₂ e τ₂ R₂ j₂) (ht : IsTwist e q)
    (ht₁ : IsTwist f₁ q) (ht₂ : IsTwist f₂ q) (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (hc₁ : Continuous τ₁)
    (hc₂ : Continuous τ₂) (hG₁ : ∀ (g : G) (x : M), τ₁ (g • x) = τ₁ x)
    (hG₂ : ∀ (g : G) (x : M), τ₂ (g • x) = τ₂ x) (hK₀ : IsEmbedded he q K₀)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (hc : ∀ x i j k, |structureFunction he i j k x| ≤ c)
    (hρ₁ : ∃ T, ∀ t, T < t → ρ₁ t = 1) (hρ₂ : ∃ T, ∀ t, T < t → ρ₂ t = 1)
    (hβ₁ : IsConnection J₁ q β₁) (hβ₂ : IsConnection J₂ q β₂) {δ₁ δ₂ : ℝ} (hS₁ : S₁.IsPeak β₁ δ₁)
    (hS₂ : S₂.IsPeak β₂ δ₂)
    (hinj₁ : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf₁)
      (sliceOperator ht₁ hf₁) (connectionTerm ht₁ hf₁ hβ₁ + S₁.operator hβ₁)))
    (hinj₂ : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf₂)
      (sliceOperator ht₂ hf₂) (connectionTerm ht₂ hf₂ hβ₂ + S₂.operator hβ₂))) {δ : ℝ} (hδ : 0 < δ)
    (hgap₁ : ∀ s ∈ Ioc 0 δ, Function.Injective (perturbed (twistedValue (twistForm q)
      imaginaryForms hf₁) (sliceOperator ht₁ hf₁) (connectionTerm ht₁ hf₁ hβ₁ +
        -s • ContinuousLinearMap.id ℝ _)))
    (hgap₂ : ∀ s ∈ Ioc 0 δ, Function.Injective (perturbed (twistedValue (twistForm q)
      imaginaryForms hf₂) (sliceOperator ht₂ hf₂) (connectionTerm ht₂ hf₂ hβ₂ +
        -s • ContinuousLinearMap.id ℝ _))) :
    ∃ κ₀ > (0 : ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ P : Perturbation (I := I) e q,
      P.IsEndTerm S₁ τ₁ R₁ j₁ ρ₁ → P.IsEndTerm S₂ τ₂ R₂ j₂ ρ₂ → ∀ (A : Fin 4 → M → ℍ[ℝ])
        (hA : IsConnection I q A) (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)),
        HasFormLimit τ₁ R₁ j₁ A β₁ → HasFormLimit τ₂ R₂ j₂ A β₂ →
          IsFredholm (sliceDeriv (κ • P) ht hA hm hK₀ hd 0) ∧
          (sliceDeriv (κ • P) ht hA hm hK₀ hd 0).toLinearMap.index =
            (weightedDeformation ht hA hm hτ hτG δ).toLinearMap.index := by
  have := completeSpace_frameSobolevJets (V := FormSpace) hf₁
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms hf₁) :=
    (isClosed_twistedJets hf₁ imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  have := completeSpace_frameSobolevJets (V := FormSpace) hf₂
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms hf₂) :=
    (isClosed_twistedJets hf₂ imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  have hi₁ := hgap₁ δ ⟨hδ, le_rfl⟩
  have hi₂ := hgap₂ δ ⟨hδ, le_rfl⟩
  obtain ⟨κ₁, hκ₁, H₁⟩ := exists_boundedFlow_smul_eq_zero (compactResolvent_sliceOperator ht₁ hf₁)
    (connectionTerm_mem_symmOps ht₁ hf₁ hβ₁) hδ hgap₁ (SliceTerm.operator_mem_symmOps ht₁ hβ₁)
    (hS₁.inner_operator_nonpos hβ₁ ht₁) hinj₁
  obtain ⟨κ₂, hκ₂, H₂⟩ := exists_boundedFlow_smul_eq_zero (compactResolvent_sliceOperator ht₂ hf₂)
    (connectionTerm_mem_symmOps ht₂ hf₂ hβ₂) hδ hgap₂ (SliceTerm.operator_mem_symmOps ht₂ hβ₂)
    (hS₂.inner_operator_nonpos hβ₂ ht₂) hinj₂
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun κ hκ P hP₁ hP₂ A hA hm hl₁ hl₂ => ?_⟩
  obtain ⟨hk₁, hF₁⟩ := H₁ κ ⟨hκ.1, hκ.2.trans (min_le_left _ _)⟩
  obtain ⟨hk₂, hF₂⟩ := H₂ κ ⟨hκ.1, hκ.2.trans (min_le_right _ _)⟩
  have h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ]) := isConnection_zero I
  have hm0 : MemLp (deformationPotential he 0) ∞ (frameVolume e) :=
    memLp_top_deformationPotential (fun _ => continuous_const) hc (K := 0) fun i x => by simp
  obtain ⟨B, hB₁, hB₂, hB⟩ := h₁.exists_hasSliceLimit_pair (hf₁ := hf₁) (hf₂ := hf₂) h₂ ht ht₁ ht₂
    (h0 := h0) (hm0 := hm0) hA hm hβ₁ hβ₂ hl₁ hl₂
  have hP₁' := h₁.hasSliceLimit_perturbationTerm ht ht₁ hc₁ hG₁ (hP₁.smul κ) hρ₁ hA hβ₁ hl₁ hK₀ hd
    (SliceTerm.operator_mem_symmOps ht₁ hβ₁) fun _ _ =>
      SliceTerm.coeFn_operator_twistedValue ht₁ hβ₁
  have hP₂' := h₂.hasSliceLimit_perturbationTerm ht ht₂ hc₂ hG₂ (hP₂.smul κ) hρ₂ hA hβ₂ hl₂ hK₀ hd
    (SliceTerm.operator_mem_symmOps ht₂ hβ₂) fun _ _ =>
      SliceTerm.coeFn_operator_twistedValue ht₂ hβ₂
  rw [SliceTerm.operator_smul ht₁ hβ₁] at hP₁'
  rw [SliceTerm.operator_smul ht₂ hβ₂] at hP₂'
  have hW₁ := h₁.hasSliceLimit_weightTerm_of_eq hf₁ he ht ht₁ hτ hτG hc₁ h.left (-δ)
  have hW₂ := h₂.hasSliceLimit_weightTerm_of_eq hf₂ he ht ht₂ hτ hτG hc₂ h.right (-δ)
  have hD : sliceDeriv (κ • P) ht hA hm hK₀ hd 0 = deformationOperator ht h0 hm0 +
      (B + perturbationTerm (κ • P) hA hK₀ ht hd 0) ∘L
        twistedValue (twistForm q) imaginaryForms he := by
    rw [ContinuousLinearMap.add_comp, ← perturbationDeriv_eq_comp, ← add_assoc, ← hB]
    simp [sliceDeriv]
  have hW : weightedDeformation ht hA hm hτ hτG δ = deformationOperator ht h0 hm0 +
      (B + weightTerm ht he hτ hτG (-δ)) ∘L twistedValue (twistForm q) imaginaryForms he := by
    rw [ContinuousLinearMap.add_comp, ← add_assoc, ← hB, weightedDeformation]
  have h1 := IsProductEnd.HasSliceLimit.add h₁ hf₁ he ht ht₁ hB₁ hP₁'
  have h2 := IsProductEnd.HasSliceLimit.add h₂ hf₂ he ht ht₂ hB₂ hP₂'
  have h3 := IsProductEnd.HasSliceLimit.add h₁ hf₁ he ht ht₁ hB₁ hW₁
  have h4 := IsProductEnd.HasSliceLimit.add h₂ hf₂ he ht ht₂ hB₂ hW₂
  rw [hD, hW]
  refine ⟨h.isFredholm_of_hasSliceLimit h₁ h₂ hf₁ hf₂ he ht ht₁ ht₂ hτ hτG hc₁ hc₂ hG₁ hG₂ hc h1 h2
    hk₁ hk₂, ?_⟩
  exact sub_eq_zero.1 ((h.index_sub_index_eq_boundedFlow_add h₁ h₂ hf₁ hf₂ he ht ht₁ ht₂ hτ hτG hc₁
    hc₂ hG₁ hG₂ hc h3 h4 hi₁ hi₂ h1 h2 hk₁ hk₂).trans
      ((congrArg₂ (· + ·) hF₁ hF₂).trans (add_zero 0)))

end FurtherProofs.PropertyP
