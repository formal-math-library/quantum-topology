/-
The index of the deformation operator with a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndSlices
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SmallFarOut

/-!
# The index with a product end

On a framed four-manifold with a product end consider the deformation operator of the zero
connection plus a bounded operator of order zero which is close far out to an operator `K` on the
slices.  If the operator on the slices with the term `K` has no kernel, it is Fredholm.  The index
changes with `K` by the spectral flow on the slices.

## Main definitions

* `FurtherProofs.PropertyP.IsProductEnd.HasSliceLimit`: operators with a limit on the slices.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.isFredholm_of_hasSliceLimit`: the Fredholm property.
* `FurtherProofs.PropertyP.IsProductEnd.index_sub_index_eq_boundedFlow`: the index.
-/

open scoped Manifold ContDiff ENNReal Matrix Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Module
open ContinuousLinearMap (IsFredholm adjoint)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- Operators with a further part of order zero. -/
theorem twistedOperator_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {γ : ι → V →L[ℝ] W} {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {s : G → W →L[ℝ] W}
    {W₀ : Submodule ℝ W} (ht : IsTwist e q) (h : IsTwistedSymbol γ r V₀ s W₀)
    (b B : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)) :
    twistedOperator ht h he (b + B) = twistedOperator ht h he b + B ∘L twistedValue r V₀ he :=
  ContinuousLinearMap.ext fun A => Subtype.ext (by
    have h1 := coe_twistedOperator (he := he) (b := b + B) ht h A
    have h2 := coe_twistedOperator (he := he) (b := b) ht h A
    refine h1.trans (Eq.trans (add_assoc _ _ _).symm (congrArg (· + _) h2.symm)))

theorem twistedAdjoint_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {γ : ι → V →L[ℝ] W} {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {s : G → W →L[ℝ] W}
    {W₀ : Submodule ℝ W} (ht : IsTwist e q) (h : IsTwistedSymbol γ r V₀ s W₀) {C : ℝ}
    (hC : ∀ x i j k, |structureFunction he i j k x| ≤ C)
    (b B : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)) :
    twistedAdjoint ht h hC (b + B) = twistedAdjoint ht h hC b +
      adjoint B ∘L twistedValue s W₀ he := by
  have h1 := twistedOperator_add (he := he) ht h.adjoint (adjoint b - twistedField
    (frameVolume e) _ (memLp_top_divergence hC _) (isTwistedField_divergence ht h he)) (adjoint B)
  rw [sub_add_eq_add_sub, ← map_add] at h1
  exact h1

namespace IsProductEnd

variable (h : IsProductEnd G f e τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
  (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f q)
  {h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ])}
  {hm : MemLp (deformationPotential he 0) ∞ (frameVolume e)}
  {K : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) →L[ℝ]
    ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f))}
  {B : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}

/-- **The Fredholm property** if the operator on the slices has no kernel. -/
theorem isFredholm_add_sliceOperator (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) {C : ℝ}
    (hC : ∀ x i j k, |structureFunction he i j k x| ≤ C)
    (hB : IsSliceOperator (h.formProduct hf he ht ht') (h.valueProduct hf he ht ht') K B)
    (hinj : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf)
      (sliceOperator ht' hf) K)) :
    IsFredholm (deformationOperator ht h0 hm +
        B ∘L twistedValue (twistForm q) imaginaryForms he) ∧
      (deformationOperator ht h0 hm +
          B ∘L twistedValue (twistForm q) imaginaryForms he).toLinearMap.index =
        (finrank ℝ (deformationOperator ht h0 hm +
          B ∘L twistedValue (twistForm q) imaginaryForms he).ker : ℤ) -
          finrank ℝ (deformationAdjoint ht h0 hC hm +
            adjoint B ∘L twistedValue (twistForm q) imaginaryForms he).ker := by
  have hr := ht.isIsometricAction_twistForm
  have := completeSpace_frameSobolevJets (V := FormSpace) hf
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms hf) :=
    (isClosed_twistedJets hf imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  set b₀ := twistedField (frameVolume e) _ hm (ht.isTwistedField_deformationPotential h0)
  have hs := ht.isTwistedSymbol_deformationSymbol
  have h1 : deformationOperator ht h0 hm + B ∘L twistedValue (twistForm q) imaginaryForms he =
      twistedOperator ht hs he (b₀ + B) := (twistedOperator_add ht hs b₀ B).symm
  have h2 : twistedAdjoint ht hs hC (b₀ + B) = deformationAdjoint ht h0 hC hm +
      adjoint B ∘L twistedValue (twistForm q) imaginaryForms he := twistedAdjoint_add ht hs hC b₀ B
  obtain ⟨hD, hD'⟩ := h.isEndOperator_deformationOperator hf he ht ht' (h0 := h0) (hm := hm) hτ hC
  have hT := compactResolvent_perturbed (compactResolvent_sliceOperator ht' hf) hB.symm
  rw [h1, ← h2]
  refine isFredholm_twistedOperator hτ hτG ht hs hC ?_ ?_ ?_
  · have h3 : extendTwisted (b₀ + B) = extendTwisted b₀ + extendTwisted B := rfl
    rw [h3]
    exact (isLayered_twistedField hτG hm _).add (h.isLayered_sliceOperator hf he _ _ hτG hB)
  · rw [← h1]
    exact h.isCoerciveFarOut_of_isEndOperator hf he _ _ ht ht' hr hT hinj (hD.add_sliceOperator hB)
  · rw [h2]
    have hB' := hD'.neg_add_sliceOperator (hB.adjoint (h.isProductMap_twistedProduct hf he _)
      (h.isProductMap_twistedProduct hf he _))
    obtain ⟨R, C, h3⟩ := h.isCoerciveFarOut_of_isEndOperator hf he
      (h.isTurnField_value he ht ht').1 (h.isTurnField he ht ht').1 ht ht' hr
      (compactResolvent_neg hT) (neg_injective.comp hinj) hB'
    exact ⟨R, C, fun A hA => (h3 A hA).trans_eq (by rw [_root_.neg_apply, norm_neg])⟩

/-- Far out the operator `B` is close to the operator `K` on each slice. -/
def HasSliceLimit (B : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e))
    (K : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) →L[ℝ]
      ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f))) : Prop :=
  ∃ B₀, IsSliceOperator (h.formProduct hf he ht ht') (h.valueProduct hf he ht ht') K B₀ ∧
    IsSmallFarOut τ (B - B₀)

variable {K' : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) →L[ℝ]
    ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f))}
  {B' : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}

omit [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space N] [Fintype G] in
theorem HasSliceLimit.add (hB : h.HasSliceLimit hf he ht ht' B K)
    (hB' : h.HasSliceLimit hf he ht ht' B' K') :
    h.HasSliceLimit hf he ht ht' (B + B') (K + K') := by
  obtain ⟨B₀, hB₀, hB⟩ := hB
  obtain ⟨B₀', hB₀', hB'⟩ := hB'
  exact ⟨B₀ + B₀', hB₀.add hB₀', by
    rw [add_sub_add_comm]
    exact hB.add hB'⟩

variable (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) {C : ℝ}
  (hC : ∀ x i j k, |structureFunction he i j k x| ≤ C)
include hτ hτG hC

private theorem isFredholm_aux {B₀ : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hB₀ : IsSliceOperator (h.formProduct hf he ht ht') (h.valueProduct hf he ht ht') K B₀)
    (hB : IsSmallFarOut τ (B - B₀))
    (hinj : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf)
      (sliceOperator ht' hf) K)) :
    IsFredholm (deformationOperator ht h0 hm +
        B ∘L twistedValue (twistForm q) imaginaryForms he) ∧
      (deformationOperator ht h0 hm +
          B ∘L twistedValue (twistForm q) imaginaryForms he).toLinearMap.index =
        (deformationOperator ht h0 hm +
          B₀ ∘L twistedValue (twistForm q) imaginaryForms he).toLinearMap.index := by
  have := completeSpace_frameSobolevJets (V := FormSpace) he
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms he) :=
    (isClosed_twistedJets he imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  have h1 := FloerAnalysis.isFredholm_add_compact (h.isFredholm_add_sliceOperator hf he ht ht'
    (h0 := h0) (hm := hm) hτ hτG hC hB₀ hinj).1 (hB.isCompactOperator (he := he) hτ hτG)
  have h2 : deformationOperator ht h0 hm + B₀ ∘L twistedValue (twistForm q) imaginaryForms he +
      (B - B₀) ∘L twistedValue (twistForm q) imaginaryForms he = deformationOperator ht h0 hm +
        B ∘L twistedValue (twistForm q) imaginaryForms he := by
    rw [add_assoc, ← ContinuousLinearMap.add_comp, add_sub_cancel]
  rwa [h2] at h1

/-- **The Fredholm property** if the limit on the slices has no kernel. -/
theorem isFredholm_of_hasSliceLimit (hB : h.HasSliceLimit hf he ht ht' B K)
    (hinj : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf)
      (sliceOperator ht' hf) K)) :
    IsFredholm (deformationOperator ht h0 hm +
      B ∘L twistedValue (twistForm q) imaginaryForms he) := by
  obtain ⟨B₀, hB₀, hB⟩ := hB
  exact (h.isFredholm_aux hf he ht ht' hτ hτG hC hB₀ hB hinj).1

/-- **The index and the flow on the slices.** -/
theorem index_sub_index_eq_boundedFlow (hB : h.HasSliceLimit hf he ht ht' B K)
    (hB' : h.HasSliceLimit hf he ht ht' B' K')
    (hinj : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf)
      (sliceOperator ht' hf) K))
    (hinj' : Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms hf)
      (sliceOperator ht' hf) K')) :
    (deformationOperator ht h0 hm +
        B' ∘L twistedValue (twistForm q) imaginaryForms he).toLinearMap.index -
      (deformationOperator ht h0 hm +
        B ∘L twistedValue (twistForm q) imaginaryForms he).toLinearMap.index =
      boundedFlow (twistedValue (twistForm q) imaginaryForms hf) (sliceOperator ht' hf) K K' := by
  obtain ⟨B₀, hB₀, hB⟩ := hB
  obtain ⟨B₀', hB₀', hB'⟩ := hB'
  have := completeSpace_frameSobolevJets (V := FormSpace) he
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms he) :=
    (isClosed_twistedJets he imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  have := completeSpace_frameSobolevJets (V := FormSpace) hf
  have : CompleteSpace ↥(twistedJets (twistForm q) imaginaryForms hf) :=
    (isClosed_twistedJets hf imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  rw [(h.isFredholm_aux hf he ht ht' hτ hτG hC hB₀ hB hinj).2,
    (h.isFredholm_aux hf he ht ht' hτ hτG hC hB₀' hB' hinj').2]
  exact FurtherProofs.PropertyP.index_sub_index_eq_boundedFlow
    (compactResolvent_sliceOperator ht' hf) (h.isProductMap_twistedProduct hf he _)
    (h.isProductMap_twistedProduct hf he _)
    (h.isEndOperator_deformationOperator hf he ht ht' hτ hC).1
    (fun K B hB hK => (h.isFredholm_add_sliceOperator hf he ht ht' hτ hτG hC hB hK).1)
    hB₀ hB₀' hinj hinj'

end IsProductEnd

end FurtherProofs.PropertyP
