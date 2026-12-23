/-
Flows of operators of Dirac type on the completion of the smooth sections.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.Completion
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.Negative
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.ZeroPart
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndAdjoint

/-!
# Flows on the completion of the smooth sections

On a closed framed three-manifold let two operators of Dirac type with parts of order zero map the
smooth sections onto themselves.  The flow between them is minus the flow of the negative operators
on the completion of the smooth sections, where the first one is given by its inverse.

## Main result

* `FurtherProofs.MonopoleKnot.IsZeroPart.boundedFlow_completion`: the theorem.
-/

open Set MeasureTheory Manifold Module UniformSpace
open FarTopology.InstantonClosed SpectralFlow SpectralFlow.CompactResolvent
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {σ : Fin 3 → F →L[ℝ] F}

/-- **The flow on the completion of the smooth sections.** -/
theorem IsZeroPart.boundedFlow_completion (hσ : IsCliffordSystem σ)
    {Z Z' : Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e)} {T T' : End ℝ (FrameFields he F)}
    (hZ : IsZeroPart σ Z T) (hZ' : IsZeroPart σ Z' T') (hT : T.IsSymmetric) (hT' : T'.IsSymmetric)
    (hs : Function.Surjective T) (hs' : Function.Surjective T')
    {D L : Completion (FrameFields he F) →L[ℝ] Completion (FrameFields he F)}
    (hDc : IsCompactOperator D) (hDs : (D : End ℝ (Completion (FrameFields he F))).IsSymmetric)
    (hDi : Function.Injective D)
    (hD : ∀ v : FrameFields he F, D (-T v : FrameFields he F) = (v : Completion (FrameFields he F)))
    (hL : ∀ v : FrameFields he F, L v =
      ((-T' v : FrameFields he F) : Completion (FrameFields he F)) - (-T v : FrameFields he F)) :
    boundedFlow D (.id ℝ (Completion (FrameFields he F))) 0 L =
      -boundedFlow (SeibergWitten.jetValue he F) (diracL he σ _ isFrameChange_one) Z Z' := by
  have := completeSpace_frameSobolevJets (V := F) he
  have hcr := compactResolvent_diracL hσ he (isFrameChange_one (I := I) (M := M))
  have s0 := hZ.mem_symmOps hσ hT
  have s1 := hZ'.mem_symmOps hσ hT'
  have hker : ∀ {Z : Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e)}
      {T : End ℝ (FrameFields he F)}, IsZeroPart σ Z T → Z ∈ symmOps _ → Function.Surjective T →
        eigenCount (toPMap (SeibergWitten.jetValue he F)
          (perturbed (SeibergWitten.jetValue he F) (diracL he σ _ isFrameChange_one) Z)) {0} = 0 :=
    fun {Z T} hZ hZs hs => eigenCount_singleton_zero hcr.injective
      (injective_of_denseRange (toLpIsometry F he) denseRange_toLpIsometry hs
        (compactResolvent_perturbed hcr hZs) hZ)
  rw [← boundedFlow_neg hcr s0 s1 ((hker hZ s0 hs).trans (hker hZ' s1 hs').symm)]
  have hneg : ∀ {Z : Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e)}
      {T : End ℝ (FrameFields he F)}, IsZeroPart σ Z T → ∀ v : FrameFields he F,
        perturbed (SeibergWitten.jetValue he F) (-diracL he σ _ isFrameChange_one) (-Z)
          (smoothJet he ⟨v, v.contMDiff⟩) = toLpIsometry F he ((-T) v) := fun {Z T} hZ v => by
    rw [LinearMap.neg_apply, map_neg]
    refine Eq.trans ?_ (congrArg Neg.neg (hZ v))
    simp only [perturbed_apply, neg_apply, neg_add]
  have hsymm : ∀ {Z : Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e)}, Z ∈ symmOps _ →
      -Z ∈ symmOps (Lp F 2 (frameVolume e)) := fun hZ => by
    simpa only [neg_one_smul] using smul_mem_symmOps hZ (-1)
  exact MonopoleKnot.boundedFlow_completion (toLpIsometry F he) denseRange_toLpIsometry
    (T := -T) (neg_surjective.comp hs) (PropertyP.compactResolvent_neg hcr) (hsymm s0) (hsymm s1)
    jetValue_smoothJet (T' := -T') (hneg hZ) (hneg hZ') hDc hDs hDi hD hL

end FurtherProofs.MonopoleKnot
