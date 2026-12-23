/-
The handlebodies of an official Heegaard diagram as bodies of a based surface.
-/
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.System
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.SurfaceSplitting
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StageVertex
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SewnReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.DyingLoops

/-!
# The handlebodies of a diagram

The circles of an official Heegaard diagram of a based three-manifold are complete systems of the
loops that die in its two handlebodies.

## Main results

* `FurtherProofs.FloerNaturality.isReadBy_lower`: the lower circles.
* `FurtherProofs.FloerNaturality.isReadBy_upper`: the upper circles.
-/

noncomputable section

open Set Function Metric Topology Canon FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Real

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- A circle that bounds a disc, as a closed curve. -/
theorem boundsIn_ofCircle {F : BasedSurface} {M : Type*} [TopologicalSpace M] {i : C(F, M)}
    {A : Set M} {c : Circle → F} (hc : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ c)
    (h : MOV.BoundsDiscIn A (i ∘ c)) : BoundsIn i (SimpleClosedCurve.ofCircle c hc) A := by
  classical
  obtain ⟨G, hG, hGc⟩ := h
  obtain ⟨D, hD⟩ : ∃ D : ℂ → M, ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), D z = G ⟨z, hz⟩ :=
    ⟨fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then G ⟨z, hz⟩ else i F.point,
      fun z hz => dif_pos hz⟩
  refine ⟨D, ?_, fun z hz => hD z hz ▸ hG (mem_range_self _), fun t => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact G.continuous.congr fun z => (hD z z.2).symm
  · rw [hD _ (by rw [mem_closedBall_zero_iff, Circle.norm_coe])]
    exact hGc _ _ rfl

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} {F : BasedSurface}
  {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {i : C(F, X.carrier)}

/-- The circles of a system that bound discs in one part of the splitting are a complete system of
the loops that die there. -/
theorem isReadBy_dyingLoops (hg : 0 < D.genus) (hw : d D.basepoint = F.point)
    (hi : ∀ x, i (d x) = D.inclusion x) {H₁ H₂ : Set X.carrier}
    (hH : Manifold3.IsHeegaardSplitting D.genus H₁ H₂) (hr : range D.inclusion = H₁ ∩ H₂)
    {γ : Fin (D.genus + 1 - 1) → Circle → D.Surface}
    (hγ : FloerTheory.AbsoluteGrading.IsPointedSystem D.basepoint γ)
    (hb : ∀ k, MOV.BoundsDiscIn H₁ (D.inclusion ∘ γ k)) (h : ∀ x, i x ∈ H₁) :
    (dyingLoops i h).IsReadBy d γ := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := SmoothEmbedding.isManifold_real D.Surface
  have : CompactSpace D.Surface := hγ.isOfType.compactSpace
  have hc := D.isDiagram.complexStructure
  obtain ⟨N, -, rfl, rfl⟩ := Bridge.exists_node_of_isSmoothHeegaardSplitting (M := X.toClosed)
    (Grid.isSmoothHeegaardSplitting_of_isEmbedding hH hc.contMDiff hc.isEmbedding
      hc.injective_mfderiv hr)
  have hs := fun k => Sutured.Slides.isSmoothEmbedding_diffeomorph_comp d (hγ.isSmoothEmbedding k)
  have he : i = D.inclusion ∘ d.symm := funext fun x => by
    rw [comp_apply, ← hi, d.apply_symm_apply]
  refine ⟨fun k => SimpleClosedCurve.ofCircle (d ∘ γ k) (hs k), ?_, fun k => by
    rw [SimpleClosedCurve.range_ofCircle, range_comp]⟩
  refine isCompleteSystem_dyingLoops (M := X.toClosed) (MOV.isSide_lowSide N) ?_ ?_ h
    hg (hγ.isOfType.of_homeomorph d.toHomeomorph) ?_ ?_ ?_ fun k => ?_
  · rw [he]
    exact isSmoothEmbedding_comp_diffeomorph
      (Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hc.contMDiff
        hc.isEmbedding.injective hc.injective_mfderiv) d.symm
  · rw [he, show range (D.inclusion ∘ d.symm) = range D.inclusion from
      d.symm.toHomeomorph.surjective.range_comp D.inclusion, hr, frontier,
      N.middle.isOpen_lowSide.interior_eq, sdiff_eq]
  · simp only [SimpleClosedCurve.range_ofCircle, range_comp]
    exact fun j k hjk => disjoint_image_of_injective d.injective (hγ.disjoint hjk)
  · intro k
    rw [SimpleClosedCurve.range_ofCircle, ← hw, range_comp]
    exact fun h => hγ.notMem k ((d.injective.mem_set_image (f := d)).1 h)
  · simp only [SimpleClosedCurve.range_ofCircle, range_comp, ← image_iUnion]
    rw [← image_compl_eq (f := d) d.bijective]
    exact hγ.isConnected_compl.image d d.continuous.continuousOn
  · refine boundsIn_ofCircle (hs k) ?_
    rw [show i ∘ d ∘ γ k = D.inclusion ∘ γ k from funext fun u => hi _]
    exact hb k

/-- **The lower circles** are a complete system of the loops that die in the lower handlebody. -/
theorem isReadBy_lower (hg : 0 < D.genus) (hw : d D.basepoint = F.point)
    (hi : ∀ x, i (d x) = D.inclusion x) (h : ∀ x, i x ∈ D.lowerBody) :
    (dyingLoops i h).IsReadBy d D.lower :=
  isReadBy_dyingLoops hg hw hi D.isDiagram.complexStructure.isHeegaardSplitting
    D.isDiagram.complexStructure.range_eq (FloerTheory.AbsoluteGrading.isPointedSystem_lower D)
    (fun k => let ⟨G, hG, hr, _, hGγ⟩ := D.isDiagram.isPointed.lower_bounds k
      ⟨⟨G, hG.continuous⟩, hr, hGγ⟩) h

/-- **The upper circles** are a complete system of the loops that die in the upper handlebody. -/
theorem isReadBy_upper (hg : 0 < D.genus) (hw : d D.basepoint = F.point)
    (hi : ∀ x, i (d x) = D.inclusion x) (h : ∀ x, i x ∈ D.upperBody) :
    (dyingLoops i h).IsReadBy d D.upper :=
  isReadBy_dyingLoops hg hw hi D.isDiagram.complexStructure.isHeegaardSplitting.symm
    (D.isDiagram.complexStructure.range_eq.trans (inter_comm _ _))
    (FloerTheory.AbsoluteGrading.isPointedSystem_upper D)
    (fun k => let ⟨G, hG, hr, _, hGγ⟩ := D.isDiagram.isPointed.upper_bounds k
      ⟨⟨G, hG.continuous⟩, hr, hGγ⟩) h

end FurtherProofs.FloerNaturality

end
