/-
The first square in the pants of a slide of a β-circle.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.CommonComponent
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.SquareStage
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.WiderPants

/-!
# The first square in the pants of a slide

An isotopy on the side of the diagram leads from the β-circles to a full stage with a square between
the two circles of a slide, in the moved pants.

## Main results

* `FurtherProofs.BorderedSlides.IsSlidePants.exists_square`: the square.
-/

open scoped Manifold ContDiff
open Set Metric BorderedFloer BorderedFloer.Gluing FloerAnalysis
open Manifold3 (circleSet)
open FloerAnalysis.HS (PantsShape roundCircle)
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {i j : Fin H.genus}
  {p : PantsShape} {ψ : ℂ → H.Surface} {O : Set ℂ}

/-- **The first square in the pants of a slide.** -/
theorem IsSlidePants.exists_square (hp : IsSlidePants H i j p ψ O)
    (C : AnalyticBorderedDiagram Z.reverse) (hk : 0 < k) :
    ∃ (γ : Fin C.genus → Circle → Capped C H) (n : ℕ) (w : Fin n → Capped C H)
      (φ : Capped C H → Capped C H), Canon.IsIsotopicToIdIn (𝓡 2) (outer C H) φ ∧
        IsFull γ w (betaFamily C H) (fun l => φ ∘ betaFamily C H l) ∧
        2 < (range (φ ∘ betaFamily C H i) ∩ circleSet (lowerCircle C H)).encard ∧
        ∃ (G : (stageSystem γ (fun l => φ ∘ betaFamily C H l) w).CurveFrame
            (cappedFrame C H).orientation)
          (u : (stageSystem γ (fun l => φ ∘ betaFamily C H l) w).Dart),
          (u.1 : Capped C H) ∈ range (φ ∘ betaFamily C H i) ∧
          ((G.toSquareMap.sA u).1 : Capped C H) ∈ range (φ ∘ betaFamily C H j) ∧
          G.toSquareMap.sB (G.toSquareMap.sA u) = G.toSquareMap.sA (G.toSquareMap.sB u) ∧
          (stageSystem γ (fun l => φ ∘ betaFamily C H l) w).regionSet
            (dartRegion G.isTransverse u) ⊆ φ '' (right C H '' (ψ '' p.pants)) := by
  obtain ⟨γ, n, w, φ, hφ, hfull, h3, hroom⟩ := hp.exists_common_component C hk
  have hid : ∀ z ∉ outer C H, φ z = z := by
    obtain ⟨F, -, -, -, rfl, K₀, -, hK₀, hout⟩ := hφ
    exact fun z hz => hout 1 z fun h => hz (hK₀ h)
  obtain ⟨Φ, rfl⟩ := hφ.exists_diffeomorph
  obtain ⟨G⟩ := hfull.isFreeSystem.exists_frame w
  obtain ⟨z₀, hz₀, hl⟩ := hroom G
  have hout : roundCircle p.outLeft p.outRight ⊆ p.pants := fun _ hz =>
    (mem_pants_of_mem_outer hz).1
  have hT : IsClosed (right C H '' (ψ '' roundCircle p.outLeft p.outRight)) :=
    (hp.isCompact_capped C (isClosed_eq (by unfold HS.roundForm; fun_prop) continuous_const)
      hout).isClosed
  have hoff := hp.disjoint_capped C hout
    (Set.disjoint_left.2 fun _ hz hz' => (mem_pants_of_mem_old hz').2.ne hz)
    (Set.disjoint_left.2 fun _ hz hz' => (mem_pants_of_mem_kept hz').2.ne hz)
  have hW : IsWider (betaFamily C H) i j (right C H '' (ψ '' p.pants) \
      right C H '' (ψ '' roundCircle p.outLeft p.outRight)) (right C H '' (ψ '' p.pants)) :=
    { subset := sdiff_subset
      subset_outer := hp.capped_subset_outer C
      isClosed := (hp.isCompact_capped C p.isCompact_pants.isClosed Subset.rfl).isClosed
      isPreconnected_compl := hp.isPreconnected_compl_capped C
      circles_subset := fun z hz => ⟨hp.range_subset_capped C hz, fun hzT =>
        hz.elim (Set.disjoint_left.1 (hoff i) hzT) (Set.disjoint_left.1 (hoff j) hzT)⟩
      exists_rim := ⟨_, hT, disjoint_sdiff_left, hp.frontier_capped_subset C⟩ }
  have hW' := hW.image Φ.toHomeomorph hid
  rw [image_sdiff Φ.toHomeomorph.injective] at hW'
  obtain ⟨χ, hχ, hχl, hfull', G', u, hi, hj, hu, hR⟩ := hfull.exists_square hp.ne
    (Φ.toHomeomorph.isClosedMap _ hT) hW' h3 G
    (image_mono (image_mono (image_mono (openPants_subset p))) hz₀) fun l h => by
      obtain ⟨l', u, v, hl', hu, -, hs⟩ := hl l h
      exact ⟨l', u, v, hl', hu, hs⟩
  refine ⟨γ, n, w, χ ∘ Φ, hχ.comp hφ, hfull', ?_, G', u, hi, hj, hu, ?_⟩
  · rwa [show (χ ∘ Φ) ∘ betaFamily C H i = Φ ∘ betaFamily C H i from hχl i hp.ne]
  · rwa [image_comp]

end FurtherProofs.BorderedSlides

end
