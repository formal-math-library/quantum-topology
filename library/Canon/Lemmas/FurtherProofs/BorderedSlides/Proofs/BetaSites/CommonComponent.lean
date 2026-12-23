/-
The two circles of the pants of a slide next to one component.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.PantsChain
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.PantsStage

/-!
# The circles of the pants next to one component

The inside of the pants of a slide of a β-circle is off the β-circles and the outer circle of the
pants, and both circles of the slide are limits of it.  So fingers lead to a full stage where both
are next to one component inside the moved pants.

## Main results

* `FurtherProofs.BorderedSlides.IsSlidePants.exists_common_component`: the full stage.
-/

open scoped Manifold ContDiff
open Set Function BorderedFloer BorderedFloer.Gluing FloerAnalysis
open Manifold3 (circleSet)
open Canon.Floer.Heegaard.CurveSystem
open FloerAnalysis.HS (PantsShape roundCircle)
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {i j : Fin H.genus}
  {p : PantsShape} {ψ : ℂ → H.Surface} {O : Set ℂ}

/-- **The two circles of the pants next to one component.**  An isotopy on the side of the diagram
leads to a full stage where both circles are next to one component off the curves and off the moved
outer circle of the pants, and the first circle has three crossings. -/
theorem IsSlidePants.exists_common_component (hp : IsSlidePants H i j p ψ O)
    (C : AnalyticBorderedDiagram Z.reverse) (hk : 0 < k) :
    ∃ (γ : Fin C.genus → Circle → Capped C H) (n : ℕ) (w : Fin n → Capped C H)
      (φ : Capped C H → Capped C H), Canon.IsIsotopicToIdIn (𝓡 2) (outer C H) φ ∧
        IsFull γ w (betaFamily C H) (fun l => φ ∘ betaFamily C H l) ∧
        2 < (range (φ ∘ betaFamily C H i) ∩ circleSet (lowerCircle C H)).encard ∧
        ∀ G : (stageSystem γ (fun l => φ ∘ betaFamily C H l) w).CurveFrame
            (cappedFrame C H).orientation,
          ∃ z₀ ∈ φ '' (right C H '' (ψ '' openPants p)), ∀ l, l = i ∨ l = j → ∃ l' u v,
            upperIndex C H l' = .inr l ∧ u ∉ G.times false l' ∧
            G.core false l' u ∉ φ '' (right C H '' (ψ '' roundCircle p.outLeft p.outRight)) ∧
            SideIn G (φ '' (right C H '' (ψ '' roundCircle p.outLeft p.outRight)))
              z₀ false l' u v := by
  obtain ⟨γ, n, w, φ₀, hφ₀, hfull, h3⟩ := exists_isFull_betaFamily C H hk i
  obtain ⟨Φ, rfl⟩ := hφ₀.exists_diffeomorph
  obtain ⟨O', hf, hpO', -, -⟩ := exists_isDisc_right C hp.isDisc hp.subset hp.disjoint_chart
  have hin := openPants_subset p
  have hout : roundCircle p.outLeft p.outRight ⊆ p.pants := fun _ hz =>
    (mem_pants_of_mem_outer hz).1
  -- the inside and the outer circle miss the β-circles
  have hmiss : ∀ {X : Set ℂ}, X ⊆ p.pants → Disjoint X (roundCircle p.oldLeft p.oldRight) →
      Disjoint X (roundCircle p.keptLeft p.keptRight) → ∀ l,
        Disjoint (Φ '' (right C H '' (ψ '' X))) (range (Φ ∘ betaFamily C H l)) :=
    fun hX h h' l => range_comp Φ (betaFamily C H l) ▸
      (disjoint_image_iff Φ.injective).2 (hp.disjoint_capped C hX h h' l)
  have hcl : ∀ l, range (betaFamily C H l) ⊆ closure (right C H '' (ψ '' openPants p)) →
      range (Φ ∘ betaFamily C H l) ⊆ closure (Φ '' (right C H '' (ψ '' openPants p))) :=
    fun l h => range_comp Φ (betaFamily C H l) ▸
      (image_mono h).trans (image_closure_subset_closure_image Φ.continuous)
  obtain ⟨φ, hφ, hR, hj, hfull', hcomp⟩ := hfull.exists_common_component
    (R := Φ '' (right C H '' (ψ '' roundCircle p.outLeft p.outRight)))
    (Q := Φ '' (right C H '' (ψ '' openPants p)))
    (Φ.toHomeomorph.isClosedMap _ (hp.isCompact_capped C
      (isClosed_eq (by unfold HS.roundForm; fun_prop) continuous_const) hout).isClosed)
    (hmiss hout
      (Set.disjoint_left.2 fun _ hz hz' => (mem_pants_of_mem_old hz').2.ne hz)
      (Set.disjoint_left.2 fun _ hz hz' => (mem_pants_of_mem_kept hz').2.ne hz))
    (Φ.toHomeomorph.isOpenMap _ (hp.isOpen_capped C))
    ((hp.isPreconnected_capped C).image _ Φ.continuous.continuousOn)
    (image_subset_iff.2 fun z hz => hφ₀.mapsTo (hp.capped_subset_outer C
      (image_mono (image_mono hin) hz)))
    ((disjoint_image_iff Φ.injective).2 (by
      rw [← image_comp, ← image_comp, Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
      exact hz.1.ne (hf.injOn (hpO' (hout hz')) (hpO' (hin hz)) e ▸ hz')))
    (hmiss hin (Set.disjoint_left.2 fun _ hz hz' => hz.2.1.ne' hz')
      (Set.disjoint_left.2 fun _ hz hz' => hz.2.2.ne' hz')) hp.ne
    (hcl i (subset_union_left.trans (hp.range_subset_closure C)))
    (hcl j (subset_union_right.trans (hp.range_subset_closure C)))
  refine ⟨γ, n, w, φ ∘ Φ, hφ.comp hφ₀, hfull', ?_, ?_⟩
  · rwa [show (φ ∘ Φ) ∘ betaFamily C H i = Φ ∘ betaFamily C H i from hj i hp.ne]
  · rw [image_comp φ, image_comp φ, (image_congr hR).trans (image_id _)]
    exact hcomp

end FurtherProofs.BorderedSlides

end
