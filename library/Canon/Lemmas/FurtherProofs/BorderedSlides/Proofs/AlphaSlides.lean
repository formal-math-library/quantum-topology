/-
The type A module along slides of the α-curves.
-/
import Canon.Lemmas.FloerAnalysis.HS.PantsDisc
import Canon.Lemmas.FurtherProofs.BorderedGlue.Exit
import Canon.Lemmas.FurtherProofs.BorderedInvariance.PieceAdmissible
import Canon.Lemmas.FurtherProofs.BorderedInvariance.Proofs.FingerInvariance
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.ArcSiteModules

/-!
# Slides of the α-curves keep the type A module

An α-circle slides over another one along a pair of pants.  Some stage has a place for the slide in
the pants, so one module serves the diagrams before and after it.  The same holds for an arc.  So
the module of a diagram does not see the slides of the α-curves, nor the moves of the glued diagrams
that undo them, and slides keep the module near the puncture.

## Main results

* `FurtherProofs.BorderedInvariance.HaveNearModule.of_circleSlide`: slides of an α-circle.
* `FurtherProofs.BorderedInvariance.isLowerSlideInvariant`: slides off the chart.
* `FurtherProofs.BorderedInvariance.HaveNearModule.of_alphaSlide`: slides of the α-curves.
-/

open Set FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.HS (roundCircle)
open Manifold3 (circleSet)
open FloerTheory.BorderedMoves FloerTheory.BorderedUniqueness.Glue
open FurtherProofs.BorderedGlue FurtherProofs.BorderedNice FurtherProofs.BorderedSlides

noncomputable section

namespace FurtherProofs.BorderedInvariance

variable {k : ℕ} {Z : PointedMatchedCircle k} {L : AnalyticBorderedDiagram Z.reverse}
  [NeZero L.genus] (hk : 0 < k)
  (hself : ∀ S : AnalyticBorderedDiagram Z, S.IsProvinciallyAdmissible → HaveNearModule S S)
  (hL : L.IsAdmissible)
include hk hself hL

/-- **A slide of an α-circle** over another one keeps the module near the puncture. -/
theorem HaveNearModule.of_circleSlide {H : AnalyticBorderedDiagram Z} {A : AlphaCurves H 1}
    (hx : A.Crosses (BetaCurves.self H)) (hH : H.IsProvinciallyAdmissible)
    (hA : (alphaDiagram A hx).IsProvinciallyAdmissible)
    (hβ : ∀ j, Disjoint (range (H.beta j)) (closure H.endChart.source))
    (ha : ∀ l, range (A.arc l) = range (H.arc l))
    (hs : IsSmoothHandleslide (closure H.endChart.source ∪ ⋃ l, range (H.arc l)) H.alpha A.alpha) :
    HaveNearModule (alphaDiagram A hx) H := by
  obtain ⟨σ, j, i, hij, hα, U, P, hU, hsub, hinj, hP, hd, hav, hdis, hbd⟩ := hs
  obtain ⟨p, ψ, O, hψ, hpO, hpants, hrim, hold, hkept⟩ :=
    HS.exists_pantsDisc hU hsub hinj hP hd hbd
  rw [← hpants] at hav
  have hdis' : ∀ l, l ≠ i → l ≠ j → Disjoint (ψ '' p.pants) (range (H.alpha l)) :=
    fun l hi hj => hpants ▸ hdis l hj hi
  obtain ⟨O', hf, hpO', -⟩ := exists_isDisc_right L hψ hpO (hav.mono_right subset_union_left)
  have hcl : ∀ z ∈ p.pants, ψ z ∉ closure H.endChart.source := fun z hz h =>
    Set.disjoint_left.1 hav (mem_image_of_mem ψ hz) (.inl h)
  have hopen := openPants_subset p
  -- the inside of the pants ends at both circles
  have hborder : ∀ {a : Fin H.alphaCount} {s : Set ℂ}, ψ '' s = range (H.alpha a) →
      s ⊆ roundCircle p.oldLeft p.oldRight ∪ roundCircle p.keptLeft p.keptRight →
      Borders ((right L H ∘ ψ) '' openPants p) (.inl (.inr a)) := fun {a s} has hs => by
    obtain ⟨z, hz, e⟩ := has.symm.subset (mem_range_self 1)
    exact ⟨_, ⟨1, congrArg (right L H) e.symm⟩, right_mem_outer L (hcl z ((hs hz).elim
      (fun h => (mem_pants_of_mem_old h).1) fun h => (mem_pants_of_mem_kept h).1)),
      eventually_frontier_cappedPants L hψ hpO hold hkept hav (hs hz)⟩
  obtain ⟨_, _, _, _, _, h, hp, _, hhalf, _, _, hts, -, ht, he, hR⟩ := exists_isTipSite hk
    (hf.isOpen_image (isOpen_openPants p) (hopen.trans hpO'))
    ((isPreconnected_openPants p).image _ (hf.contMDiffOn.continuousOn.mono (hopen.trans hpO')))
    (by rintro _ ⟨z, hz, rfl⟩; exact right_mem_outer L (hcl z (hopen hz)))
    (disjoint_cappedPants L hψ hpO hold hkept hav hdis')
    (by rintro ρ hρ ⟨z, hz, e⟩; exact right_ne_segPoint L (hcl z (hopen hz)) hρ e)
    (fun e => hij (Sum.inr_injective (Sum.inl_injective e)).symm)
    (hborder hold subset_union_left) (hborder hkept subset_union_right)
  exact .of_circleSite hself hL hx hH hA hβ h hp hhalf hψ hpO hold hkept hdis' hav ha hα hrim hts
    ht he (hR.trans (by rw [← image_comp]; exact image_mono hopen))

/-- **A module does not see the slides of the α-curves** of the right piece. -/
theorem isLowerSlideInvariant (M : AInfinityModule (borderedDGA Z)) :
    IsLowerSlideInvariant L (HasGenericModule M) := by
  intro H Q A hx hQ hw hw' hβ harc hs
  have hH := isProvinciallyAdmissible_of_gluedBased hw.isAdmissible
  have hA : (alphaDiagram A hx).IsProvinciallyAdmissible :=
    isProvinciallyAdmissible_of_gluedBased (L := L) (H := alphaDiagram A hx)
      (FarFloer.Based.isAdmissible_of_isCircleWitness (D := gluedBased L (alphaDiagram A hx)) hw')
  have hup : ∀ j s, right L H (H.beta j s) ∈ circleSet (gluedBased L H).upper := fun j s =>
    mem_iUnion.2 ⟨(upperIndex L H).symm (.inr j), s,
      congrFun (congrArg (upperCircle L H) ((upperIndex L H).apply_symm_apply _)) s⟩
  have hnear : HaveNearModule (alphaDiagram A hx) H := by
    rcases exists_isArcAnnulus (hs.mono subset_union_left) with
      ⟨ha, hs⟩ | ⟨_, hα, _, _, _, _, _, hg⟩
    exacts [.of_circleSlide hk hself hL hx hH hA hβ ha hs,
      .of_isArcAnnulus hself hL hx hH hA hβ hg hα hk]
  refine ⟨A, .self H, hx, .refl, fun i => image_id _, rfl, hβ,
    ⟨fun j p => right L H (H.beta j p.2), fun j => ?_, rfl, rfl, fun _ _ => ⟨fun j => ⟨?_, ?_⟩,
      fun j j' h => (upperCircle_spec L H).2 (Sum.inr_injective.ne h)⟩⟩, fun hP => ?_⟩
  · exact ((upperCircle_spec L H).1 (.inr j)).contMDiff.comp contMDiff_snd
  · exact (upperCircle_spec L H).1 (.inr j)
  · refine disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ (h | h)
    · exact h ⟨_, disjoint_left.1 (hβ j) (mem_range_self s), rfl⟩
    · exact disjoint_left.1 hw.1 (.inr h) (.inr (hup j s))
  · obtain ⟨M', hM, hM'⟩ := hnear
    exact hM'.hasGenericModule.congr (hM.hasGenericModule.isHomotopyEquivalent hA hP)

/-- **Slides of the α-curves** keep the module near the puncture. -/
theorem HaveNearModule.of_alphaSlide {S T : AnalyticBorderedDiagram Z}
    (hS : S.IsProvinciallyAdmissible) (hT : T.IsProvinciallyAdmissible)
    (hst : IsAlphaSlide S T ∨ IsArcSlide S T) : HaveNearModule S T := by
  obtain ⟨M, hM, -⟩ := hself S hS
  obtain ⟨e, hb, K, hK, hp, hs⟩ := exists_isSlideOff hst
  exact ⟨M, hM, hM.of_slide hL isRangeInvariant_hasGenericModule
    isTranslateInvariant_hasGenericModule (isFingerInvariant L)
    (isLowerSlideInvariant hk hself hL M) hS hT e hb hK hp hs⟩

end FurtherProofs.BorderedInvariance

end
