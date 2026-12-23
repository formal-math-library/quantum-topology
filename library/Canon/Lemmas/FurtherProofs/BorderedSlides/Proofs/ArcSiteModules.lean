/-
The type A module along slides of an arc.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSiteModules
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.CappedGate

/-!
# Slides of an arc keep the type A module

An arc of a diagram slides over an α-circle along an annulus, in either direction.  Some stage has a
place for the slide in the gate of the annulus.  So one module serves the diagrams before and after
the slide.

## Main results

* `FurtherProofs.BorderedInvariance.HaveNearModule.of_arcSite`: slides with a place in a stage.
* `FurtherProofs.BorderedInvariance.HaveNearModule.of_isArcAnnulus`: slides of an arc.
-/

open Set Function FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem Sutured.Nice
open FloerTheory.BorderedMoves FloerTheory.BorderedUniqueness.Glue
open FurtherProofs.BorderedGlue FurtherProofs.BorderedNice FurtherProofs.BorderedSlides

noncomputable section

namespace FurtherProofs.BorderedInvariance

attribute [local implicit_reducible] cappedFrame CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {L C : AnalyticBorderedDiagram Z.reverse}
  [NeZero L.genus] {H : AnalyticBorderedDiagram Z}
  (hself : ∀ S : AnalyticBorderedDiagram Z, S.IsProvinciallyAdmissible → HaveNearModule S S)
  (hL : L.IsAdmissible) {A : AlphaCurves H 1} (hx : A.Crosses (BetaCurves.self H))
  (hH : H.IsProvinciallyAdmissible) (hA : (alphaDiagram A hx).IsProvinciallyAdmissible)
  (hβ : ∀ j, Disjoint (range (H.beta j)) (closure H.endChart.source)) {d : Bool} {i : Fin (2 * k)}
  {j : Fin H.alphaCount} {U : Set ℂ} {g : ℂ → H.Surface} (hg : IsArcAnnulus A d i j U g)
  {σ : Equiv.Perm (Fin H.alphaCount)} (hα : ∀ l, range (A.alpha (σ l)) = range (H.alpha l))
include hself hL hH hA hβ hg hα

/-- **A slide of an arc** over an α-circle, with a place in the gate of the annulus. -/
theorem HaveNearModule.of_arcSite {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
    {w : Fin n → Capped C H} {b : Fin H.genus → Circle → Capped C H} {ρ : ℝ}
    (h : IsBased γ w (betaFamily C H) b ρ) (hp : IsPolygonal γ w b ρ)
    {G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation}
    (hhalf : ∀ x, ¬ G.toSquareMap.marked x → G.toSquareMap.half x ≤ 2)
    {t e : (stageSystem γ b (stageBase C H ρ w)).swap.Dart} (hs : IsTipSite (dualCurves G) t e)
    (ht : (dualCurves G).beta t = .inr i) (he : (dualCurves G).beta e = .inl (.inr j))
    (hR : (stageSystem γ b (stageBase C H ρ w)).swap.regionSet
      (dartRegion (dualFrame G).isTransverse t) ⊆ right C H '' (g '' slideGate)) :
    HaveNearModule (alphaDiagram A hx) H := by
  obtain ⟨O, hO, hiO, hjO, hslide⟩ := hg.exists_alphaCurves (C := C) hα
  have hbase : ∀ x, ∀ p ∈ range (lowerCircle C H x), p ∉ range (stageBase C H ρ w) := by
    rintro x _ hp' ⟨l, rfl⟩
    exact h.stageBase_mem l (.inl ((alphaUnion_stageSystem _).symm.subset (mem_iUnion.2 ⟨x, hp'⟩)))
  obtain ⟨site, G', t', e', hbs, hts, hsign, hsrc, hover, hends, hbridge⟩ :=
    h.exists_dual_tip_site hp hs (hO.sdiff (finite_range (stageBase C H ρ w)).isClosed)
      (Set.disjoint_left.2 fun z hz => hz.2)
      (ht ▸ fun p hp' => ⟨hiO hp', hbase _ p hp'⟩) (he ▸ fun p hp' => ⟨hjO hp', hbase _ p hp'⟩)
  obtain ⟨A', Φ, hA', hA'', hlow⟩ := hslide site (fun _ => rfl) (hsrc.trans ht) (hover.trans he)
    (fun q hq h₂ => (hends q hq (.inr h₂)).1) fun x y hx' h₀ h₃ => hR (hbridge x y hx' h₀ h₃)
  refine HaveNearModule.of_dualSite hself hL hx hH hA hβ h hp (fun x hx' => ?_) (hover.trans he)
    hbs hts hsign Φ (fun l => (range_comp _ _).symm.trans (congrArg range (hA'' l).symm)) ?_ hlow
  · obtain ⟨x, rfl⟩ := (CurveFrame.changeIso G G').toEquiv.surjective x
    rw [(CurveFrame.changeIso G G').half_eq]
    exact hhalf x fun hm => hx' (((CurveFrame.changeIso G G').map_marked x).2 hm)
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨l, rfl⟩
      exact ⟨σ.symm l, by simp [hA']⟩
    · rintro _ ⟨l, rfl⟩
      exact ⟨σ l, by simp [hA']⟩

/-- **A slide of an arc** over an α-circle keeps the module near the puncture. -/
theorem HaveNearModule.of_isArcAnnulus (hk : 0 < k) : HaveNearModule (alphaDiagram A hx) H := by
  obtain ⟨_, _, _, _, _, h, hp, _, hhalf, _, _, hs, -, ht, he, hR⟩ := hg.exists_isTipSite L hk
  exact .of_arcSite hself hL hx hH hA hβ hg hα h hp hhalf hs ht he hR

end FurtherProofs.BorderedInvariance

end
