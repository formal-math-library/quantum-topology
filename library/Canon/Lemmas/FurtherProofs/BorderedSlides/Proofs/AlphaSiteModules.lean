/-
The type A module along slides of the α-curves that have a place in a stage.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.CarriedStage
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.CircleSlides
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlidComplement
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlidStageModule
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.TipSites

/-!
# Slides of the α-curves with a place in a stage

A stage has a place for the slide of a lower circle over an α-circle.  When the circles after the
slide are those of the α-curves after a slide in the diagram, moved off the chart at the puncture,
one module serves the diagrams before and after the slide.

## Main results

* `FurtherProofs.BorderedInvariance.HaveNearModule.of_dualSite`: slides at a site of a stage.
* `FurtherProofs.BorderedInvariance.HaveNearModule.of_circleSite`: slides of α-circles.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.HS (PantsShape roundCircle)
open FloerAnalysis.Isotopy (AmbientIsotopy)
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem Sutured.Nice
open Manifold3 (circleSet)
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
  (hβ : ∀ j, Disjoint (range (H.beta j)) (closure H.endChart.source))
  {γ : Fin C.genus → Circle → Capped C H} {n : ℕ} {w : Fin n → Capped C H}
  {b : Fin H.genus → Circle → Capped C H} {ρ : ℝ} (h : IsBased γ w (betaFamily C H) b ρ)
  (hp : IsPolygonal γ w b ρ)
  {G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation}
  (hhalf : ∀ x, ¬ G.toSquareMap.marked x → G.toSquareMap.half x ≤ 2)
include hself hL hH hA hβ h hp hhalf

/-- **A slide at a site of a stage** whose lower circles are those of the slid α-curves. -/
theorem HaveNearModule.of_dualSite
    {site : (stageSystem γ b (stageBase C H ρ w)).swap.SlideSite (-(cappedFrame C H).orientation)}
    {j : Fin H.alphaCount} (hj : lowerIndex C H site.over = .inl (.inr j))
    {t e : (stageSystem γ b (stageBase C H ρ w)).swap.Dart}
    (hs : IsBasedSlide site (dualFrame G) t e (range (stageBase C H ρ w)))
    (ht : IsTipSite (dualCurves G) t e)
    (hsign : dartSign (M := (dualFrame G).toSquareMap) e = -1) {A' : AlphaCurves H 1}
    (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (closure H.endChart.source))
    (hΦc : ∀ i, Φ.map 1 '' range (A.arc i) = range (A'.arc i))
    (hΦα : range (range ∘ fun i => Φ.map 1 ∘ A.alpha i) = range (range ∘ A'.alpha))
    (hA' : ∀ (B : BetaCurves H 1) (hX : A'.Crosses B) l,
      range (lowerFamily C (curvesDiagram A' B hX) l) = site.slidSystem.beta l) :
    HaveNearModule (alphaDiagram A hx) H :=
  HaveNearModule.of_isFreeSystem hself hL hx hH hA hβ Φ hΦc hΦα h.isFreeSystem
    (fun n hn _ => h.isAdmissible_bordered G hp hhalf n hn) fun B hX => by
      obtain ⟨h', hadm, hm⟩ := h.exists_haveNearModule_alpha hX hp hhalf hj hs (hA' B hX) ht hsign
      exact ⟨h'.isFreeSystem, hadm, hm⟩

/-- **A slide of an α-circle** over another one, with a place in the pants. -/
theorem HaveNearModule.of_circleSite {ψ : ℂ → H.Surface} {O : Set ℂ} {p : PantsShape}
    (hψ : BP.IsDisc ψ O) (hpO : p.pants ⊆ O) {i j : Fin H.alphaCount}
    (hold : ψ '' roundCircle p.oldLeft p.oldRight = range (H.alpha i))
    (hkept : ψ '' roundCircle p.keptLeft p.keptRight = range (H.alpha j))
    (hdis : ∀ l, l ≠ i → l ≠ j → Disjoint (ψ '' p.pants) (range (H.alpha l)))
    (hav : Disjoint (ψ '' p.pants) (closure H.endChart.source ∪ ⋃ l, range (H.arc l)))
    (ha : ∀ l, range (A.arc l) = range (H.arc l)) {σ : Equiv.Perm (Fin H.alphaCount)}
    (hα : ∀ l, l ≠ i → range (A.alpha (σ l)) = range (H.alpha l))
    (hrim : ψ '' roundCircle p.outLeft p.outRight = range (A.alpha (σ i)))
    {t e : (stageSystem γ b (stageBase C H ρ w)).swap.Dart} (hs : IsTipSite (dualCurves G) t e)
    (ht : (dualCurves G).beta t = .inl (.inr i)) (he : (dualCurves G).beta e = .inl (.inr j))
    (hR : (stageSystem γ b (stageBase C H ρ w)).swap.regionSet
      (dartRegion (dualFrame G).isTransverse t) ⊆ right C H '' (ψ '' p.pants)) :
    HaveNearModule (alphaDiagram A hx) H := by
  have hcl : ∀ z ∈ p.pants, ψ z ∉ closure H.endChart.source := fun z hz h =>
    Set.disjoint_left.1 hav (mem_image_of_mem ψ hz) (.inl h)
  have hrimc : IsClosed (ψ '' roundCircle p.outLeft p.outRight) := by
    rw [hrim]
    exact (isCompact_range (A.circle_spec.1 (σ i)).1.contMDiff.continuous).isClosed
  set W : Set H.Surface := (closure H.endChart.source)ᶜ \ ψ '' roundCircle p.outLeft p.outRight
  have hWs : W ⊆ (right C H).source := fun y hy => mem_source_of_notMem_closure C H hy.1
  set O₁ : Set (Capped C H) := right C H '' W \ range (stageBase C H ρ w)
  have hO₁ : IsOpen O₁ := ((right C H).isOpen_image_of_subset_source
    (isClosed_closure.isOpen_compl.sdiff hrimc) hWs).sdiff (finite_range _).isClosed
  have hsub : ∀ {a} {s : Set ℂ}, ψ '' s = range (H.alpha a) →
      (∀ z ∈ s, z ∈ p.pants ∧ HS.roundForm p.outLeft p.outRight z < 0) →
      range (lowerCircle C H (.inl (.inr a))) ⊆ O₁ := by
    rintro a s has hs' _ ⟨u, rfl⟩
    obtain ⟨z, hz, e⟩ := has.symm.subset (mem_range_self u)
    refine ⟨⟨H.alpha a u, ⟨e ▸ hcl z (hs' z hz).1, ?_⟩, rfl⟩, ?_⟩
    · rintro ⟨z', hz', e'⟩
      obtain rfl := hψ.injOn (hpO (mem_pants_of_mem_outer hz').1) (hpO (hs' z hz).1)
        (e'.trans e.symm)
      exact (hs' _ hz).2.ne hz'
    · rintro ⟨l, hl⟩
      exact h.stageBase_mem l (.inl ((alphaUnion_stageSystem _).symm.subset
        (mem_iUnion.2 ⟨.inl (.inr a), u, hl.symm⟩)))
  obtain ⟨site, G', t', e', hbs, hts, hsign, hsrc, hover, hends, hbridge⟩ :=
    h.exists_dual_tip_site hp hs hO₁ (Set.disjoint_left.2 fun z hz => hz.2)
      (ht ▸ hsub hold fun z hz => mem_pants_of_mem_old hz)
      (he ▸ hsub hkept fun z hz => mem_pants_of_mem_kept hz)
  have hbase := site.base_notMem 0
  have hbase' : stageBase C H ρ w 0 ∉ circleSet (lowerCircle C H) := fun hl =>
    h.stageBase_mem 0 (.inl ((alphaUnion_stageSystem _).symm.subset hl))
  have hunion : (stageSystem γ b (stageBase C H ρ w)).swap.betaUnion =
      circleSet (lowerCircle C H) :=
    alphaUnion_stageSystem (γ := γ) (b := b) (stageBase C H ρ w)
  have hconn := isPreconnected_compl_slidSystem site (dualFrame G').isTransverse
    (fun l l' hl => (lowerCircle_spec C H).2 ((lowerIndex C H).injective.ne hl))
    (fun l => isCompact_range (lowerFamily_isSmoothEmbedding l).contMDiff.continuous)
    (hunion ▸ (isPreconnected_compl_lowerCircle C H).1) hbase (hunion ▸ hbase')
  have hout : ∀ q ∈ bridgeDomain site.width, 2 ≤ q.2 →
      site.map q ∉ right C H '' (ψ '' roundCircle p.outLeft p.outRight) := by
    rintro q hq h₂ ⟨y, ⟨z, hz, rfl⟩, e⟩
    obtain ⟨y, hy, e'⟩ := (hends q hq (.inr h₂)).1
    obtain rfl := (right C H).injOn (hWs hy) (mem_source_of_notMem_closure C H
      (hcl z (mem_pants_of_mem_outer hz).1)) (e'.trans e.symm)
    exact hy.2 ⟨z, hz, rfl⟩
  have hslid : stageBase C H ρ w 0 ∉ site.slidSystem.betaUnion := fun hl => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hl
    have hl' : stageBase C H ρ w 0 ∈ update (fun l => range (lowerFamily C H l)) site.src
      site.slidCircle l := hl
    by_cases hls : l = site.src
    · rw [hls, update_self] at hl'
      exact site.base_notMem_slidCircle 0 hl'
    · rw [update_of_ne hls] at hl'
      exact hbase' (mem_iUnion.2 ⟨lowerIndex C H l, hl'⟩)
  have hpants : stageBase C H ρ w 0 ∉ right C H '' (ψ '' p.pants) := by
    rintro ⟨_, ⟨z, hz, rfl⟩, e⟩
    exact right_ne_segPoint C (hcl z hz) h.radius_mem e
  obtain ⟨A', Φ, hA', hA'', hlow⟩ := exists_alphaCurves_of_circleSlide hψ hpO hold hkept hdis hav
    ha hα hrim site (fun _ => rfl) (hsrc.trans ht) (hover.trans he) hout
    (fun x y hx h₀ h₃ => hR (hbridge x y hx h₀ h₃)) hconn hslid hpants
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

end FurtherProofs.BorderedInvariance

end
