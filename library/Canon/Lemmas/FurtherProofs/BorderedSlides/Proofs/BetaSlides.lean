/-
Slides of β-circles keep the type A module.
-/
import Canon.Lemmas.FurtherProofs.BorderedInvariance.Proofs.TypeAInvariance
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlidStageIsotopy
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlidStageModule
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.TipSites

/-!
# Slides of β-circles

Let an isotopy lead from the β-circles of a diagram to a stage of bigons and squares with a site for
a slide in the moved pants of a slide of a β-circle.  Then the diagrams before and after this slide
have one module near the puncture: the isotopies and the slide of the stage keep it.

## Main results

* `FurtherProofs.BorderedSlides.IsSlidePants.haveNearModule`: one module for both diagrams.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric BorderedFloer BorderedFloer.Gluing FloerAnalysis FloerTheory.BorderedMoves
open FloerAnalysis.HS (PantsShape roundCircle roundForm)
open FloerAnalysis.Isotopy (AmbientIsotopy)
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open FurtherProofs.BorderedNice FurtherProofs.BorderedInvariance

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] cappedFrame CurveFrame.toSquareMap

variable {k : ℕ} [NeZero k] {Z : PointedMatchedCircle k} {T : AnalyticBorderedDiagram Z}
  {C : AnalyticBorderedDiagram Z.reverse} [NeZero C.genus] {H : AnalyticBorderedDiagram Z}
  {i j : Fin H.genus} {p : PantsShape} {ψ : ℂ → H.Surface} {O : Set ℂ}
  {γ : Fin C.genus → Circle → Capped C H} {n : ℕ} {w : Fin n → Capped C H} {ρ : ℝ}
  {b₀ : Fin H.genus → Circle → Capped C H} {φ : Capped C H → Capped C H}

/-- **A slide of a β-circle** keeps the module near the puncture, if an isotopy leads from the
β-circles to a stage of bigons and squares with a site in the moved pants. -/
theorem IsSlidePants.haveNearModule (hp : IsSlidePants H i j p ψ O) (hC : C.IsAdmissible)
    (hφ : Canon.IsIsotopicToIdIn (𝓡 2) (outer C H) φ)
    (h : IsBased γ w b₀ (fun l => φ ∘ betaFamily C H l) ρ)
    (hpoly : IsPolygonal γ w (fun l => φ ∘ betaFamily C H l) ρ)
    {G : (stageSystem γ (fun l => φ ∘ betaFamily C H l) (stageBase C H ρ w)).CurveFrame
      (cappedFrame C H).orientation}
    (hhalf : ∀ x, ¬ G.toSquareMap.marked x → G.toSquareMap.half x ≤ 2)
    {t e : (stageSystem γ (fun l => φ ∘ betaFamily C H l) (stageBase C H ρ w)).Dart}
    (hs : IsTipSite (stageCurves G) t e) (ht : (stageCurves G).beta t = .inr i)
    (he : (stageCurves G).beta e = .inr j)
    (hreg : (stageSystem γ (fun l => φ ∘ betaFamily C H l) (stageBase C H ρ w)).regionSet
      (dartRegion G.isTransverse t) ⊆ φ '' (right C H '' (ψ '' p.pants)))
    (hH : H.IsProvinciallyAdmissible) (hT : T.IsProvinciallyAdmissible)
    {m : SurfaceMatch H T} (ha : m.MatchesAlpha) (hc : m.MatchesArcs) {W : Set T.Surface}
    (hW : W ∈ 𝓝 T.puncture) {D : AmbientIsotopy 𝓘(ℝ, ℂ) W} {σ : Fin H.genus ≃ Fin T.genus}
    (hD : ∀ l, D.map 1 '' (m.map '' pantsBeta H i p ψ l) = range (T.beta (σ l))) :
    HaveNearModule H T := by
  obtain ⟨A, hA⟩ := exists_ambientIsotopy_of_isIsotopicToIdIn hφ
  have hf := hp.isDisc_comp A
  have hdisc := hp.disjoint_halfDisc A
  have hbeta : ∀ l t, A.map 1 (H.beta l t) = pulled (fun l => φ ∘ betaFamily C H l) l t :=
    fun l t => (congrArg (A.map 1) ((right C H).left_inv
      (outside_subset_source C H (beta_mem_compl l t))).symm).trans
        (hA _ (mem_image_of_mem _ (beta_mem_compl l t))).2
  have hout : ∀ {z}, z ∈ p.pants → (A.map 1 ∘ ψ) z ∈ (right C H).source := fun hz =>
    outside_subset_source C H (disjoint_left.1 hdisc (mem_image_of_mem _ hz))
  -- the site avoids the carried outer circle
  set J := (A.map 1 ∘ ψ) '' roundCircle p.outLeft p.outRight with hJ
  have hJo : IsClosed (right C H '' J) := by
    refine (((p.isCompact_pants.of_isClosed_subset ?_ fun z hz =>
      (mem_pants_of_mem_outer hz).1).image_of_continuousOn (hf.contMDiffOn.continuousOn.mono
        fun z hz => hp.subset (mem_pants_of_mem_outer hz).1)).image_of_continuousOn
          ((right C H).continuousOn.mono ?_)).isClosed
    · exact isClosed_eq (by unfold HS.roundForm; fun_prop) continuous_const
    · rintro _ ⟨z, hz, rfl⟩
      exact hout (mem_pants_of_mem_outer hz).1
  have hJb : ∀ {l a c}, ψ '' roundCircle a c = range (H.beta l) →
      (∀ z ∈ roundCircle a c, z ∈ p.pants ∧ roundForm p.outLeft p.outRight z < 0) →
        range (φ ∘ betaFamily C H l) ⊆ workSet C H ρ \ right C H '' J := by
    rintro l a c hl hac _ ⟨t, rfl⟩
    refine ⟨⟨h.isFreeSystem.mem_outer l t,
      disjoint_right.1 (h.disjoint_segment l) (mem_range_self t)⟩, ?_⟩
    rintro ⟨_, ⟨z, hz, rfl⟩, he⟩
    have hz' := (mem_pants_of_mem_outer hz).1
    have : A.map 1 (ψ z) = A.map 1 (H.beta l t) := ((right C H).left_inv (hout hz')).symm.trans
      ((congrArg (right C H).symm he).trans (hbeta l t).symm)
    obtain ⟨z', hz₁, hz₂⟩ := hl.symm.subset (mem_range_self t)
    obtain rfl := hp.isDisc.injOn (hp.subset hz') (hp.subset (hac z' hz₁).1)
      (((A.map 1).injective this).trans hz₂.symm)
    exact (hac z hz₁).2.ne hz
  obtain ⟨site, G', t', e', hb, ht', hsign, hsrc, hover, hsub, hends, hcol⟩ :=
    h.exists_tip_site hpoly hs ht he ((isOpen_workSet C H h.radius_mem.2).sdiff hJo) sdiff_subset
      (hJb hp.old fun _ => mem_pants_of_mem_old) (hJb hp.kept fun _ => mem_pants_of_mem_kept)
  have hhalf' : ∀ x, ¬ G'.toSquareMap.marked x → G'.toSquareMap.half x ≤ 2 := fun x hx => by
    obtain ⟨x, rfl⟩ := (CurveFrame.changeIso G G').toEquiv.surjective x
    rw [(CurveFrame.changeIso G G').half_eq]
    exact hhalf x fun hm => hx (((CurveFrame.changeIso G G').map_marked x).2 hm)
  obtain ⟨b', h', hr, hne, hadm, hnear⟩ :=
    h.exists_haveNearModule hpoly hhalf' hsub hsrc hb ht' hsign
  have hiso : IsBetaIsotopy h'.isFreeSystem.bordered T :=
    hp.isBetaIsotopy_slid A hbeta h.isFreeSystem h'.isFreeSystem hsub hsrc hover
      (fun x y hx h0 h3 => by
        obtain ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, he⟩ := hreg (hcol x y hx h0 h3)
        have hz' : ψ z ∈ (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ := fun hx =>
          disjoint_left.1 hdisc (mem_image_of_mem _ hz)
            (show A.map 1 (ψ z) ∈ _ from (A.map_eq_self 1 _ hx).symm ▸ hx)
        obtain ⟨⟨v, hv, hve⟩, hAz⟩ := hA _ (mem_image_of_mem (right C H) hz')
        have hvs := outside_subset_source C H hv
        rw [(right C H).left_inv (outside_subset_source C H hz'), ← hve,
          (right C H).left_inv hvs] at hAz
        exact ⟨_, mem_image_of_mem _ hz, (congrArg (right C H) hAz).trans (hve.trans he)⟩)
      (fun q hq h2 => (hends q hq (.inr h2)).2) hr hne ha hc hW hD
  have hadm₀ : h.isFreeSystem.bordered.IsProvinciallyAdmissible :=
    fun n hn _ => h.isAdmissible_bordered G hpoly hhalf n hn
  exact ((haveNearModule_self hC hH).of_isBetaIsotopy hC hH hadm₀
    (isBetaIsotopy_bordered_of h.isFreeSystem A fun l => (range_comp _ _).symm.trans
      (congrArg range (funext fun t => hbeta l t)))).trans hadm₀ (hnear.trans hadm
        ((haveNearModule_self hC hadm).of_isBetaIsotopy hC hadm hT hiso))

end FurtherProofs.BorderedSlides

end
