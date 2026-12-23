/-
Sites of slides on stages.
-/
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Moves
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlidAlphaCurves
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.ThinSite

/-!
# Sites of slides on stages

A place for a slide inside the tip of a finger on the map of a stage has a site on the surface, with
its ends near the two circles and its bridge in the region between them.

## Main results

* `FurtherProofs.BorderedNice.IsBased.exists_tip_site`: slides of the free circles.
* `FurtherProofs.BorderedNice.IsBased.exists_dual_tip_site`: slides of the lower circles.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open FurtherProofs.BorderedSlides Sutured.Nice

noncomputable section

namespace FurtherProofs.BorderedNice

attribute [local implicit_reducible] cappedFrame CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H} {b₀ b : Fin H.genus → Circle → Capped C H} {ρ : ℝ}

/-- Another frame has the same curves. -/
theorem keepsCurves_changeIso
    (G G' : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation) :
    KeepsCurves (CurveFrame.changeIso G G') (stageCurves G) (stageCurves G') :=
  ⟨fun _ => rfl, fun _ => (stageCurves_alpha_eq_iff G').2 ((stageCurves_alpha_eq_iff G).1 rfl),
    fun _ => (stageCurves_beta_eq_iff G').2 ((stageCurves_beta_eq_iff G).1 rfl), fun _ => Iff.rfl,
    rfl, rfl⟩

/-- Another frame has the same curves in the exchanged system. -/
theorem keepsCurves_changeIso_dual
    (G G' : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation) :
    KeepsCurves (CurveFrame.changeIso (dualFrame G) (dualFrame G')) (dualCurves G)
      (dualCurves G') :=
  ⟨fun _ => rfl, fun _ => (dualCurves_alpha_eq_iff G').2 ((dualCurves_alpha_eq_iff G).1 rfl),
    fun _ => (dualCurves_beta_eq_iff G').2 ((dualCurves_beta_eq_iff G).1 rfl),
    fun d => (mem_free_dualCurves G' d).trans (mem_free_dualCurves G d).symm, rfl, rfl⟩

/-- The regions of a polygonal stage that miss the base points are discs. -/
theorem IsPolygonal.nonempty_homeomorph (hp : IsPolygonal γ w b ρ)
    (R : (stageSystem γ b (stageBase C H ρ w)).Region)
    (hR : Disjoint ((stageSystem γ b (stageBase C H ρ w)).regionSet R)
      (range (stageBase C H ρ w))) :
    Nonempty ((stageSystem γ b (stageBase C H ρ w)).regionSet R ≃ₜ Metric.ball (0 : ℂ) 1) :=
  (hp R fun l hl => Set.disjoint_left.1 hR hl (mem_range_self l)).map fun f =>
    f.trans nonempty_ball_homeomorph_ball.some.symm

/-- The regions of the exchanged system that miss the base points are discs. -/
theorem IsPolygonal.nonempty_homeomorph_swap (hp : IsPolygonal γ w b ρ)
    (R : (stageSystem γ b (stageBase C H ρ w)).swap.Region)
    (hR : Disjoint ((stageSystem γ b (stageBase C H ρ w)).swap.regionSet R)
      (range (stageBase C H ρ w))) :
    Nonempty ((stageSystem γ b (stageBase C H ρ w)).swap.regionSet R ≃ₜ Metric.ball (0 : ℂ) 1) :=
  (nonempty_homeomorph_of_swap (Y := stageSystem γ b (stageBase C H ρ w)) rfl
    hp.nonempty_homeomorph R hR).map fun f => f.trans nonempty_ball_homeomorph_ball.some.symm

/-- **A site for a slide of a free circle** inside the tip of a finger. -/
theorem IsBased.exists_tip_site (h : IsBased γ w b₀ b ρ) (hp : IsPolygonal γ w b ρ)
    {G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation}
    {t e : (stageSystem γ b (stageBase C H ρ w)).Dart} (hs : IsTipSite (stageCurves G) t e)
    {i j : Fin H.genus} (ht : (stageCurves G).beta t = .inr i)
    (he : (stageCurves G).beta e = .inr j)
    {O : Set (Capped C H)} (hO : IsOpen O) (hOw : O ⊆ workSet C H ρ) (hi : range (b i) ⊆ O)
    (hj : range (b j) ⊆ O) :
    ∃ (site : (stageSystem γ b (stageBase C H ρ w)).SlideSite (cappedFrame C H).orientation)
      (G' : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation)
      (t' e' : (stageSystem γ b (stageBase C H ρ w)).Dart),
      IsBasedSlide site G' t' e' (range (stageBase C H ρ w)) ∧
        IsTipSite (stageCurves G') t' e' ∧ dartSign (M := G'.toSquareMap) e' = -1 ∧
        upperIndex C H site.src = .inr i ∧ upperIndex C H site.over = .inr j ∧
        site.map '' bridgeDomain site.width ⊆ workSet C H ρ ∧
        (∀ q ∈ bridgeDomain site.width, q.2 ≤ 1 ∨ 2 ≤ q.2 → site.map q ∈ O) ∧
        ∀ x y : ℝ, |x| < site.width → 0 < y → y < 3 → site.map (x, y) ∈
          (stageSystem γ b (stageBase C H ρ w)).regionSet (dartRegion G.isTransverse t) := by
  have hbeta : ∀ {d : (stageSystem γ b (stageBase C H ρ w)).Dart} {i},
      (stageCurves G).beta d = .inr i →
      (stageSystem γ b (stageBase C H ρ w)).beta (G.sideOf false d).1 = range (b i) := fun hd => by
    show range (upperFamily γ b _) = _
    rw [upperFamily, show upperIndex C H _ = _ from hd]
    rfl
  obtain ⟨site, G', t', e', hb, ht', hsign, hsrc, hover, hends, hcol⟩ := hs.exists_thin_site
    (range_subset_iff.2 h.stageBase_mem) hp.nonempty_homeomorph hO
    (Set.disjoint_left.2 fun z hz => h.workSet_subset (hOw hz)) (hbeta ht ▸ hi) (hbeta he ▸ hj)
  refine ⟨site, G', t', e', hb, ht' _ (keepsCurves_changeIso G G'), hsign, hsrc ▸ ht, hover ▸ he,
    ?_, hends, hcol⟩
  have hR := h.regionSet_subset_workSet fun l hl => hs.not_marked ⟨l, hl⟩
  rintro _ ⟨⟨x, y⟩, hq, rfl⟩
  by_cases h12 : y ≤ 1 ∨ 2 ≤ y
  · exact hOw (hends _ hq h12)
  · rw [not_or, not_le, not_le] at h12
    rcases hq with h | h | ⟨l, hl⟩
    · exact absurd h h12.1.not_gt
    · exact absurd h h12.2.not_gt
    · have := hcol (x - l) y hl (by linarith [h12.1]) (by linarith [h12.2])
      rw [← site.map_add_int _ _ l, sub_add_cancel] at this
      exact hR this

/-- **A site for a slide of a lower circle** inside the tip of a finger. -/
theorem IsBased.exists_dual_tip_site (h : IsBased γ w b₀ b ρ) (hp : IsPolygonal γ w b ρ)
    {G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation}
    {t e : (stageSystem γ b (stageBase C H ρ w)).swap.Dart} (hs : IsTipSite (dualCurves G) t e)
    {O : Set (Capped C H)} (hO : IsOpen O) (hb : Disjoint O (range (stageBase C H ρ w)))
    (ht : range (lowerCircle C H ((dualCurves G).beta t)) ⊆ O)
    (he : range (lowerCircle C H ((dualCurves G).beta e)) ⊆ O) :
    ∃ (site : (stageSystem γ b (stageBase C H ρ w)).swap.SlideSite (-(cappedFrame C H).orientation))
      (G' : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation)
      (t' e' : (stageSystem γ b (stageBase C H ρ w)).swap.Dart),
      IsBasedSlide site (dualFrame G') t' e' (range (stageBase C H ρ w)) ∧
        IsTipSite (dualCurves G') t' e' ∧ dartSign (M := (dualFrame G').toSquareMap) e' = -1 ∧
        lowerIndex C H site.src = (dualCurves G).beta t ∧
        lowerIndex C H site.over = (dualCurves G).beta e ∧
        (∀ q ∈ bridgeDomain site.width, q.2 ≤ 1 ∨ 2 ≤ q.2 → site.map q ∈ O) ∧
        ∀ x y : ℝ, |x| < site.width → 0 < y → y < 3 → site.map (x, y) ∈
          (stageSystem γ b (stageBase C H ρ w)).swap.regionSet
            (dartRegion (dualFrame G).isTransverse t) := by
  have hbeta : ∀ d : (stageSystem γ b (stageBase C H ρ w)).swap.Dart,
      (stageSystem γ b (stageBase C H ρ w)).swap.beta ((dualFrame G).sideOf false d).1 =
        range (lowerCircle C H ((dualCurves G).beta d)) := fun d => by
    rw [dualCurves_beta]
    rfl
  obtain ⟨site, F, t', e', hb, ht', hsign, hsrc, hover, hends, hcol⟩ := hs.exists_thin_site
    (range_subset_iff.2 fun l => (complement_swap _).symm.subset (h.stageBase_mem l))
    hp.nonempty_homeomorph_swap hO hb (hbeta t ▸ ht) (hbeta e ▸ he)
  obtain ⟨G', rfl⟩ := exists_dualFrame_eq F
  exact ⟨site, G', t', e', hb, ht' _ (keepsCurves_changeIso_dual G G'), hsign,
    hsrc ▸ (dualCurves_beta G t).symm, hover ▸ (dualCurves_beta G e).symm, hends, hcol⟩

end FurtherProofs.BorderedNice
