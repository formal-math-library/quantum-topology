/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.Proofs.Rest
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.RoundCircle

/-!
# Matchings made by births and deaths

If the marks of two frames off the disc of a birth or a death are matched, and there is one mark on
the circle in the disc, the matching of the marked diagrams is made by the step.

## Main results

* `FurtherTheorems.TangleCobordism.IsBirthStepIn.isMadeBy`
* `FurtherTheorems.TangleCobordism.IsDeathStepIn.isMadeBy`
-/

open Set Diagram KhovanovRozansky

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y}
  {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep X Y} {ι ι' : Type*} [Finite ι]
  [Finite ι'] {M : PlacedMarks (framePlacement F) ι} {M' : PlacedMarks (framePlacement G) ι'}
  {τ : M.linkMarking.MarkVar ≃. M'.linkMarking.MarkVar} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- If a cobordism rests off a disc and is a family of round circles over it, the marked end links
agree off the disc, and they are the first and the last circle over it. -/
theorem MarksMatchedOff.markedLinksAgreeOff {a : ℝ} {ρ : ℝ → ℝ}
    (h : MarksMatchedOff M M' τ (Metric.ball c r))
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∉ Knot.vertCylinder (Metric.closedBall c r) →
      ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier))
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∈ Knot.vertCylinder (Metric.closedBall c r) →
      ((x, t) ∈ E.carrier ↔ x 2 = a ∧ ‖vertProj x - c‖ ^ 2 = ρ t))
    (hr : 0 < r) (h0 : ρ 0 < r ^ 2) (h1 : ρ 1 < r ^ 2) :
    MarkedLinksAgreeOff M M' τ (Metric.closedBall c r) (Metric.ball c r) ∧
      IsCircleOver F c r a (ρ 0) ∧ IsCircleOver G c r a (ρ 1) := by
  have hF : IsCircleOver F c r a (ρ 0) := fun x hx => by
    rw [← F.link.image_toPeriodOne, Knot.mem_image_zero_iff E]
    exact hin 0 (left_mem_Icc.2 zero_le_one) x hx
  have hG : IsCircleOver G c r a (ρ 1) := fun x hx => by
    rw [← G.link.image_toPeriodOne, Knot.mem_image_one_iff E]
    exact hin 1 (right_mem_Icc.2 zero_le_one) x hx
  have key : ∀ {Z : Σ P : PD, P.Orientation} {H : Knot.Frame Z} {ρ : ℝ}, ρ < r ^ 2 →
      IsCircleOver H c r a ρ → ∀ x, planePoint H x ∉ Metric.closedBall c r \ Metric.ball c r :=
    fun hρ hH x hx => hx.2 (by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_pow_lt_pow_left₀ 2 hr.le ((hH.linkPoint hx.1).2.trans_lt hρ))
  exact ⟨⟨h, linksAgreeOff_of_rest Metric.isClosed_closedBall hout, Metric.isClosed_closedBall,
    Metric.isOpen_ball, Metric.ball_subset_closedBall, fun x hx => absurd hx (key h0 hF x),
    fun x hx => absurd hx (key h1 hG x)⟩, hF, hG⟩

/-- A matching of marked frames by the marks off the disc of a birth is made by the birth. -/
theorem IsBirthStepIn.isMadeBy (hE : IsBirthStepIn F G E s c r) (hs : s.kind = .birth)
    (hl : ∀ l, 0 < M.linkMarking.loopMarks l) (hl' : ∀ l, 0 < M'.linkMarking.loopMarks l)
    (h : MarksMatchedOff M M' τ (Metric.ball c r))
    (h1 : ∃! x, planePoint G (M'.mark (M'.linkIndex x)) ∈ Metric.ball c r) :
    (ofMarks τ).IsMadeBy s := by
  obtain ⟨a, t₀, ρ, hr, ht, ht', hout, hin, hρ, hT⟩ := hE
  have hρ0 := (hρ 0 (left_mem_Icc.2 zero_le_one)).1 ht
  obtain ⟨hρ1, hρr⟩ := (hρ 1 (right_mem_Icc.2 zero_le_one)).2 ht'
  obtain ⟨hm, hF, hG⟩ := h.markedLinksAgreeOff hout hin hr (hρ0.trans (pow_pos hr 2)) hρr
  have hF' : ∀ x, planePoint F x ∉ Metric.closedBall c r := fun x hx =>
    (sq_nonneg _).not_gt ((hF.linkPoint hx).2.trans_lt hρ0)
  obtain ⟨i, hi, hV⟩ := hG.exists_component hρ1 hr hρr
  have h2 := hm.hasInside_zero fun x hx => hF' x (Metric.ball_subset_closedBall hx)
  have h3 := hm.symm.hasInside_circle hi hV
    (fun d hd => hG.dartPoint_notMem d (Metric.ball_subset_closedBall hd)) h1
  rw [← symm_ofMarks] at h3
  refine hm.isMadeBy_of_tracksStatic hT hl hl'
    (fun d hd => hF.dartPoint_notMem d (Metric.ball_subset_closedBall hd))
    (fun x x' _ => Or.inr ?_) h2.2 h3.2 ?_
  · obtain ⟨k, hk⟩ := hm.links.exists_range_eq (i := (M.mark (M.linkIndex x)).1) fun t => by
      rw [← planePoint_circlePoint]
      exact hF' _
    exact ⟨_, k, hk, planePoint_mem_range F _⟩
  · rw [hs]
    exact ⟨h2.1, h3.1⟩

/-- A matching of marked frames by the marks off the disc of a death is made by the death. -/
theorem IsDeathStepIn.isMadeBy (hE : IsDeathStepIn F G E s c r) (hs : s.kind = .death)
    (hl : ∀ l, 0 < M.linkMarking.loopMarks l) (hl' : ∀ l, 0 < M'.linkMarking.loopMarks l)
    (h : MarksMatchedOff M M' τ (Metric.ball c r))
    (h1 : ∃! x, planePoint F (M.mark (M.linkIndex x)) ∈ Metric.ball c r) :
    (ofMarks τ).IsMadeBy s := by
  obtain ⟨a, t₀, ρ, hr, ht, ht', hout, hin, hρ, hT⟩ := hE
  have hρ1 := (hρ 1 (right_mem_Icc.2 zero_le_one)).2 ht'
  obtain ⟨hρ0, hρr⟩ := (hρ 0 (left_mem_Icc.2 zero_le_one)).1 ht
  obtain ⟨hm, hF, hG⟩ := h.markedLinksAgreeOff hout hin hr hρr (hρ1.trans (pow_pos hr 2))
  have hG' : ∀ x, planePoint G x ∉ Metric.closedBall c r := fun x hx =>
    (sq_nonneg _).not_gt ((hG.linkPoint hx).2.trans_lt hρ1)
  obtain ⟨i, hi, hV⟩ := hF.exists_component hρ0 hr hρr
  have hc : ∀ d, F.dartPoint d ∉ Metric.ball c r := fun d hd =>
    hF.dartPoint_notMem d (Metric.ball_subset_closedBall hd)
  have h2 := hm.symm.hasInside_zero fun x hx => hG' x (Metric.ball_subset_closedBall hx)
  have h3 := hm.hasInside_circle hi hV hc h1
  rw [← symm_ofMarks] at h2
  refine hm.isMadeBy_of_tracksStatic hT hl hl' hc (fun x x' hx => Or.inr ?_) h3.2 h2.2 ?_
  · obtain ⟨k, hk⟩ := hm.links.symm.exists_range_eq (i := (M'.mark (M'.linkIndex x')).1)
      fun t => by
        rw [← planePoint_circlePoint]
        exact hG' _
    refine ⟨k, _, hk.symm, ?_⟩
    rw [((hm.mem_iff _ _).1 hx).1, ← hk]
    exact planePoint_mem_range G _
  · rw [hs]
    exact ⟨h3.1, h2.1⟩

end FurtherTheorems.TangleCobordism
