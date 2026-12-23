/-
Layouts: the sides of the Seifert circles are arcs which meet only at their ends.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.LayoutMeet
import Canon.Lemmas.Knot.SeifertAlgorithm.LayoutComb

/-!
# Layouts: the sides of the Seifert circles

The sides of the outgoing darts of a layout (`Knot.SeifertAlgorithm.sideArc`) are injective arcs;
each of them ends where the next side begins, and two different sides have no other point in
common.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Knot.SeifertAlgorithm

open Diagram

variable {P : PD} {o : P.Orientation} {D : PlaneDiagram 1} {par step : P.Dart → ℝ} {l : ℝ}

/-- The parameter of the model arcs is an injective function of the arc parameter. -/
theorem yParam_injective : Function.Injective yParam := by
  intro s t hst
  unfold yParam at hst
  exact Subtype.ext (by linarith)

/-- The model arcs begin at `y = -3/4`. -/
theorem yParam_zero : yParam 0 = -(3 / 4) := by
  simp [yParam]

/-- The model arcs end at `y = 3/4`. -/
theorem yParam_one : yParam 1 = 3 / 4 := by
  simp only [yParam, Set.Icc.coe_one]
  norm_num

/-- At `y = ± 3/4` the arcs of the smoothing are at `|x| = 3/4`. -/
theorem BandModel.ρ_three_quarters (M : BandModel) :
    M.ρ (3 / 4) = 3 / 4 ∧ M.ρ (-(3 / 4)) = 3 / 4 := by
  constructor
  · rw [M.ρ_eq _ (by rw [abs_of_pos] <;> norm_num), abs_of_pos (by norm_num)]
  · rw [M.ρ_eq _ (by rw [abs_neg, abs_of_pos] <;> norm_num), abs_neg, abs_of_pos (by norm_num)]

namespace IsLayout

/-- The free arc of an outgoing dart is the part of the curve between the middle parts of two
windows. -/
theorem range_sideArc_false (h : IsLayout o D par step l) (M : BandModel) {d : P.Dart}
    (hd : o.out d = true) :
    range (sideArc o D par step l M (d, false)) =
      D 0 '' Icc (par d + 3 / 4 * l) (par d + step d - 3 / 4 * l) := by
  have hstep := h.two_mul_le_step d hd
  have hl := h.l_pos
  ext p
  constructor
  · rintro ⟨s, rfl⟩
    have h0 := s.2.1
    have h1 := s.2.2
    rw [sideArc_false_apply]
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · nlinarith
    · nlinarith
  · rintro ⟨t, ht, rfl⟩
    have hpos : 0 < step d - 3 / 2 * l := by linarith
    refine ⟨⟨(t - par d - 3 / 4 * l) / (step d - 3 / 2 * l),
      div_nonneg (by linarith [ht.1]) hpos.le, (div_le_one hpos).2 (by linarith [ht.2])⟩, ?_⟩
    rw [sideArc_false_apply]
    show D 0 (par d + (3 / 4 * l +
      (t - par d - 3 / 4 * l) / (step d - 3 / 2 * l) * (step d - 3 / 2 * l))) = D 0 t
    rw [div_mul_cancel₀ _ hpos.ne']
    congr 1
    ring

/-- The side after a free arc which ends on the over strand is the left arc of the smoothing. -/
theorem range_sideArc_true_of_isOver (_h : IsLayout o D par step l) (M : BandModel) {d : P.Dart}
    (hd : P.isOver (P.edge d) = true) :
    range (sideArc o D par step l M (d, true)) =
      (layoutWindows o D par l).win (P.edge d).1 '' {p | p 0 = -M.ρ (p 1) ∧ |p 1| ≤ 3 / 4} := by
  ext p
  constructor
  · rintro ⟨s, rfl⟩
    rw [sideArc_true_apply_of_isOver o D par step l M hd]
    exact ⟨_, ⟨by simp, by simpa using abs_yParam_le s⟩, rfl⟩
  · rintro ⟨q, ⟨hq0, hq1⟩, rfl⟩
    obtain ⟨s, hs⟩ := exists_yParam_eq hq1
    refine ⟨s, ?_⟩
    rw [sideArc_true_apply_of_isOver o D par step l M hd, hs, ← hq0]
    congr 1
    ext i
    fin_cases i <;> rfl

/-- The side after a free arc which ends on the under strand is the right arc of the
smoothing. -/
theorem range_sideArc_true_of_not_isOver (_h : IsLayout o D par step l) (M : BandModel)
    {d : P.Dart} (hd : P.isOver (P.edge d) = false) :
    range (sideArc o D par step l M (d, true)) =
      (layoutWindows o D par l).win (P.edge d).1 '' {p | p 0 = M.ρ (p 1) ∧ |p 1| ≤ 3 / 4} := by
  ext p
  constructor
  · rintro ⟨s, rfl⟩
    rw [sideArc_true_apply_of_not_isOver o D par step l M hd]
    exact ⟨_, ⟨by simp, by simpa using abs_yParam_le s⟩, rfl⟩
  · rintro ⟨q, ⟨hq0, hq1⟩, rfl⟩
    obtain ⟨s, hs⟩ := exists_yParam_eq hq1
    refine ⟨s, ?_⟩
    rw [sideArc_true_apply_of_not_isOver o D par step l M hd, hs, ← hq0]
    congr 1
    ext i
    fin_cases i <;> rfl

/-- The sides of the outgoing darts are injective arcs. -/
theorem sideArc_injective (h : IsLayout o D par step l) (M : BandModel) {x : P.Dart × Bool}
    (hx : o.out x.1 = true) : Function.Injective (sideArc o D par step l M x) := by
  obtain ⟨d, b⟩ := x
  have hd : o.out d = true := hx
  have hstep := h.two_mul_le_step d hd
  have hl := h.l_pos
  intro s t hst
  cases b
  · rw [sideArc_false_apply, sideArc_false_apply] at hst
    have hs0 := s.2.1
    have hs1 := s.2.2
    have ht0 := t.2.1
    have ht1 := t.2.2
    have hpos : 0 < step d - 3 / 2 * l := by linarith
    have hθs : 3 / 4 * l + (s : ℝ) * (step d - 3 / 2 * l) ∈ Ioo 0 (step d) :=
      ⟨by nlinarith, by nlinarith⟩
    have hθt : 3 / 4 * l + (t : ℝ) * (step d - 3 / 2 * l) ∈ Ioo 0 (step d) :=
      ⟨by nlinarith, by nlinarith⟩
    obtain ⟨k, hk⟩ := h.eq_add_of_apply_eq hd hθt hst
    have h3 := (h.eq_of_add_eq hd hd hθs hθt hk).2
    have h4 : ((s : ℝ) - t) * (step d - 3 / 2 * l) = 0 := by linarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact Subtype.ext (by linarith)
    · exact absurd h5 hpos.ne'
  · obtain ⟨σ, -, hσs⟩ := exists_sideArc_true_apply o D par step l M d s
    obtain ⟨σ', -, hσt⟩ := exists_sideArc_true_apply o D par step l M d t
    rw [hσs, hσt] at hst
    have h3 := (layoutWindows o D par l).win_injective _ hst
    have h4 := congrArg (fun v : E2 => v 1) h3
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h4
    exact yParam_injective h4

/-- A side of an outgoing dart ends where the next side begins. -/
theorem sideArc_one (h : IsLayout o D par step l) (M : BandModel) {x : P.Dart × Bool}
    (hx : o.out x.1 = true) :
    sideArc o D par step l M x 1 = sideArc o D par step l M (sidePerm o x) 0 := by
  obtain ⟨d, b⟩ := x
  have hd : o.out d = true := hx
  have hl := h.l_pos
  have hin : o.out (P.edge d) = false := out_edge_eq_false hd
  have habs : |-(3 / 4 * l)| ≤ l := by
    rw [abs_neg, abs_of_pos (by positivity)]
    linarith
  have habs' : |3 / 4 * l| ≤ l := by
    rw [abs_of_pos (by positivity)]
    linarith
  have hdiv : -(3 / 4 * l) / l = -(3 / 4) := by
    field_simp
  have hdiv' : 3 / 4 * l / l = 3 / 4 := by
    field_simp
  cases b
  · -- the free arc ends where the arc of the smoothing begins
    rw [sidePerm_apply_false, sideArc_false_apply]
    have e : par d + (3 / 4 * l + ((1 : unitInterval) : ℝ) * (step d - 3 / 2 * l)) =
        par d + (step d + -(3 / 4 * l)) := by
      simp only [Set.Icc.coe_one]
      ring
    rw [e, h.apply_add_step hd, add_sub_cancel_left]
    cases hov : P.isOver (P.edge d)
    · rw [h.apply_add_of_not_isOver hov habs,
        sideArc_true_apply_of_not_isOver o D par step l M hov, yParam_zero, hdiv,
        M.ρ_three_quarters.2, neg_neg]
    · rw [h.apply_add_of_isOver hov habs, sideArc_true_apply_of_isOver o D par step l M hov,
        yParam_zero, hdiv, M.ρ_three_quarters.2]
  · -- the arc of the smoothing ends where the next free arc begins
    rw [sidePerm_apply_true, sideArc_false_apply]
    have e : par (P.smooth (P.seifertResolution o) (P.edge d)) +
        (3 / 4 * l + ((0 : unitInterval) : ℝ) *
          (step (P.smooth (P.seifertResolution o) (P.edge d)) - 3 / 2 * l)) =
        par (P.smooth (P.seifertResolution o) (P.edge d)) + 3 / 4 * l := by
      simp only [Set.Icc.coe_zero]
      ring
    rw [e]
    cases hov : P.isOver (P.edge d)
    · rw [smooth_of_not_isOver hin hov,
        h.apply_add_of_isOver (isOver_overOut o _) habs', overOut_fst,
        sideArc_true_apply_of_not_isOver o D par step l M hov, yParam_one, hdiv',
        M.ρ_three_quarters.1]
    · rw [smooth_of_isOver hin hov,
        h.apply_add_of_not_isOver (isOver_underOut o _) habs', underOut_fst,
        sideArc_true_apply_of_isOver o D par step l M hov, yParam_one, hdiv',
        M.ρ_three_quarters.1]

end IsLayout

end Knot.SeifertAlgorithm
