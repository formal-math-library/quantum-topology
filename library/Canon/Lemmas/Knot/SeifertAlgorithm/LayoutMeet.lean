/-
Layouts: two different sides of the Seifert circles meet only at a common end.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.LayoutBasic
import Canon.Lemmas.Knot.SeifertAlgorithm.LayoutComb
import Canon.Lemmas.Knot.SeifertAlgorithm.Window

/-!
# Layouts: the sides meet only at their ends

The sides of the Seifert circles of a layout are the free arcs of the outgoing darts and the arcs
of the smoothings in the windows.  Two different sides have a common point only where one of
them ends and the next one, in the order `Knot.SeifertAlgorithm.sidePerm`, begins.  This file
contains lemmas only.

## Main statements

* `Knot.SeifertAlgorithm.sideArc_false_apply`,
  `Knot.SeifertAlgorithm.sideArc_true_apply_of_isOver`,
  `Knot.SeifertAlgorithm.sideArc_true_apply_of_not_isOver`: the sides in coordinates.
* `Knot.SeifertAlgorithm.IsLayout.sideArc_false_eq_true_imp`: a free arc and an arc of a
  smoothing meet only at a common end.
* `Knot.SeifertAlgorithm.IsLayout.sideArc_eq_imp`: two different sides meet only at a common end.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Knot.SeifertAlgorithm

open Diagram

variable {P : PD} {o : P.Orientation} {D : PlaneDiagram 1} {par step : P.Dart → ℝ} {l : ℝ}

/-- The parameter of the model arcs is `3/4` only at the end of the arc. -/
theorem eq_one_of_yParam_eq {s : unitInterval} (h : yParam s = 3 / 4) : s = 1 := by
  apply Subtype.ext
  unfold yParam at h
  have : (s : ℝ) = 1 := by linarith
  simpa using this

/-- The parameter of the model arcs is `-3/4` only at the beginning of the arc. -/
theorem eq_zero_of_yParam_eq {s : unitInterval} (h : yParam s = -(3 / 4)) : s = 0 := by
  apply Subtype.ext
  unfold yParam at h
  have : (s : ℝ) = 0 := by linarith
  simpa using this

/-- The free arc of the dart `d`, as a parametrized piece of the curve. -/
theorem sideArc_false_apply (o : P.Orientation) (D : PlaneDiagram 1) (par step : P.Dart → ℝ)
    (l : ℝ) (M : BandModel) (d : P.Dart) (s : unitInterval) :
    sideArc o D par step l M (d, false) s =
      D 0 (par d + (3 / 4 * l + (s : ℝ) * (step d - 3 / 2 * l))) := by
  have h : sideArc o D par step l M (d, false) s =
      D 0 (par d + 3 / 4 * l + (s : ℝ) * (par d + step d - 3 / 4 * l - (par d + 3 / 4 * l))) :=
    rfl
  rw [h]
  congr 1
  ring

/-- The side after a free arc which ends on the over strand, in the coordinates of the window. -/
theorem sideArc_true_apply_of_isOver (o : P.Orientation) (D : PlaneDiagram 1)
    (par step : P.Dart → ℝ) (l : ℝ) (M : BandModel) {d : P.Dart}
    (hd : P.isOver (P.edge d) = true) (s : unitInterval) :
    sideArc o D par step l M (d, true) s =
      (layoutWindows o D par l).win (P.edge d).1 !₂[-M.ρ (yParam s), yParam s] := by
  unfold sideArc
  rw [if_neg (by simp), if_pos hd]
  rfl

/-- The side after a free arc which ends on the under strand, in the coordinates of the
window. -/
theorem sideArc_true_apply_of_not_isOver (o : P.Orientation) (D : PlaneDiagram 1)
    (par step : P.Dart → ℝ) (l : ℝ) (M : BandModel) {d : P.Dart}
    (hd : P.isOver (P.edge d) = false) (s : unitInterval) :
    sideArc o D par step l M (d, true) s =
      (layoutWindows o D par l).win (P.edge d).1 !₂[M.ρ (yParam s), yParam s] := by
  unfold sideArc
  rw [if_neg (by simp), if_neg (by simp [hd])]
  rfl

/-- The side after a free arc, in the coordinates of the window: the point `(σ ρ y, y)` with the
sign `σ = -1` if the free arc ends on the over strand and `σ = 1` otherwise. -/
theorem exists_sideArc_true_apply (o : P.Orientation) (D : PlaneDiagram 1)
    (par step : P.Dart → ℝ) (l : ℝ) (M : BandModel) (d : P.Dart) (s : unitInterval) :
    ∃ σ : ℝ, ((σ = -1 ∧ P.isOver (P.edge d) = true) ∨ (σ = 1 ∧ P.isOver (P.edge d) = false)) ∧
      sideArc o D par step l M (d, true) s =
        (layoutWindows o D par l).win (P.edge d).1 !₂[σ * M.ρ (yParam s), yParam s] := by
  cases hd : P.isOver (P.edge d)
  · exact ⟨1, Or.inr ⟨rfl, rfl⟩, by
      rw [sideArc_true_apply_of_not_isOver o D par step l M hd, one_mul]⟩
  · exact ⟨-1, Or.inl ⟨rfl, rfl⟩, by
      rw [sideArc_true_apply_of_isOver o D par step l M hd, neg_one_mul]⟩

/-- The points of the arcs of the smoothing with `|y| ≤ 3/4` lie in the square of the window. -/
theorem mem_square_of_abs_le (M : BandModel) {σ y : ℝ} (hσ : σ = -1 ∨ σ = 1)
    (hy : |y| ≤ 3 / 4) : (!₂[σ * M.ρ y, y] : E2) ∈ square := by
  have hρ := M.ρ_le y hy
  have hpos := M.ρ_pos y
  have h1 : |σ * M.ρ y| ≤ 1 := by
    rcases hσ with rfl | rfl
    · rw [neg_one_mul, abs_neg, abs_of_pos hpos]
      linarith
    · rw [one_mul, abs_of_pos hpos]
      linarith
  exact ⟨by simpa using h1, by simpa using hy.trans (by norm_num)⟩

namespace IsLayout

/-- An outgoing dart is the other end of an arc that arrives. -/
theorem out_edge_eq_false {d : P.Dart} (hd : o.out d = true) : o.out (P.edge d) = false := by
  rw [o.out_edge, hd]
  rfl

/-- Two arcs which arrive at one crossing on the same strand are equal. -/
theorem eq_of_edge_fst_eq {d d' : P.Dart} (hd : o.out d = true) (hd' : o.out d' = true)
    (hc : (P.edge d).1 = (P.edge d').1) (hov : P.isOver (P.edge d) = P.isOver (P.edge d')) :
    d = d' := by
  have he : P.edge d = P.edge d' := by
    cases h1 : P.isOver (P.edge d)
    · rw [eq_opp_underOut (out_edge_eq_false hd) h1,
        eq_opp_underOut (out_edge_eq_false hd') (hov ▸ h1), hc]
    · rw [eq_opp_overOut (out_edge_eq_false hd) h1,
        eq_opp_overOut (out_edge_eq_false hd') (hov ▸ h1), hc]
  have := congrArg P.edge he
  rwa [P.edge_edge, P.edge_edge] at this

/-- **A free arc and an arc of a smoothing meet only at a common end.** -/
theorem sideArc_false_eq_true_imp (h : IsLayout o D par step l) (M : BandModel)
    {d d' : P.Dart} (hd : o.out d = true) (hd' : o.out d' = true) {s t : unitInterval}
    (heq : sideArc o D par step l M (d, false) s = sideArc o D par step l M (d', true) t) :
    ((d', true) = sidePerm o (d, false) ∧ s = 1 ∧ t = 0) ∨
      ((d, false) = sidePerm o (d', true) ∧ s = 0 ∧ t = 1) := by
  have hl := h.l_pos
  have hstep := h.two_mul_le_step d hd
  have hs0 := s.2.1
  have hs1 := s.2.2
  set W := layoutWindows o D par l with hW
  set θ : ℝ := 3 / 4 * l + (s : ℝ) * (step d - 3 / 2 * l) with hθ
  have hθ_ge : 3 / 4 * l ≤ θ := by
    have : 0 ≤ (s : ℝ) * (step d - 3 / 2 * l) := mul_nonneg hs0 (by linarith)
    linarith
  have hθ_le : θ ≤ step d - 3 / 4 * l := by
    have : (s : ℝ) * (step d - 3 / 2 * l) ≤ 1 * (step d - 3 / 2 * l) :=
      mul_le_mul_of_nonneg_right hs1 (by linarith)
    linarith
  have hθmem : θ ∈ Ioo 0 (step d) := ⟨by linarith, by linarith⟩
  obtain ⟨σ, hσ, hval⟩ := exists_sideArc_true_apply o D par step l M d' t
  rw [sideArc_false_apply, hval] at heq
  set y : ℝ := yParam t with hy
  have hyabs : |y| ≤ 3 / 4 := abs_yParam_le t
  have hσ' : σ = -1 ∨ σ = 1 := hσ.imp And.left And.left
  have hρpos := M.ρ_pos y
  have hq : (!₂[σ * M.ρ y, y] : E2) ∈ square := mem_square_of_abs_le M hσ' hyabs
  have hout' : o.out (P.edge d') = false := out_edge_eq_false hd'
  -- the sign of the first coordinate tells the strand on which the free arc of `d'` ends
  have hsign_pos : 0 < σ * M.ρ y → P.isOver (P.edge d') = false := by
    intro hpos
    rcases hσ with ⟨rfl, -⟩ | ⟨-, h2⟩
    · linarith
    · exact h2
  have hsign_neg : σ * M.ρ y < 0 → P.isOver (P.edge d') = true := by
    intro hneg
    rcases hσ with ⟨-, h2⟩ | ⟨rfl, -⟩
    · exact h2
    · linarith
  have hdivl : ∀ a : ℝ, a / l = 3 / 4 → a = 3 / 4 * l := by
    intro a ha
    field_simp at ha
    linarith
  rcases h.mem_square_run hd hθmem ⟨_, hq, heq.symm⟩ with ⟨hc, hθl⟩ | ⟨hc, hθl⟩
  · -- the beginning of the free arc, in the window of `d`
    right
    have habs : |θ| ≤ l := by
      rw [abs_of_pos hθmem.1]
      exact hθl
    have h34 : 3 / 4 ≤ θ / l := by
      rw [le_div_iff₀ hl]
      exact hθ_ge
    have hfin : ∀ x0 : ℝ, (!₂[σ * M.ρ y, y] : E2) = !₂[x0, θ / l] →
        (σ * M.ρ y = x0) ∧ s = 0 ∧ t = 1 := by
      intro x0 hpt
      have e0 := congrArg (fun v : E2 => v 0) hpt
      have e1 := congrArg (fun v : E2 => v 1) hpt
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
      have hy34 : y = 3 / 4 := le_antisymm (le_of_abs_le hyabs) (by rw [e1]; exact h34)
      have hθeq : θ = 3 / 4 * l := hdivl θ (by rw [← e1, hy34])
      refine ⟨e0, ?_, eq_one_of_yParam_eq hy34⟩
      apply Subtype.ext
      have : (s : ℝ) * (step d - 3 / 2 * l) = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · simpa using h0
      · linarith
    cases hdo : P.isOver d
    · have hpt := h.apply_add_of_not_isOver hdo habs
      rw [hpt, hc] at heq
      obtain ⟨e0, hs, ht⟩ := hfin _ (W.win_injective _ heq).symm
      have hov := hsign_neg (by rw [e0]; linarith)
      refine ⟨?_, hs, ht⟩
      rw [sidePerm_apply_true, smooth_of_isOver hout' hov, ← hc,
        ← eq_underOut hd hdo]
    · have hpt := h.apply_add_of_isOver hdo habs
      rw [hpt, hc] at heq
      obtain ⟨e0, hs, ht⟩ := hfin _ (W.win_injective _ heq).symm
      have hov := hsign_pos (by rw [e0]; linarith)
      refine ⟨?_, hs, ht⟩
      rw [sidePerm_apply_true, smooth_of_not_isOver hout' hov, ← hc,
        ← eq_overOut hd hdo]
  · -- the end of the free arc, in the window of the other end of the arc of `d`
    left
    have hout : o.out (P.edge d) = false := out_edge_eq_false hd
    have hstepeq := h.apply_add_step hd θ
    rw [hstepeq] at heq
    have habs : |θ - step d| ≤ l := by
      rw [abs_le]
      constructor <;> linarith
    have h34 : (θ - step d) / l ≤ -(3 / 4) := by
      rw [div_le_iff₀ hl]
      linarith
    have hfin : ∀ x0 : ℝ, (!₂[σ * M.ρ y, y] : E2) = !₂[x0, (θ - step d) / l] →
        (σ * M.ρ y = x0) ∧ s = 1 ∧ t = 0 := by
      intro x0 hpt
      have e0 := congrArg (fun v : E2 => v 0) hpt
      have e1 := congrArg (fun v : E2 => v 1) hpt
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
      have hy34 : y = -(3 / 4) :=
        le_antisymm (by rw [e1]; exact h34) (neg_le_of_abs_le hyabs)
      have hθeq : -(θ - step d) = 3 / 4 * l := hdivl _ (by rw [neg_div, ← e1, hy34]; ring)
      refine ⟨e0, ?_, eq_zero_of_yParam_eq hy34⟩
      apply Subtype.ext
      have : ((s : ℝ) - 1) * (step d - 3 / 2 * l) = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · have : (s : ℝ) = 1 := by linarith
        simpa using this
      · linarith
    cases heo : P.isOver (P.edge d)
    · have hpt := h.apply_add_of_not_isOver heo habs
      rw [hpt, hc] at heq
      obtain ⟨e0, hs, ht⟩ := hfin _ (W.win_injective _ heq).symm
      have hov := hsign_pos (by rw [e0]; linarith)
      refine ⟨?_, hs, ht⟩
      rw [sidePerm_apply_false, eq_of_edge_fst_eq hd hd' hc (heo.trans hov.symm)]
    · have hpt := h.apply_add_of_isOver heo habs
      rw [hpt, hc] at heq
      obtain ⟨e0, hs, ht⟩ := hfin _ (W.win_injective _ heq).symm
      have hov := hsign_neg (by rw [e0]; linarith)
      refine ⟨?_, hs, ht⟩
      rw [sidePerm_apply_false, eq_of_edge_fst_eq hd hd' hc (heo.trans hov.symm)]

/-- **Two different sides of outgoing darts meet only where one of them ends and the next one
begins.** -/
theorem sideArc_eq_imp (h : IsLayout o D par step l) (M : BandModel) {x y : P.Dart × Bool}
    (hx : o.out x.1 = true) (hy : o.out y.1 = true) (hne : x ≠ y) {s t : unitInterval}
    (heq : sideArc o D par step l M x s = sideArc o D par step l M y t) :
    (y = sidePerm o x ∧ s = 1 ∧ t = 0) ∨ (x = sidePerm o y ∧ s = 0 ∧ t = 1) := by
  obtain ⟨d, b⟩ := x
  obtain ⟨d', b'⟩ := y
  have hl := h.l_pos
  cases b <;> cases b'
  · -- two free arcs
    exfalso
    have hmem : ∀ (e : P.Dart) (u : unitInterval), o.out e = true →
        3 / 4 * l + (u : ℝ) * (step e - 3 / 2 * l) ∈ Ioo 0 (step e) := by
      intro e u he
      have hstep := h.two_mul_le_step e he
      have hu0 := u.2.1
      have hu1 := u.2.2
      have h1 : 0 ≤ (u : ℝ) * (step e - 3 / 2 * l) := mul_nonneg hu0 (by linarith)
      have h2 : (u : ℝ) * (step e - 3 / 2 * l) ≤ 1 * (step e - 3 / 2 * l) :=
        mul_le_mul_of_nonneg_right hu1 (by linarith)
      exact ⟨by linarith, by linarith⟩
    rw [sideArc_false_apply, sideArc_false_apply] at heq
    obtain ⟨k, hk⟩ := h.eq_add_of_apply_eq hy (hmem d' t hy) heq
    have hdd : d = d' := (h.eq_of_add_eq hx hy (hmem d s hx) (hmem d' t hy) hk).1
    exact hne (by rw [hdd])
  · exact h.sideArc_false_eq_true_imp M hx hy heq
  · rcases h.sideArc_false_eq_true_imp M hy hx heq.symm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1, h3, h2⟩
    · exact Or.inl ⟨h1, h3, h2⟩
  · -- two arcs of smoothings
    exfalso
    obtain ⟨σ, hσ, hval⟩ := exists_sideArc_true_apply o D par step l M d s
    obtain ⟨σ', hσ', hval'⟩ := exists_sideArc_true_apply o D par step l M d' t
    rw [hval, hval'] at heq
    have hq := mem_square_of_abs_le M (hσ.imp And.left And.left) (abs_yParam_le s)
    have hq' := mem_square_of_abs_le M (hσ'.imp And.left And.left) (abs_yParam_le t)
    by_cases hc : (P.edge d).1 = (P.edge d').1
    · rw [hc] at heq
      have hpt := (layoutWindows o D par l).win_injective _ heq
      have e0 := congrArg (fun v : E2 => v 0) hpt
      simp only [Matrix.cons_val_zero] at e0
      have hρ := M.ρ_pos (yParam s)
      have hρ' := M.ρ_pos (yParam t)
      have hov : P.isOver (P.edge d) = P.isOver (P.edge d') := by
        rcases hσ with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases hσ' with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
        · rw [h1, h2]
        · linarith
        · linarith
        · rw [h1, h2]
      have hdd : d = d' := eq_of_edge_fst_eq hx hy hc hov
      exact hne (by rw [hdd])
    · exact Set.disjoint_left.1 (h.win_disjoint hc) ⟨_, hq, rfl⟩ ⟨_, hq', heq.symm⟩

end IsLayout

end Knot.SeifertAlgorithm
