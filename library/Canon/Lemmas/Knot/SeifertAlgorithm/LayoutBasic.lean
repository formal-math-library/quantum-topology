/-
Layouts: the strands in the coordinates of the windows, and the runs between the crossings.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.Layout
import Canon.Lemmas.Knot.SeifertAlgorithm.LayoutComb
import Canon.Lemmas.Diagram.PresentsCurls

/-!
# Layouts: strands and runs

The first properties of a layout (`Knot.SeifertAlgorithm.IsLayout`).  In the coordinates of the
window of a crossing the two strands are the diagonals of the square.  The parameters of the
outgoing darts cut the parameter circle into runs: the run of an outgoing dart `d` consists of
the parameters `par d + θ` with `0 ≤ θ < step d`, it ends at the parameter of the dart `P.edge d`,
and it meets no crossing after its first point.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Knot.SeifertAlgorithm

open Diagram

variable {P : PD} {o : P.Orientation} {D : PlaneDiagram 1} {par step : P.Dart → ℝ} {l : ℝ}

namespace IsLayout

/-- The two darts of a strand through a crossing have the same parameter. -/
theorem par_opp (h : IsLayout o D par step l) (d : P.Dart) : par (P.opp d) = par d :=
  (h.isMarking.1 d).2

/-- The parameter of the outgoing dart of the over strand, in terms of the darts `0` and `1` of
the crossing. -/
theorem par_overOut (h : IsLayout o D par step l) (c : P.Crossing) :
    par (overOut o c) = if P.oddOver c = true then par (c, 1) else par (c, 0) := by
  have h1 : par (c, 3) = par (c, 1) := h.par_opp (c, 1)
  have h0 : par (c, 2) = par (c, 0) := h.par_opp (c, 0)
  unfold overOut
  split_ifs <;> first | rfl | exact h1 | exact h0

/-- The parameter of the outgoing dart of the under strand, in terms of the darts `0` and `1` of
the crossing. -/
theorem par_underOut (h : IsLayout o D par step l) (c : P.Crossing) :
    par (underOut o c) = if P.oddOver c = true then par (c, 0) else par (c, 1) := by
  have h1 : par (c, 3) = par (c, 1) := h.par_opp (c, 1)
  have h0 : par (c, 2) = par (c, 0) := h.par_opp (c, 0)
  unfold underOut
  split_ifs <;> first | rfl | exact h1 | exact h0

/-- A dart of the over strand has the parameter of the outgoing dart of the over strand. -/
theorem par_of_isOver (h : IsLayout o D par step l) {d : P.Dart} (hd : P.isOver d = true) :
    par d = par (overOut o d.1) := by
  cases ho : o.out d
  · calc par d = par (P.opp (overOut o d.1)) := congrArg par (eq_opp_overOut ho hd)
      _ = par (overOut o d.1) := h.par_opp _
  · exact congrArg par (eq_overOut ho hd)

/-- A dart of the under strand has the parameter of the outgoing dart of the under strand. -/
theorem par_of_not_isOver (h : IsLayout o D par step l) {d : P.Dart} (hd : P.isOver d = false) :
    par d = par (underOut o d.1) := by
  cases ho : o.out d
  · calc par d = par (P.opp (underOut o d.1)) := congrArg par (eq_opp_underOut ho hd)
      _ = par (underOut o d.1) := h.par_opp _
  · exact congrArg par (eq_underOut ho hd)

/-- Every dart of a crossing sits at the centre of the window of the crossing. -/
theorem apply_par (h : IsLayout o D par step l) (d : P.Dart) :
    D 0 (par d) = (layoutWindows o D par l).center d.1 :=
  h.isMarking.apply_eq_of_fst_eq (overOut_fst o d.1).symm

/-- At a crossing of a layout the velocities of the two strands are linearly independent. -/
theorem planeDet_ne_zero (h : IsLayout o D par step l) (c : P.Crossing) :
    planeDet (deriv (D 0) (par (overOut o c))) (deriv (D 0) (par (underOut o c))) ≠ 0 := by
  have hdet : planeDet (deriv (D 0) (par (c, 0))) (deriv (D 0) (par (c, 1))) ≠ 0 :=
    D.planeDet_deriv_ne_zero (h.isMarking.apply_eq c) (h.isMarking.not_sameParam c)
  rw [h.par_overOut, h.par_underOut]
  split_ifs
  · rw [planeDet_swap]
    exact neg_ne_zero.2 hdet
  · exact hdet

/-- The window of a crossing, in coordinates. -/
theorem win_apply (h : IsLayout o D par step l) (c : P.Crossing) (p : E2) :
    (layoutWindows o D par l).win c p = (layoutWindows o D par l).center c +
      (((p 0 + p 1) / 2 * l) • deriv (D 0) (par (overOut o c)) +
        ((p 1 - p 0) / 2 * l) • deriv (D 0) (par (underOut o c))) := by
  have hdet : planeDet (l • deriv (D 0) (par (overOut o c)))
      (l • deriv (D 0) (par (underOut o c))) ≠ 0 := by
    have h2 : planeDet (l • deriv (D 0) (par (overOut o c)))
        (l • deriv (D 0) (par (underOut o c))) =
        l * l * planeDet (deriv (D 0) (par (overOut o c)))
          (deriv (D 0) (par (underOut o c))) := by
      simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h2]
    exact mul_ne_zero (mul_pos h.l_pos h.l_pos).ne' (h.planeDet_ne_zero c)
  have hf : (layoutWindows o D par l).frame c p =
      frameOf (l • deriv (D 0) (par (overOut o c))) (l • deriv (D 0) (par (underOut o c))) p :=
    rfl
  show (layoutWindows o D par l).center c + (layoutWindows o D par l).frame c p = _
  rw [hf, frameOf_apply hdet, smul_smul, smul_smul]

/-- In the window of its crossing the over strand is the diagonal `x = y`. -/
theorem apply_add_of_isOver (h : IsLayout o D par step l) {d : P.Dart}
    (hd : P.isOver d = true) {ϑ : ℝ} (hϑ : |ϑ| ≤ l) :
    D 0 (par d + ϑ) = (layoutWindows o D par l).win d.1 !₂[ϑ / l, ϑ / l] := by
  have hl := h.l_pos.ne'
  have e0 : (!₂[ϑ / l, ϑ / l] : E2) 0 = ϑ / l := rfl
  have e1 : (!₂[ϑ / l, ϑ / l] : E2) 1 = ϑ / l := rfl
  have h1 : (ϑ / l + ϑ / l) / 2 * l = ϑ := by
    field_simp
    ring
  have h2 : (ϑ / l - ϑ / l) / 2 * l = 0 := by ring
  rw [h.win_apply, h.straight d ϑ hϑ, h.apply_par d, ← h.par_of_isOver hd, e0, e1, h1, h2,
    zero_smul, add_zero]

/-- In the window of its crossing the under strand is the diagonal `x = -y`. -/
theorem apply_add_of_not_isOver (h : IsLayout o D par step l) {d : P.Dart}
    (hd : P.isOver d = false) {ϑ : ℝ} (hϑ : |ϑ| ≤ l) :
    D 0 (par d + ϑ) = (layoutWindows o D par l).win d.1 !₂[-(ϑ / l), ϑ / l] := by
  have hl := h.l_pos.ne'
  have e0 : (!₂[-(ϑ / l), ϑ / l] : E2) 0 = -(ϑ / l) := rfl
  have e1 : (!₂[-(ϑ / l), ϑ / l] : E2) 1 = ϑ / l := rfl
  have h1 : (-(ϑ / l) + ϑ / l) / 2 * l = 0 := by ring
  have h2 : (ϑ / l - -(ϑ / l)) / 2 * l = ϑ := by
    field_simp
    ring
  rw [h.win_apply, h.straight d ϑ hϑ, h.apply_par d, ← h.par_of_not_isOver hd, e0, e1, h1, h2,
    zero_smul, zero_add]

/-- The run of an outgoing dart ends at the parameter of the other end of its arc. -/
theorem apply_add_step (h : IsLayout o D par step l) {d : P.Dart} (hd : o.out d = true)
    (θ : ℝ) : D 0 (par d + θ) = D 0 (par (P.edge d) + (θ - step d)) := by
  obtain ⟨k, hk⟩ := h.par_edge d hd
  rw [hk, show par d + step d + k * (2 * Real.pi) + (θ - step d) =
    par d + θ + k * (2 * Real.pi) by ring]
  exact ((D.periodic 0).int_mul k (par d + θ)).symm

/-- **The runs are disjoint.**  A parameter lies in the open run of at most one outgoing dart,
at one place. -/
theorem eq_of_add_eq (h : IsLayout o D par step l) {d d' : P.Dart} (hd : o.out d = true)
    (hd' : o.out d' = true) {θ θ' : ℝ} (hθ : θ ∈ Ioo 0 (step d)) (hθ' : θ' ∈ Ioo 0 (step d'))
    {k : ℤ} (heq : par d + θ = par d' + θ' + k * (2 * Real.pi)) : d = d' ∧ θ = θ' := by
  have hm := h.isMarking
  have hθθ' : θ = θ' := by
    rcases lt_trichotomy θ θ' with h1 | h1 | h1
    · exfalso
      refine h.notMem_crossings d' hd' (θ' - θ) ⟨by linarith, by linarith [hθ.1, hθ'.2]⟩ ?_
      have e : par d' + (θ' - θ) = par d + (-k : ℤ) * (2 * Real.pi) := by
        push_cast
        linarith
      rw [e, (D.periodic 0).int_mul (-k) (par d)]
      exact hm.mem_crossings d
    · exact h1
    · exfalso
      refine h.notMem_crossings d hd (θ - θ') ⟨by linarith, by linarith [hθ'.1, hθ.2]⟩ ?_
      have e : par d + (θ - θ') = par d' + (k : ℤ) * (2 * Real.pi) := by linarith
      rw [e, (D.periodic 0).int_mul k (par d')]
      exact hm.mem_crossings d'
  refine ⟨?_, hθθ'⟩
  have hs : SameParam (0 : Fin 1) 0 (par d) (par d') := ⟨rfl, k, by rw [hθθ'] at heq; linarith⟩
  rcases hm.eq_or_eq_opp (d := d) (d' := d') hs with h1 | h1
  · exact h1.symm
  · rw [h1, o.out_opp, hd] at hd'
    exact absurd hd' (by simp)

/-- A point of an open run has no other parameter. -/
theorem eq_add_of_apply_eq (h : IsLayout o D par step l) {d : P.Dart} (hd : o.out d = true)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 (step d)) {t : ℝ} (heq : D 0 t = D 0 (par d + θ)) :
    ∃ k : ℤ, t = par d + θ + k * (2 * Real.pi) := by
  by_contra hc
  refine h.notMem_crossings d hd θ hθ ?_
  rw [← heq]
  refine D.mem_crossings heq fun hs => hc ?_
  obtain ⟨-, k, hk⟩ := hs
  exact ⟨k, by linarith⟩

/-- **The runs cover the parameter circle**, if the code has a crossing. -/
theorem exists_run (h : IsLayout o D par step l) (hne : Nonempty P.Crossing) (θ : ℝ) :
    ∃ d : P.Dart, o.out d = true ∧ ∃ θ' ∈ Ico 0 (step d), ∃ k : ℤ,
      θ = par d + θ' + k * (2 * Real.pi) := by
  classical
  obtain ⟨c⟩ := hne
  have hpi : 0 < 2 * Real.pi := by positivity
  -- the last parameter of a dart before `θ`
  have hfl : ∀ d : P.Dart,
      (⌊(θ - par d) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ θ - par d := fun d => by
    rw [← le_div_iff₀ hpi]
    exact Int.floor_le _
  have hge : ∀ (d : P.Dart) (m : ℤ), par d + m * (2 * Real.pi) ≤ θ →
      (m : ℝ) * (2 * Real.pi) ≤ ⌊(θ - par d) / (2 * Real.pi)⌋ * (2 * Real.pi) := by
    intro d m hm
    have h1 : (m : ℝ) ≤ (θ - par d) / (2 * Real.pi) := by
      rw [le_div_iff₀ hpi]
      linarith
    have h2 : (m : ℝ) ≤ ⌊(θ - par d) / (2 * Real.pi)⌋ := by exact_mod_cast Int.le_floor.2 h1
    exact mul_le_mul_of_nonneg_right h2 hpi.le
  obtain ⟨d, hdmem, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun d : P.Dart => o.out d = true)
    (fun d => par d + ⌊(θ - par d) / (2 * Real.pi)⌋ * (2 * Real.pi))
    ⟨overOut o c, Finset.mem_filter.2 ⟨Finset.mem_univ _, out_overOut o c⟩⟩
  have hd : o.out d = true := (Finset.mem_filter.1 hdmem).2
  refine ⟨d, hd, θ - (par d + ⌊(θ - par d) / (2 * Real.pi)⌋ * (2 * Real.pi)),
    ⟨by linarith [hfl d], ?_⟩, ⌊(θ - par d) / (2 * Real.pi)⌋, by ring⟩
  by_contra hc
  have hstep := not_lt.1 hc
  obtain ⟨k', hk'⟩ := h.par_edge d hd
  have heo : o.out (P.opp (P.edge d)) = true := by
    rw [o.out_opp, o.out_edge, hd]
    rfl
  have hpe : par (P.opp (P.edge d)) = par d + step d + k' * (2 * Real.pi) := by
    rw [h.par_opp, hk']
  have h1 := hge (P.opp (P.edge d)) (⌊(θ - par d) / (2 * Real.pi)⌋ - k') (by
    push_cast
    linarith)
  have h2 := hmax (P.opp (P.edge d)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, heo⟩)
  have h3 : 0 < step d := by linarith [h.two_mul_le_step d hd, h.l_pos]
  push_cast at h1
  linarith

/-- A knot diagram whose code has no crossing has no crossing. -/
theorem notMem_crossings_of_isEmpty (h : IsLayout o D par step l) (hne : IsEmpty P.Crossing)
    (θ : ℝ) : D 0 θ ∉ D.crossings := by
  intro hθ
  obtain ⟨c, -, -⟩ := h.isMarking.bijOn.surjOn hθ
  exact hne.elim c

/-- A knot diagram whose code has no crossing is an embedded circle. -/
theorem eq_add_of_apply_eq_of_isEmpty (h : IsLayout o D par step l) (hne : IsEmpty P.Crossing)
    {t θ : ℝ} (heq : D 0 t = D 0 θ) : ∃ k : ℤ, t = θ + k * (2 * Real.pi) := by
  by_contra hc
  refine h.notMem_crossings_of_isEmpty hne t (D.mem_crossings heq fun hs => hc ?_)
  obtain ⟨-, k, hk⟩ := hs
  exact ⟨k, by linarith⟩

/-- **A run meets a window only near its two ends**: a point of the open run of the outgoing dart
`d` which lies in the window square of a crossing `c` lies within `l` of the beginning of the run,
and `c` is the crossing of `d`, or within `l` of the end of the run, and `c` is the crossing of
`P.edge d`. -/
theorem mem_square_run (h : IsLayout o D par step l) {d : P.Dart} (hd : o.out d = true)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 (step d)) {c : P.Crossing}
    (hmem : D 0 (par d + θ) ∈ (layoutWindows o D par l).win c '' square) :
    (d.1 = c ∧ θ ≤ l) ∨ ((P.edge d).1 = c ∧ step d - l ≤ θ) := by
  obtain ⟨d₀, hd₀c, ϑ, k, hϑ, heq₀⟩ := h.exists_of_mem_square c (par d + θ) hmem
  -- the outgoing dart of the strand of `d₀`
  obtain ⟨d'', hd'', hd''c, hpar⟩ : ∃ d'' : P.Dart, o.out d'' = true ∧ d''.1 = c ∧
      par d'' = par d₀ := by
    cases ho : o.out d₀
    · exact ⟨P.opp d₀, by rw [o.out_opp, ho]; rfl, hd₀c, h.par_opp d₀⟩
    · exact ⟨d₀, ho, hd₀c, rfl⟩
  have heq : par d + θ = par d'' + ϑ + k * (2 * Real.pi) := by rw [hpar]; exact heq₀
  have hl := h.l_pos
  have hϑ' := abs_le.1 hϑ
  rcases lt_trichotomy ϑ 0 with h0 | h0 | h0
  · -- the point lies at the end of the run of the dart before `d''`
    right
    have he : o.out (P.edge (P.opp d'')) = true := by
      rw [o.out_edge, o.out_opp, hd'']
      rfl
    obtain ⟨k', hk'⟩ := h.par_edge _ he
    rw [P.edge_edge, h.par_opp] at hk'
    have hstep := h.two_mul_le_step _ he
    obtain ⟨h1, h2⟩ := h.eq_of_add_eq hd he hθ
      (θ' := step (P.edge (P.opp d'')) + ϑ) ⟨by linarith, by linarith⟩ (k := k + k') (by
        push_cast
        linarith)
    refine ⟨?_, by rw [h2, h1]; linarith⟩
    rw [h1, P.edge_edge]
    exact hd''c
  · -- the point would be a crossing
    exfalso
    refine h.notMem_crossings d hd θ hθ ?_
    rw [heq, h0, add_zero, (D.periodic 0).int_mul k (par d'')]
    exact h.isMarking.mem_crossings d''
  · -- the point lies at the beginning of the run of `d''`
    left
    have hstep := h.two_mul_le_step _ hd''
    obtain ⟨h1, h2⟩ := h.eq_of_add_eq hd hd'' hθ (θ' := ϑ) ⟨h0, by linarith⟩ heq
    exact ⟨by rw [h1]; exact hd''c, by rw [h2]; exact hϑ'.2⟩

end IsLayout

end Knot.SeifertAlgorithm
