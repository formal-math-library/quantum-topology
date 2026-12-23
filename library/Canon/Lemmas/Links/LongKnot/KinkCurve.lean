import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.GaussDiagram.Formula.KinkKnot

/-!
# The plane curve with one kink

The curve `t ↦ (t (1 - b t), b t)`, for the smooth bump `b` on `[-1, 1]` with `b (-1/2) = b (1/2) =
1`, runs along the first axis, makes one loop, and crosses itself once, at the parameters `-1/2` and
`1/2`. -/

open scoped ContDiff

namespace Published.LongKnot

open Knot.LongKnot.Kink

/-- The plane curve with one kink. -/
noncomputable def kinkCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[t * (1 - bump t), bump t]

/-- The curve with one kink is the projection of a long knot. -/
theorem proj_eq_kinkCurve {c : ℝ} (hc : c ≠ 0) :
    (knot 1 1 c one_ne_zero (Or.inr hc)).proj = kinkCurve := by
  funext t
  rw [proj_knot, kinkCurve, one_mul, one_mul, one_mul]

/-- The projection of the long knot with the curve with one kink is regular. -/
theorem isRegular_kink {c : ℝ} (hc : c ≠ 0) : (knot 1 1 c one_ne_zero (Or.inr hc)).IsRegular :=
  isRegular_knot 1 1 c one_ne_zero (Or.inr hc) (by simpa using one_lt_bump_zero.ne')

/-- The curve is smooth. -/
theorem contDiff_kinkCurve : ContDiff ℝ ∞ kinkCurve :=
  proj_eq_kinkCurve one_ne_zero ▸
    Diagram.vertProjL.contDiff.comp (knot 1 1 1 one_ne_zero (Or.inr one_ne_zero)).contDiff'

/-- The velocity of the curve vanishes nowhere. -/
theorem deriv_kinkCurve_ne_zero (t : ℝ) : deriv kinkCurve t ≠ 0 :=
  proj_eq_kinkCurve one_ne_zero ▸ (isRegular_kink one_ne_zero).1 t

/-- The curve crosses itself transversally. -/
theorem linearIndependent_kinkCurve (s t : ℝ) (hst : s ≠ t) (h : kinkCurve s = kinkCurve t) :
    LinearIndependent ℝ ![deriv kinkCurve s, deriv kinkCurve t] := by
  have := (isRegular_kink one_ne_zero).2.1 s t hst
  rw [proj_eq_kinkCurve one_ne_zero] at this
  exact this h

/-- The curve has no triple points. -/
theorem no_triple_kinkCurve (s t u : ℝ) (h : kinkCurve s = kinkCurve t)
    (h' : kinkCurve t = kinkCurve u) : s = t ∨ t = u ∨ s = u := by
  have := (isRegular_kink one_ne_zero).2.2 s t u
  rw [proj_eq_kinkCurve one_ne_zero] at this
  exact this h h'

/-- Outside `[-1, 1]` the curve is the first axis. -/
theorem kinkCurve_eq_line {t : ℝ} (h : 1 ≤ |t|) : kinkCurve t = !₂[t, 0] := by
  rw [kinkCurve, bump_eq_zero h, sub_zero, mul_one]

/-- The curve meets itself at the parameters `-1/2` and `1/2` only. -/
theorem kinkCurve_eq_iff {s t : ℝ} (hst : s ≠ t) :
    kinkCurve s = kinkCurve t ↔ (s = -(1 / 2) ∧ t = 1 / 2) ∨ (s = 1 / 2 ∧ t = -(1 / 2)) := by
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp only [kinkCurve, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hs : |s| < 1 := by
      by_contra hs
      rw [← h1, bump_eq_zero (not_lt.1 hs)] at h0
      exact hst (by linarith)
    rcases eq_or_eq_neg_of_bump_eq h1 hs with h2 | h2
    · exact absurd h2 hst
    · rw [← h1, h2] at h0
      have ht : t ≠ 0 := fun h3 => hst (by rw [h2, h3, neg_zero])
      have h3 : bump (-t) = 1 := by
        have := mul_left_cancel₀ ht (show t * bump (-t) = t * 1 by linarith)
        exact this
      rcases eq_or_eq_neg_of_bump_eq (h3.trans bump_half.symm) (by rwa [← h2]) with h4 | h4
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
  · have h : kinkCurve (-(1 / 2)) = kinkCurve (1 / 2) := by
      rw [kinkCurve, kinkCurve, bump_neg, bump_half, sub_self, mul_zero, mul_zero]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h
    · exact h.symm

/-- At the self-intersection the first passage points to the left of the second one. -/
theorem planeDet_kinkCurve :
    Diagram.planeDet (deriv kinkCurve (1 / 2)) (deriv kinkCurve (-(1 / 2))) = 256 / 81 := by
  rw [← proj_eq_kinkCurve one_ne_zero, deriv_proj_knot, deriv_proj_knot, bump_neg, bump_half,
    deriv_bump_half, deriv_bump_neg_half]
  simp [Diagram.planeDet]
  norm_num

/-- At the self-intersection the second passage points to the right of the first one. -/
theorem planeDet_kinkCurve_neg :
    Diagram.planeDet (deriv kinkCurve (-(1 / 2))) (deriv kinkCurve (1 / 2)) = -(256 / 81) := by
  rw [Diagram.planeDet_swap, planeDet_kinkCurve]

end Published.LongKnot
