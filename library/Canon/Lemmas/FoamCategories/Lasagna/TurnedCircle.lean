/-
The drawn circle on the moved circle, placed after half a turn.
-/
import Canon.Lemmas.FoamCategories.Lasagna.MovedCircle
import Canon.Lemmas.FoamCategories.Lasagna.TurnEvent

/-!
# The moved circle after half a turn

The diagram of the circle moved by `a` can be placed on that circle in many ways.  Here its chart
is followed by the half turn about the centre of the circle.

## Main definition and result

* `FoamCat.MovedCircle.turned a`: the drawn link with the turned chart.
* `FoamCat.MovedCircle.turned_chart_ne`: a corner of the diagram is placed elsewhere.
-/

noncomputable section

namespace FoamCat.MovedCircle

open DrawnCurves

variable (a : ℝ)

/-- The chart of the moved circle, followed by the half turn about its centre. -/
def turnedChart : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  (chart a).trans ((Homeomorph.neg (ℝ × ℝ)).trans (Homeomorph.addRight (2 * a, 0)))

theorem turnedChart_apply (x : ℝ × ℝ) : turnedChart a x = -chart a x + (2 * a, 0) := rfl

/-- Half a period further the circle is at the opposite point. -/
theorem link_add_pi (i : Fin 1) (t : ℝ) :
    link a i (t + Real.pi) = -link a i t + !₂[2 * a, 0, 0] := by
  ext j
  fin_cases j <;> simp [link_apply, Knot.unknot, Knot.unknotCurve]
  ring

/-- The moved diamond is drawn on the moved circle by the turned chart, too. -/
theorem draws_turned : Draws (diagram a) (link a) (turnedChart a) := by
  obtain ⟨⟨ψ, hψ⟩, hP, comp, u, hu, hnext, hcov, -⟩ := draws a
  refine ⟨⟨⟨fun t => (ψ.toFun t).trans ((Homeomorph.addRight (-(a, 0))).trans
      ((planeTurn (Real.pi * t)).trans (Homeomorph.addRight (a, 0)))), ?_, fun x => ?_⟩,
      fun x => ?_⟩, hP, comp, fun e s => u e s + Real.pi,
    fun e => ⟨(hu e).1.add continuousOn_const, fun _ hs _ ht h =>
      add_lt_add_left ((hu e).2.1 hs ht h) _, fun s hs => ?_⟩, fun e e' h => ?_, fun i θ => ?_,
    fun c => c.elim0⟩
  · simp only [Homeomorph.trans_apply, Homeomorph.coe_addRight, planeTurn_apply]
    have : Continuous fun p : ℝ × (ℝ × ℝ) => ψ.toFun p.1 p.2 := ψ.2.1
    fun_prop
  · show planeTurn (Real.pi * 0) (ψ.1 0 x + -(a, 0)) + (a, 0) = x
    rw [ψ.2.2, mul_zero, planeTurn_zero]
    abel
  · show planeTurn (Real.pi * 1) (ψ.toFun 1 x + -(a, 0)) + (a, 0) = turnedChart a x
    rw [hψ, turnedChart_apply]
    ext <;> simp [planeTurn_apply]
    ring
  · rw [link_add_pi, turnedChart_apply, ← (hu e).2.2 s hs]
    simp [planeProj]
  · rw [link_add_pi, link_add_pi, hnext e e' h]
  · obtain ⟨e, s, hs, h⟩ := hcov i (θ - Real.pi)
    exact ⟨e, s, hs, by rw [link_add_pi, ← h, ← link_add_pi, sub_add_cancel]⟩

/-- The circle moved by `a`, with its diagram placed after half a turn. -/
def turned : DrawnLink where
  diagram := diagram a
  uncoloured _ := rfl
  apart _ _ _ := .inl fun c => c.elim0
  numComponents := 1
  link := link a
  chart := turnedChart a
  draws := draws_turned a

/-- The first corner of the diagram is placed on the other side of the circle. -/
theorem turned_chart_ne : (turned a).chart (corner 0 + (a, 0)) ≠
    (drawn a).chart (corner 0 + (a, 0)) := by
  have h : chart a (corner 0 + (a, 0)) = (1 + a, 0) := by
    show circleChart (corner 0 + (a, 0) + -(a, 0)) + (a, 0) = _
    rw [add_neg_cancel_right, circleChart_apply]
    ext <;> simp [corner, widen_one]
  show -chart a (corner 0 + (a, 0)) + (2 * a, 0) ≠ chart a (corner 0 + (a, 0))
  rw [h]
  intro h0
  have := congrArg Prod.fst h0
  simp at this
  linarith

end FoamCat.MovedCircle

end
