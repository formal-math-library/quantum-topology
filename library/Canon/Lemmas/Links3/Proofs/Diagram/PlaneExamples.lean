import Canon.Lemmas.SharedLemmasB.Proofs.PlaneDiagram.Basic
import Canon.Other.Proofs.Lemmas.Knot.PlaneExamples
import Canon.Published3.Diagram.CurlDiagram
import Canon.Published3.Diagram.PlaneUnlink

/-!
# Standard plane diagrams

A row of round circles and the figure-eight curve with one of its branches over the other are
written in two ways: with curves of period one in `ℝ × ℝ`, and officially with curves of period
`2π` in the Euclidean plane.  `SharedLemmasB.PlaneDiagram.toPeriodOne` reads official diagrams with
period one.

## Main results

* `Published3.Links.PlaneExamples.toPeriodOne_planeUnlinkDiagram`: the diagrams of the unlink agree.
* `Published3.Links.PlaneExamples.eightCurve_eq`: the figure-eight curves agree.
* `Published3.Links.PlaneExamples.toPeriodOne_curlDiagram`: the curls agree.
-/

open Real
open SharedLemmasB.PlaneDiagram

namespace Published3.Links.PlaneExamples

/-- **The diagrams of the unlink agree**: the standard diagram of the unlink, read with period one,
is the row of circles. -/
theorem toPeriodOne_planeUnlinkDiagram (n : ℕ) :
    toPeriodOne (planeUnlinkDiagram n) = Canon.PlaneDiagram.circleRow n := by
  unfold toPeriodOne Canon.PlaneDiagram.circleRow
  congr 1
  funext i t
  exact Prod.ext rfl (zero_add _)

/-- **The figure-eight curves agree**, up to the change of the parameter. -/
theorem eightCurve_eq (t : ℝ) :
    Canon.PlaneDiagram.eightCurve t = coordPair (figureEightCurve (2 * π * t)) := by
  refine Prod.ext rfl ?_
  show sin (4 * π * t) = sin (2 * (2 * π * t))
  ring_nf

/-- **The curls agree**: the curl with a positive or negative crossing, read with period one, is
the figure-eight curve with the branch over that gives the crossing this sign. -/
theorem toPeriodOne_curlDiagram (b : Bool) :
    toPeriodOne (curlDiagram !b) = Canon.PlaneDiagram.eight b := by
  have hp : 2 * π ≠ 0 := by positivity
  unfold toPeriodOne Canon.PlaneDiagram.eight
  congr 1
  · funext i t
    exact (eightCurve_eq t).symm
  · funext i t
    refine propext ?_
    show cos (2 * π * t) = (if !b then 1 else -1) ↔ _
    cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false,
      cos_eq_one_iff, cos_eq_neg_one_iff] <;>
    exact exists_congr fun k => ⟨fun h => mul_left_cancel₀ hp (by linarith),
      fun h => by rw [h]; ring⟩

end Published3.Links.PlaneExamples
