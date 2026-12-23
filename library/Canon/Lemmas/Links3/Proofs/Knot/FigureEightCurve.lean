import Canon.Bridge.Proofs.Knot.Link
import Canon.Knot.FigureEight
import Canon.Other.Proofs.Lemmas.Knot.FigureEight.Curve

/-!
# The curve of the figure-eight knot

The curve of period one `t ↦ ((2 + cos 4πt) cos 6πt, (2 + cos 4πt) sin 6πt, sin 8πt)` is the
official figure-eight knot `Knot.figureEight`, which has period `2π`, after the change of parameter
`t ↦ 2πt`.

## Main results

* `Published3.Links.FigureEight.eightCurve_eq`: for the curves.
* `Published3.Links.FigureEight.toPeriodOne_figureEight`: for the links.
-/

open Real

namespace Published3.Links.FigureEight

/-- **The figure-eight curves agree**, after the period `2π` is rescaled to one. -/
theorem eightCurve_eq (t : ℝ) :
    Canon.KnotExample.eightCurve t = Knot.figureEight 0 (2 * π * t) := by
  simp only [Canon.KnotExample.eightCurve, Canon.KnotExample.eightRadius, Knot.figureEight,
    Knot.Link.ofContDiff_apply, Knot.figureEightCurve]
  ring_nf

/-- The official figure-eight knot, run with period one, is the knot of the curve of period one. -/
theorem toPeriodOne_figureEight : Knot.figureEight.toPeriodOne = Canon.KnotExample.eightKnot := by
  have h : Knot.figureEight.toPeriodOne.curve = Canon.KnotExample.eightKnot.curve := by
    refine funext fun (i : Fin 1) => funext fun t => ?_
    rw [Subsingleton.elim i 0]
    exact (eightCurve_eq t).symm
  simp only [Knot.Link.toPeriodOne, Canon.KnotExample.eightKnot] at h ⊢
  congr

end Published3.Links.FigureEight
