/-
The figure-eight knot is isotopic to its mirror image.
-/
import Canon.Knot.FigureEight
import Canon.Knot.Standard
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.FigureEightTwist

/-!
# The figure-eight knot is amphicheiral

* `Knot.figureEight_isotopic_mirror`: the figure-eight knot is isotopic to its mirror image.

The isotopy is the explicit family `Knot.figureEightTwist`: the knot is a closed braid with three
strands around the vertical axis, contained in a solid torus around that axis, and the family
rotates the cross-sections of the solid torus by half a turn.
-/

open scoped Manifold ContDiff

namespace Knot

/-- **The figure-eight knot is isotopic to its mirror image.** -/
theorem figureEight_isotopic_mirror : figureEight.IsotopicB figureEight.mirror := by
  refine Link.isotopic_of_curveFamily figureEight figureEight.mirror
    (fun u _ => figureEightTwist u) (fun _ => contDiff_figureEightTwist)
    (fun u _ _ => periodic_figureEightTwist u) (fun u _ _ t => deriv_figureEightTwist_ne_zero u t)
    (fun u _ i j s t h => ⟨Subsingleton.elim i j, figureEightTwist_injective u h⟩)
    (fun i t => ?_) (fun i t => ?_)
  · rw [figureEightTwist_zero]
    rfl
  · rw [figureEightTwist_one]
    rfl

end Knot
