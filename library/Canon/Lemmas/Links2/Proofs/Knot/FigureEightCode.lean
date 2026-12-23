import Canon.Knot.FigureEight
import Canon.Lemmas.Diagram.CodeLink
import Canon.Lemmas.Links2.Proofs.Diagram.OrientedCode
import Canon.Other.Proofs.Lemmas.Knot.FigureEight.Curve

/-!
# The code of the figure-eight knot

`Canon.LinkDiagram.figureEight` is an oriented code with four crossings. Officially the figure-eight
knot is the curve `Knot.figureEight` in space. The code is the vertical projection of this curve,
and the knots that the code draws are exactly the knots isotopic to it.

## Main results

* `Published2.Links.FigureEightCode.isProjectionOf_figureEight`: the projection of the curve.
* `Published2.Links.FigureEightCode.isDiagramOf_iff_isotopicB`: the knots drawn by the code.
-/

open scoped Manifold

namespace Published2.Links.FigureEightCode

open _root_.Diagram PD Real

/-- The figure-eight knot of the proofs, a curve of period one, is the official figure-eight knot,
a curve of period `2π`, run through in the time one. -/
theorem toPeriodOne_figureEight : Knot.figureEight.toPeriodOne = Canon.KnotExample.eightKnot := by
  have h : ∀ t, Knot.figureEightCurve (2 * π * t) = Canon.KnotExample.eightCurve t := fun t => by
    simp only [Knot.figureEightCurve, Canon.KnotExample.eightCurve, Canon.KnotExample.eightRadius]
    ring_nf
  unfold Knot.Link.toPeriodOne Canon.KnotExample.eightKnot
  congr
  exact funext fun _ => funext h

/-- The code of the figure eight is the vertical projection of the official figure-eight knot. -/
theorem isProjectionOf_figureEight :
    Canon.LinkDiagram.figureEight.IsProjectionOf Knot.figureEight.toPeriodOne :=
  toPeriodOne_figureEight ▸ Canon.KnotExample.figureEight_isProjectionOf

/-- **Figure-eight knots agree.** The knots drawn by the code of the figure eight are the knots
isotopic to the official figure-eight knot. -/
theorem isDiagramOf_iff_isotopicB (h : Canon.LinkDiagram.figureEight.IsPlanar)
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    (ofUnoriented Canon.LinkDiagram.figureEight.toUnorientedDiagram h).IsDiagramOf
        (ofLinkOrientation Canon.LinkDiagram.figureEight h) K ↔ K.IsotopicB Knot.figureEight := by
  obtain ⟨E, hE, _, hP⟩ := Diagram.isProjectionOf_toPeriodOne_iff.1 isProjectionOf_figureEight
  have h8 : (ofUnoriented Canon.LinkDiagram.figureEight.toUnorientedDiagram h).IsDiagramOf
      (ofLinkOrientation Canon.LinkDiagram.figureEight h) Knot.figureEight :=
    ⟨E, hP, hE.isDiagramOf⟩
  exact ⟨fun hK => Knot.Link.equivalent_iff_isotopic.1 (hK.equivalent h8),
    fun hK => h8.of_isotopic hK.symm⟩

end Published2.Links.FigureEightCode
