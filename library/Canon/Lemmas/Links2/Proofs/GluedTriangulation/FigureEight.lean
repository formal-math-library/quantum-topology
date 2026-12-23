/-
The ideal triangulation of the complement of the figure-eight knot: the one of the proofs and the
official one.
-/
import Canon.Geometry.Hyperbolic.FigureEight
import Canon.Lemmas.Links2.Proofs.GluedTriangulation.PartiallyIdeal
import Canon.Lemmas.TuraevViro.IdealExamples

/-!
# The two tetrahedra of the figure-eight knot

`TuraevViro.IdealExamples.figureEight` and the official `FigureEightKnot.gluing` both glue the faces
of two tetrahedra to the complement of the figure-eight knot.  They number the vertices of the
tetrahedra in two ways.

## Main results

* `Published2.Links.FigureEight.isIso_figureEight`: the two gluings are isomorphic.
* `Published2.Links.FigureEight.figureEightPerm_relabel`: the gluing maps of the four faces
  correspond under one renumbering of the vertices of each tetrahedron.
-/

open TuraevViro.IdealExamples

namespace Published2.Links.FigureEight

/-- The numbering of the vertices of the first tetrahedron in the proofs, by the official one. -/
@[reducible] def firstLabel : Equiv.Perm (Fin 4) := Equiv.swap 2 3

/-- The numbering of the vertices of the second tetrahedron in the proofs, by the official one. -/
@[reducible] def secondLabel : Equiv.Perm (Fin 4) := Equiv.swap 1 2

/-- The gluing maps of the four faces in the proofs are the official ones after one renumbering of
the vertices of each of the two tetrahedra. -/
theorem figureEightPerm_relabel (f : Fin 4) :
    figureEightPerm (firstLabel f) = secondLabel * FigureEightKnot.gluingPerm f * firstLabel⁻¹ := by
  revert f
  decide

/-- The face pairing of the two tetrahedra in the proofs is isomorphic to the official one. -/
theorem isIso_figureEight :
    (FigureEightKnot.gluing).IsIso (GluedTriangulation.pairing figureEight.toOtherGluing) := by
  refine ⟨finTwoEquiv, ![firstLabel, secondLabel], ?_⟩
  decide

end Published2.Links.FigureEight
