import Canon.Bridge.Proofs.Slope.ConnectedSum

/-!
# Slopes of a sequence of degrees and Jones slopes

The proofs define the slopes `Canon.degreeSlopes δ` of a sequence `δ` of rational numbers and apply
them to the extreme degrees of the coloured Jones polynomials of a code of a knot. These are the
official Jones slopes `Slope.jonesSlopes` and `Slope.lowerJonesSlopes`.

## Main results

* `Published2.Links.Slope.jonesSlopes_eq`: the official Jones slopes of any diagram are the slopes
  of its sequence of highest degrees.
* `Published2.Links.Slope.jonesSlopes_eq_toLinkDiagram`: they are the slopes that the proofs take
  for the code of a knot diagram.
* `Published2.Links.Slope.jonesSlopes_eq_of_represents`: they are the slopes that the proofs take
  for any code of the same knot.
-/

open Set Topology
open scoped Manifold

namespace Published2.Links.Slope

variable (D : Diagram.PD) (o : D.Orientation)

/-- The official Jones slopes of an oriented diagram are the slopes `Canon.degreeSlopes` of the
sequence of the highest degrees of its coloured Jones polynomials with value `1` on the unknot. -/
theorem jonesSlopes_eq :
    Slope.jonesSlopes D o =
      Canon.degreeSlopes fun n => LinkPoly.maxQDegree (LinkPoly.coloredJonesRatio D o n) := by
  ext x
  simp only [Slope.jonesSlopes, Canon.degreeSlopes, mem_ofPred_eq]
  push_cast
  rfl

/-- The official lower Jones slopes of an oriented diagram are the slopes `Canon.degreeSlopes` of
the sequence of the lowest degrees of its coloured Jones polynomials with value `1` on the
unknot. -/
theorem lowerJonesSlopes_eq :
    Slope.lowerJonesSlopes D o =
      Canon.degreeSlopes fun n => LinkPoly.minQDegree (LinkPoly.coloredJonesRatio D o n) := by
  ext x
  simp only [Slope.lowerJonesSlopes, Canon.degreeSlopes, mem_ofPred_eq]
  push_cast
  rfl

/-- The official Jones slopes of a knot diagram are the slopes that the proofs take for its code:
`Canon.degreeSlopes` of the highest degrees of the coloured Jones polynomials of the code. -/
theorem jonesSlopes_eq_toLinkDiagram (hD : Fintype.card D.Component = 1) :
    Slope.jonesSlopes D o =
      Canon.degreeSlopes fun n => Canon.maxQDegree ((D.toLinkDiagram o).coloredJones n) := by
  rw [jonesSlopes_eq, ← (D.toLinkDiagram o).degreeSlopes_reducedMax]
  exact congrArg _ (funext fun n => (LinkPoly.cableBracketsAgree_toLinkDiagram D o
    ).maxQDegree_coloredJonesRatio_eq (D.writhe_toLinkDiagram o).symm hD n)

/-- The official lower Jones slopes of a knot diagram are the slopes that the proofs take for its
code: `Canon.degreeSlopes` of the lowest degrees of the coloured Jones polynomials of the code. -/
theorem lowerJonesSlopes_eq_toLinkDiagram (hD : Fintype.card D.Component = 1) :
    Slope.lowerJonesSlopes D o =
      Canon.degreeSlopes fun n => Canon.minQDegree ((D.toLinkDiagram o).coloredJones n) := by
  rw [lowerJonesSlopes_eq, ← (D.toLinkDiagram o).degreeSlopes_reducedMin]
  exact congrArg _ (funext fun n => (LinkPoly.cableBracketsAgree_toLinkDiagram D o
    ).minQDegree_coloredJonesRatio_eq (D.writhe_toLinkDiagram o).symm hD n)

variable {D o} {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The official Jones slopes of a diagram of a knot `K` of the 3-sphere are the slopes that the
proofs take for any code `E` of a knot of space isotopic to `K`. -/
theorem jonesSlopes_eq_of_represents (h : D.IsDiagramOfSphere o K) (hL : K.IsotopicB L.toSphere)
    {E : Canon.LinkDiagram} (hE : E.Represents L.toPeriodOne) :
    Slope.jonesSlopes D o = Canon.degreeSlopes fun n => Canon.maxQDegree (E.coloredJones n) :=
  h.jonesSlopes_eq_degreeSlopes hL hE

end Published2.Links.Slope
