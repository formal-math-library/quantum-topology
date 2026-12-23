/-
Values of the Jones polynomial on three pretzel diagrams.
-/
import Canon.Diagram.Montesinos
import Canon.Lemmas.LinkPoly.JonesTableNat
import Canon.Lemmas.Knot.TwistKnotJones

/-!
# The Jones polynomial of the pretzel diagrams `P(-2, 3, 1)`, `P(-2, 3, 3)` and `P(2, -3, -3)`

The value of the Jones polynomial at `t ^ (1 / 2) = 2` in `ℤ/101` is `90` on the pretzel diagram
of `(-2, 3, 1)`, with six crossings, `91` on that of `(-2, 3, 3)`, with eight crossings, and `64`
on that of `(2, -3, -3)`, the mirror image of the latter, for every orientation.  Each value is
computed by the kernel from the table of the arcs of the diagram and the table of the directions
of its darts for one orientation, the sum over the states on natural numbers
(`LinkPoly.jonesAt_eq_of_natTables`).  The three values differ, so no knot has two of these
diagrams.
-/

open scoped Manifold

namespace Knot

open Diagram LinkPoly

/-- The value at `t ^ (1 / 2) = 2` in `ℤ/101` of the Jones polynomial of the pretzel diagram of
`(-2, 3, 1)` is `90`, for every orientation. -/
theorem jonesAt_pretzel_neg_two_three_one (o : (Diagram.pretzel [-2, 3, 1]).Orientation) :
    LinkPoly.jonesAt TwistKnotJones.two (Diagram.pretzel [-2, 3, 1]) o = 90 :=
  LinkPoly.jonesAt_eq_of_natTables TwistKnotJones.two _
    [(1, 1), (5, 2), (2, 1), (1, 2), (5, 3), (0, 0), (0, 3), (4, 0), (3, 1), (0, 2), (5, 1),
      (3, 2), (4, 1), (2, 0), (2, 3), (4, 2), (1, 3), (3, 0), (3, 3), (5, 0), (4, 3), (2, 2),
      (0, 1), (1, 0)]
    [true, true, false, false, false, false, true, true, false, true, true, false, false, true,
      true, false, false, true, true, false, true, false, false, true]
    90 (by decide +kernel) o

/-- The value at `t ^ (1 / 2) = 2` in `ℤ/101` of the Jones polynomial of the pretzel diagram of
`(-2, 3, 3)` is `91`, for every orientation. -/
theorem jonesAt_pretzel_neg_two_three_three (o : (Diagram.pretzel [-2, 3, 3]).Orientation) :
    LinkPoly.jonesAt TwistKnotJones.two (Diagram.pretzel [-2, 3, 3]) o = 91 :=
  LinkPoly.jonesAt_eq_of_natTables TwistKnotJones.two _
    [(1, 1), (5, 2), (2, 1), (1, 2), (7, 3), (0, 0), (0, 3), (4, 0), (3, 1), (0, 2), (5, 1),
      (3, 2), (4, 1), (2, 0), (2, 3), (4, 2), (1, 3), (3, 0), (3, 3), (7, 0), (6, 1), (2, 2),
      (0, 1), (6, 2), (7, 1), (5, 0), (5, 3), (7, 2), (4, 3), (6, 0), (6, 3), (1, 0)]
    [true, true, false, false, false, false, true, true, false, true, true, false, false, true,
      true, false, false, true, true, false, true, false, false, true, true, false, false, true,
      true, false, false, true]
    91 (by decide +kernel) o

/-- The value at `t ^ (1 / 2) = 2` in `ℤ/101` of the Jones polynomial of the pretzel diagram of
`(2, -3, -3)`, the mirror image of that of `(-2, 3, 3)`, is `64`, for every orientation. -/
theorem jonesAt_pretzel_two_neg_three_neg_three
    (o : (Diagram.pretzel [2, -3, -3]).Orientation) :
    LinkPoly.jonesAt TwistKnotJones.two (Diagram.pretzel [2, -3, -3]) o = 64 :=
  LinkPoly.jonesAt_eq_of_natTables TwistKnotJones.two _
    [(1, 1), (5, 2), (2, 1), (1, 2), (7, 3), (0, 0), (0, 3), (4, 0), (3, 1), (0, 2), (5, 1),
      (3, 2), (4, 1), (2, 0), (2, 3), (4, 2), (1, 3), (3, 0), (3, 3), (7, 0), (6, 1), (2, 2),
      (0, 1), (6, 2), (7, 1), (5, 0), (5, 3), (7, 2), (4, 3), (6, 0), (6, 3), (1, 0)]
    [true, true, false, false, false, false, true, true, false, true, true, false, false, true,
      true, false, false, true, true, false, true, false, false, true, true, false, false, true,
      true, false, false, true]
    64 (by decide +kernel) o

/-- No knot of the 3-sphere has both the pretzel diagram of `(-2, 3, 1)` and that of
`(-2, 3, 3)`: the Jones polynomial tells the two diagrams apart. -/
theorem not_isDiagramOfSphere_pretzel_one_of_three
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {o : (Diagram.pretzel [-2, 3, 3]).Orientation}
    (h : (Diagram.pretzel [-2, 3, 3]).IsDiagramOfSphere o K)
    (o' : (Diagram.pretzel [-2, 3, 1]).Orientation) :
    ¬(Diagram.pretzel [-2, 3, 1]).IsDiagramOfSphere o' K := fun h' => by
  have hj := LinkPoly.jonesAt_eq_of_isDiagramOfSphere TwistKnotJones.two h h'
  rw [jonesAt_pretzel_neg_two_three_three, jonesAt_pretzel_neg_two_three_one] at hj
  exact absurd hj (by decide)

/-- No knot of the 3-sphere has both the pretzel diagram of `(-2, 3, 3)` and its mirror image,
the pretzel diagram of `(2, -3, -3)`: the Jones polynomial tells the two diagrams apart. -/
theorem not_isDiagramOfSphere_pretzel_mirror_of_three
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {o : (Diagram.pretzel [-2, 3, 3]).Orientation}
    (h : (Diagram.pretzel [-2, 3, 3]).IsDiagramOfSphere o K)
    (o' : (Diagram.pretzel [2, -3, -3]).Orientation) :
    ¬(Diagram.pretzel [2, -3, -3]).IsDiagramOfSphere o' K := fun h' => by
  have hj := LinkPoly.jonesAt_eq_of_isDiagramOfSphere TwistKnotJones.two h h'
  rw [jonesAt_pretzel_neg_two_three_three, jonesAt_pretzel_two_neg_three_neg_three] at hj
  exact absurd hj (by decide)

end Knot
