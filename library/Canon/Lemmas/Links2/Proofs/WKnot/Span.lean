import Canon.Lemmas.Links2.Proofs.WKnot.Alexander
import Canon.Published2.WKnot.Span

/-!
# Spans and directions of the crossings of a long w-knot: the two versions agree

The matrix of spans and the directions of the arrows of a Gauss diagram of the proofs are those of
its official diagram, whose crossings are numbered by the order of their over passages.

## Main results

* `Published2.Links.WKnot.spanMatrix_submatrix`
* `Published2.Links.WKnot.direction_eq`
-/

namespace Published2.Links.WKnot

open Canon.FiniteType.WKnot (GaussDiagram)

/-- **The matrix of spans of a diagram is that of its official diagram**, once the crossings are
numbered by the order of their over passages. -/
theorem spanMatrix_submatrix (D : GaussDiagram) :
    (Published2.WKnot.spanMatrix (toLong D)).submatrix (arrowsEquiv D) (arrowsEquiv D) =
      D.spanMatrix :=
  spanMatrix_toLong D

/-- **The direction of an arrow is that of its crossing in the official diagram.** -/
theorem direction_eq (D : GaussDiagram) (a : D.arrows) :
    Published2.WKnot.direction (toLong D) (arrowsEquiv D a) = D.direction a :=
  direction_arrowsEquiv D a

end Published2.Links.WKnot
