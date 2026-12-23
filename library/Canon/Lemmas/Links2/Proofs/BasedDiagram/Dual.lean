/-
The dual of a pointed Heegaard diagram and the interchanged based diagram.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Slide
import Canon.Lemmas.Links2.Proofs.BasedDiagram.Basic
import Canon.Published2.DualDiagram

/-!
# The dual of a diagram, with and without the count of circles

Both for pointed Heegaard diagrams and for based diagrams, which have any numbers of circles and
basepoints, the dual interchanges the two families of circles.

## Main result

* `Published2.Links.BasedDiagram.dual_equiv`: on pointed Heegaard diagrams the two duals agree.
-/

namespace Published2.Links.BasedDiagram

/-- The based diagram of a pointed Heegaard diagram, with its families of circles interchanged, is
the based diagram of the dual pointed Heegaard diagram. -/
theorem dual_equiv (D : FloerAnalysis.PointedDiagram) :
    (equiv D).1.dual = (equiv (dualDiagram D)).1 :=
  rfl

end Published2.Links.BasedDiagram
