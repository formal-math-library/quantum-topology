import Canon.Lemmas.FloerAnalysis.BP.WithLower
import Canon.Published2.DualDiagram

/-!
# The exchange of the two families of circles

In the study of finger moves the proofs exchange the two families of circles of a pointed Heegaard
diagram, to carry a statement about the lower circles over to the upper ones. The result is the
official dual of the diagram.

## Main results

* `Published2.Links.PointedDiagram.dualDiagram_eq_swap`: the dual is the exchanged diagram.
-/

namespace Published2.Links.PointedDiagram

/-- The dual of a pointed Heegaard diagram is the diagram which the proofs obtain from it by
exchanging its two families of circles, for every diagram. -/
theorem dualDiagram_eq_swap (D : FloerAnalysis.PointedDiagram) :
    dualDiagram D = FloerAnalysis.BP.swap D :=
  rfl

end Published2.Links.PointedDiagram
