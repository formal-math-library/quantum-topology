import Canon.Lemmas.FloerAnalysis.ISO.DualDiagram
import Canon.Published2.DualDiagram

/-!
# The dual of a pointed Heegaard diagram

The proofs interchange the two families of circles of a pointed Heegaard diagram. This is the
official dual of the diagram.

## Main results

* `Published2.Links.PointedDiagram.dualDiagram_eq`: the two duals are equal.
-/

namespace Published2.Links.PointedDiagram

/-- The dual of a pointed Heegaard diagram is the diagram which the proofs obtain from it by
interchanging the lower and the upper circles. -/
theorem dualDiagram_eq (D : FloerAnalysis.PointedDiagram) :
    dualDiagram D = FloerAnalysis.Duality.dual D :=
  rfl

end Published2.Links.PointedDiagram
