import Canon.Lemmas.BorderedKnot.KauffmanBasis.Generators
import Canon.Published2.BorderedKnot.MarkedEdge

/-!
# The contributions of corners to the gradings

The Maslov and Alexander contributions `maslovTerm` and `alexanderTerm` of a corner of a crossing of
a marked sliced diagram, in the proofs about Kauffman states, are the official ones.

## Main results

* `Published2.Links.BorderedKnot.maslovTerm_eq`, `alexanderTerm_eq`
-/

namespace Published2.Links.BorderedKnot

open _root_.BorderedKnot

variable (D : MarkedSlicedDiagram) (i : Fin D.numCrossings) (q : Corner)

/-- The Maslov contribution of a corner in the proofs is the official one. -/
theorem maslovTerm_eq :
    D.maslovTerm i q = Published2.BorderedKnot.maslovContribution D i q :=
  rfl

/-- The Alexander contribution of a corner in the proofs is the official one. -/
theorem alexanderTerm_eq :
    D.alexanderTerm i q = Published2.BorderedKnot.alexanderContribution D i q :=
  rfl

end Published2.Links.BorderedKnot
