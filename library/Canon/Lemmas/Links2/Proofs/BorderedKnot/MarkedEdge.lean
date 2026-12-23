/-
The two regions at the marked edge of a knot diagram.
-/
import Canon.Lemmas.BorderedKnot.KauffmanBasis.Counting
import Canon.Published2.BorderedKnot.MarkedEdge

/-!
# The two regions at the marked edge

The proofs count the corners of Kauffman states in the regions of a knot diagram other than the
unbounded one and the one above the global minimum.  These are the two official regions at the
marked edge.

## Main results

* `Published2.Links.BorderedKnot.outerRegion_eq`: the unbounded region.
* `Published2.Links.BorderedKnot.innerRegion_eq`: the bounded region at the marked edge.
-/

namespace Published2.Links.BorderedKnot

open _root_.BorderedKnot

variable (D : MarkedSlicedDiagram)

/-- **The unbounded region** of the proofs is the official one, for every marked diagram. -/
theorem outerRegion_eq : D.outerRegion = Published2.BorderedKnot.outerRegion D := rfl

/-- **The bounded region at the marked edge** of the proofs is the official one, for every marked
diagram. -/
theorem innerRegion_eq : D.innerRegion = Published2.BorderedKnot.innerRegion D := rfl

end Published2.Links.BorderedKnot
