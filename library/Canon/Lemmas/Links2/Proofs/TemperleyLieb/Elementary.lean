import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Diagram
import Canon.Published2.PlanarDiagram

/-!
# Elementary planar matchings and the circles of a stack

Under the identification of planar matchings with the official Temperley–Lieb diagrams, the
identity, the cup and the cap correspond, and so do the numbers of circles that appear when two of
them are placed on top of each other.

## Main results

* `matchingEquiv_identity`, `matchingEquiv_cup`, `matchingEquiv_cap`: the elementary diagrams.
* `loopCount_eq_circles`: the circles of a stack.
-/

namespace Published2.Links.TemperleyLieb

open Canon

variable {n m k : ℕ}

/-- The matching of `n` vertical strands is the official identity diagram. -/
theorem matchingEquiv_identity (n : ℕ) :
    matchingEquiv n n (PlanarMatching.id n) = PlanarDiagram.identity n :=
  matchingEquiv_id n

/-- The matching of one arc between two top points is the official cup. -/
theorem matchingEquiv_cup : matchingEquiv 0 2 PlanarMatching.cup = PlanarDiagram.cup :=
  Subtype.ext (funext (by decide))

/-- The matching of one arc between two bottom points is the official cap. -/
theorem matchingEquiv_cap : matchingEquiv 2 0 PlanarMatching.cap = PlanarDiagram.cap :=
  Subtype.ext (funext (by decide))

/-- The number of closed loops in a stack of two planar matchings, which the proofs count as
equivalence classes of points, is the official number of circles of the composite. -/
theorem loopCount_eq_circles (D : PlanarMatching n m) (E : PlanarMatching m k) :
    D.loopCount E = PlanarDiagram.circles (matchingEquiv n m D) (matchingEquiv m k E) :=
  loopCount_eq D E

end Published2.Links.TemperleyLieb
