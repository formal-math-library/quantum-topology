import Canon.Lemmas.Diagram.RecordCodeIso
import Canon.Lemmas.LinkPoly.JonesInvariance

/-!
# The record word of an oriented diagram determines its Jones polynomial

Two oriented diagrams with the same record word differ by a renumbering of the ends at each
crossing that carries edges, over strands and directions
(`Diagram.PD.IsoCarrying.of_recordCode_eq`), and the Jones polynomial does not see such a
renumbering (`LinkPoly.jonesAt_eq_of_isoCarrying`).  Hence the value of the Jones polynomial can
be read from the word alone, whichever diagram with that word is taken.

## Main results

* `JonesCounting.jones_eq_of_recordCode_eq`: equal record words give equal Jones polynomials.
-/

namespace JonesCounting

open Diagram

/-- Two oriented diagrams with the same record word have the same Jones polynomial. -/
theorem jones_eq_of_recordCode_eq {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}
    (h : D.recordCode o = D'.recordCode o') : LinkPoly.jones D o = LinkPoly.jones D' o' :=
  LinkPoly.jonesAt_eq_of_isoCarrying (X := ⟨D, o⟩) (Y := ⟨D', o'⟩) _
    (PD.IsoCarrying.of_recordCode_eq h)

end JonesCounting
