import Canon.Bridge.Proofs.Knot.Link
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.RoundCircle
import Canon.Published2.RoundUnknot

/-!
# The round circle in a vertical plane

The round circle `Canon.Kontsevich.roundKnot`, a knot of period one, is the official
`Published2.roundUnknot`, a knot of period `2π`, after the change of parameter `s ↦ 2πs`.

## Main results

* `Published2.Links.RoundKnot.toPeriodOneKnot_roundUnknot`
-/

namespace Published2.Links.RoundKnot

/-- The official round unknot, read as a knot of period one, is the round circle of the computation
of the Kontsevich integral. -/
theorem toPeriodOneKnot_roundUnknot :
    Published2.roundUnknot.toPeriodOneKnot = Canon.Kontsevich.roundKnot :=
  rfl

end Published2.Links.RoundKnot
