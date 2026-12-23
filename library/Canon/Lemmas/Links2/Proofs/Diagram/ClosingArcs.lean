/-
The arcs that close up a tangle diagram with four ends.
-/
import Canon.Lemmas.Diagram.RationalTangleJones

/-!
# The closures of a tangle diagram with four ends

A tangle diagram with four ends has two closures, the numerator and the denominator. The proofs
record the arcs that join the ends by the map `Diagram.RationalJones.closePair`, which takes each
end to its partner.

## Main results

* `Published2.Links.Diagram.closePair_closePair`
* `Published2.Links.Diagram.numerator_eq_closeUp`, `Published2.Links.Diagram.denominator_eq_closeUp`
-/

open Diagram Diagram.RationalJones

namespace Published2.Links.Diagram

/-- The arcs of a closure join the ends in pairs: an end is the partner of its partner. -/
theorem closePair_closePair (b : Bool) (e : Fin 2 ⊕ Fin 2) : closePair b (closePair b e) = e := by
  revert b e
  decide

/-- **The numerator closure** of a tangle diagram joins each of its four ends to the partner that
`closePair true` gives it. -/
theorem numerator_eq_closeUp (T : TangleB.PD 2 2) :
    numerator T = closeUp T endNW (closePair true endNW) endSW (closePair true endSW)
      (by decide) (by decide) :=
  rfl

/-- **The denominator closure** of a tangle diagram joins each of its four ends to the partner that
`closePair false` gives it. -/
theorem denominator_eq_closeUp (T : TangleB.PD 2 2) :
    denominator T = closeUp T endNW (closePair false endNW) endNE (closePair false endNE)
      (by decide) (by decide) :=
  rfl

end Published2.Links.Diagram
