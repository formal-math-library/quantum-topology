import Canon.Bridge.Proofs.Bordism.Unoriented.Functor
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CrosscapScalars
import Canon.Published2.TwoDimBordism.UnorientedCircle

/-!
# The circle without orientation

In the proofs the circle of the unoriented bordism category is the oriented circle with its
orientation forgotten.  Officially it is the unit circle with its smooth structure.  The equivalence
of the two unoriented bordism categories carries the second to the first.

## Main result

* `Published2.Links.TwoDim.toUnorientedBord_unorientedCircle`.
-/

namespace Published2.Links.TwoDim

/-- **Unoriented circles agree**: the official circle, as an object of the bordism category of the
proofs, is their circle. -/
theorem toUnorientedBord_unorientedCircle :
    (Unoriented.BordismB.toUnorientedBord 1).obj TwoDimBordism.unorientedCircle =
      Canon.TQFT.unorientedCircle :=
  rfl

end Published2.Links.TwoDim
