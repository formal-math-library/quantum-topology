import Canon.Bordism.Unoriented.Bend
import Canon.Published3.Bordism.UnorientedBending

/-!
# Bending the ends of an unoriented bordism

An unoriented bordism read with other ends as incoming and outgoing ones, in the proofs and
officially.

## Main results

* `reverse_eq_mate`, `allIncoming_eq_bendOut`, `allOutgoing_eq_bendIn`: the three readings agree.
-/

open Unoriented Unoriented.BordismB

namespace Published3.Links.UnorientedBending

variable {m : ℕ} {M N : ClosedManifold m} (W : BordismB M N)

/-- **The reverse** of a bordism is the bordism read backwards. -/
theorem reverse_eq_mate : UnorientedBordism.reverse W = W.mate :=
  rfl

/-- **Both ends incoming**: the outgoing end is bent to the other side. -/
theorem allIncoming_eq_bendOut : UnorientedBordism.allIncoming W = W.bendOut :=
  rfl

/-- **Both ends outgoing**: the incoming end is bent to the other side. -/
theorem allOutgoing_eq_bendIn : UnorientedBordism.allOutgoing W = W.bendIn :=
  rfl

end Published3.Links.UnorientedBending
