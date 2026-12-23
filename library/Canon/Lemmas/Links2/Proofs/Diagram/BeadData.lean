/-
The elements that the universal invariant puts on the strands of a tangle.
-/
import Canon.Bridge.Proofs.Diagram.SlicedBeads
import Canon.Bridge.Proofs.Hopf.Ribbon
import Canon.Lemmas.Hopf.UniversalInvariant
import Canon.Published3.Hopf.BeadDecoration

/-!
# The elements that the universal invariant puts on the strands of a tangle

The universal invariant of a tangle is computed with beads on the strands of a diagram.  The beads
that the proofs make for a ribbon Hopf algebra are the official elements at crossings, minima and
maxima.

## Main results

* `Published2.Links.BeadData.map_leg`: the beads at a crossing.
* `Published2.Links.BeadData.lift_cup`, `Published2.Links.BeadData.lift_cap`: the beads at a minimum
  and at a maximum.
-/

noncomputable section

open Diagram.Sliced
open scoped TensorProduct

namespace Published2.Links.BeadData

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
  (hv : Hopf.IsRibbonElement k R v)

/-- **The beads on the two strands of a crossing** are the official elements there. -/
theorem map_leg (pos underUp overUp : Bool) :
    TensorProduct.map ((BeadData.ofRibbon hv.toOther).leg underUp)
        ((BeadData.ofRibbon hv.toOther).leg overUp) (if pos then R else Ring.inverse R) =
      TensorProduct.map (TensorAlgebra.ι k) (TensorAlgebra.ι k)
        (Published3.tangleCrossingBeads k R pos underUp overUp) := by
  rw [BeadData.leg, BeadData.leg, TensorProduct.map_comp]
  rfl

/-- **The bead on a minimum** is the official element there.  In the tensor algebra the proofs leave
out the element `1`. -/
theorem lift_cup (a : Canon.TangleEnd Unit) :
    TensorAlgebra.lift k LinearMap.id ((BeadData.ofRibbon hv.toOther).cup a) =
      Published3.extremumBead k R v true !a.2 := by
  cases h : a.2 <;> simp [BeadData.cup, BeadData.ofRibbon, Published3.extremumBead,
    Hopf.balancingElement_eq_balancedElement hv, h]

/-- **The bead on a maximum** is the official element there. -/
theorem lift_cap (a : Canon.TangleEnd Unit) :
    TensorAlgebra.lift k LinearMap.id ((BeadData.ofRibbon hv.toOther).cap a) =
      Published3.extremumBead k R v false a.2 := by
  cases h : a.2 <;> simp [BeadData.cap, BeadData.ofRibbon, Published3.extremumBead,
    hv.ringInverse_balancingElement, ← Hopf.balancingElement_eq_balancedElement hv, h]

end Published2.Links.BeadData
