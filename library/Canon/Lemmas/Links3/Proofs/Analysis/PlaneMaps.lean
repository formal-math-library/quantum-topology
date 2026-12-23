import Canon.Other.Proofs.Lemmas.Analysis.HalfDiscMap
import Canon.Other.Proofs.Lemmas.Analysis.PlaneOrbitEscape
import Canon.Other.Proofs.Lemmas.Analysis.SchwarzReflection
import Canon.Published3.Complex.CayleyTransform
import Canon.Published3.Complex.SchwarzReflection
import Canon.Published3.Dynamics.PlanarFlowBox

/-!
# Some maps of the complex plane

The extension by reflection, the Cayley transform and the flow box of a planar flow that the proofs
use are the official ones.

## Main results

* `Published3.Links.schwarzExtension_eq`: the extensions by reflection are equal.
* `Published3.Links.lineToCircle_eq_cayleyTransform`: the Cayley transforms are equal.
* `Published3.Links.flowBox_eq_planarFlowBox`: the flow boxes of the flow of a vector field are
  equal.
-/

namespace Published3.Links

/-- The extensions of a function by reflection in the real axis are equal. -/
theorem schwarzExtension_eq (f : ℂ → ℂ) : Canon.schwarzExtension f = schwarzExtension f :=
  rfl

/-- The map of the upper half-plane to the unit disc that sends infinity to the point `P` of the
circle is the Cayley transform. -/
theorem lineToCircle_eq_cayleyTransform (P : Circle) : Canon.lineToCircle P = cayleyTransform P :=
  funext fun _ => mul_div_assoc _ _ _

/-- The flow boxes at `p` are equal for a flow with the velocity `V p` there, in particular for the
flow of the vector field `V`. -/
theorem flowBox_eq_planarFlowBox {V : ℂ → ℂ} {φ : Flow ℝ ℂ} {p : ℂ}
    (h : HasDerivAt (fun t => φ t p) (V p) 0) :
    Canon.flowBox V (fun t z => φ t z) p = planarFlowBox φ p :=
  funext fun q => by rw [Canon.flowBox, planarFlowBox, h.deriv]

end Published3.Links
