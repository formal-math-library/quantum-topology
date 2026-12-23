import Canon.Other.Proofs.Lemmas.Knot.SphereCurves
import Canon.Published3.Geometry.VivianiCurve

/-!
# Viviani's curve

Viviani's curve is written in two ways, which differ in the parameter: the official one has period
`2π` and the other one has period one.

## Main results

* `Published3.Links.VivianiCurve.vivianiCurve_eq`: the two curves agree.
-/

open Real

namespace Published3.Links.VivianiCurve

/-- **The two forms of Viviani's curve agree**, up to the change of the parameter. -/
theorem vivianiCurve_eq (t : ℝ) :
    Canon.SphereCurves.vivianiCurve t = vivianiCurve (2 * π * t) := by
  simp [Canon.SphereCurves.vivianiCurve, vivianiCurve, mul_comm]

end Published3.Links.VivianiCurve
