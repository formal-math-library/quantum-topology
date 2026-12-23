/-
The standard tubes of the great circle in the 3-sphere.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Knot.SphereTubeMap

/-!
# The standard tubes of the great circle in the 3-sphere

For an integer `k` the map `(t, w) ↦ (e^{it}, e^{ikt} w) / √(1 + |w|²)` of `ℝ × ℂ` into the
3-sphere is a tubular neighbourhood of the great circle `t ↦ (e^{it}, 0)`: the standard one for
`k = 0`, and the one twisted `k` times around the circle in general.  The properties of the map
are proved in `Canon.Lemmas.Knot.SphereTubeMap`; this file packages them as values of `Knot.Tube`.

## Main results

* `Knot.SphereTube.tube`: the `k` times twisted tube of the great circle.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot.SphereTube

/-- The `k` times twisted tube of the great circle of the 3-sphere:
`(t, w) ↦ (e^{it}, e^{ikt} w) / √(1 + |w|²)`.  For `k = 0` it is the standard tube. -/
def tube (k : ℤ) : Tube greatCircle where
  toFun _ := tubeMap k
  contMDiff' _ := contMDiff_tubeMap k
  periodic' _ t w := tubeMap_add_two_pi k t w
  mfderiv_injective' _ p := mfderiv_tubeMap_injective k p
  injective' _ _ _ _ _ _ h := ⟨Subsingleton.elim _ _, tubeMap_injective k h⟩
  core' _ t := tubeMap_zero k t

end Knot.SphereTube
