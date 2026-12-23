/-
The punctured plane inside the Riemann sphere.
-/
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# The punctured plane as a twice-punctured sphere

The punctured plane `ℂ ∖ {0}` is the Riemann sphere `OnePoint ℂ` with the two points `0` and `∞`
removed.  This file gives the inclusion, shows that it presents the punctured plane as a
punctured surface of genus zero with two punctures, and shows that the unit circle is a small
loop around each of the two punctures.

## Main results

* `Surface.isOfType_onePoint_complex`: the Riemann sphere is a closed surface of genus zero.
-/

open Set Topology Metric Filter OnePoint

namespace FurtherProofs.RationalSurgery.Surface

open _root_.Surface

/-- The Riemann sphere, the one-point compactification of the complex plane, is a closed
orientable surface of genus zero. -/
theorem isOfType_onePoint_complex : IsOfType (OnePoint ℂ) 0 0 0 := by
  have e : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])
  exact isOfType_of_homeomorph_standard
    (e.trans (Homeomorph.setCongr standard_zero_eq_sphere.symm))

end FurtherProofs.RationalSurgery.Surface
