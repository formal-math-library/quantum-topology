/-
The total area of the plane for the Fubini-Study density.
-/
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Fubini-Study area of the plane

In the affine chart `ℂ` of the projective line the Fubini-Study area form has the density
`2 / (1 + |z|²)²` with respect to Lebesgue measure. Its total mass is `2 π`, the area of the
round sphere of radius `1 / √2`, and the function `1 - log (1 + |z|²)` has mean zero for it.

## Main results

* `Complex.lintegral_ofReal_comp_norm`: polar coordinates for a radial integrand,
  `∫_ℂ g(|z|) = 2 π ∫_0^∞ r g(r) dr`.
-/

open MeasureTheory Set Filter Topology
open scoped Real ENNReal

namespace FurtherProofs.RationalSurgery

/-- Polar coordinates for a radial integrand: `∫_ℂ g(|z|) = 2 π ∫_0^∞ r g(r) dr`, with values
in `[0, ∞]`. -/
theorem Complex.lintegral_ofReal_comp_norm {g : ℝ → ℝ} (hg : Measurable g) :
    ∫⁻ z : ℂ, ENNReal.ofReal (g ‖z‖) =
      ENNReal.ofReal (2 * π) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * g r) := by
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  simp_rw [Complex.norm_polarCoord_symm]
  rw [Measure.volume_eq_prod, setLIntegral_prod]
  · have h2 : ∀ r ∈ Ioi (0 : ℝ), ∫⁻ _θ in Ioo (-π) π,
        ENNReal.ofReal r • ENNReal.ofReal (g |r|) =
        ENNReal.ofReal (2 * π) * ENNReal.ofReal (r * g r) := by
      intro r hr
      rw [setLIntegral_const, Real.volume_Ioo, abs_of_pos hr, smul_eq_mul,
        ← ENNReal.ofReal_mul (le_of_lt hr), mul_comm]
      congr 2
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi h2,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · refine Measurable.aemeasurable ?_
    fun_prop

end FurtherProofs.RationalSurgery
