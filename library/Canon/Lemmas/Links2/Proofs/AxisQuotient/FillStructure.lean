/-
The completion of the bent cusp and the official quotient by the translations along a geodesic.
-/
import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SolidTorusCompletion
import Canon.Published2.AxisQuotient

/-!
# The open solid torus as a quotient of hyperbolic 3-space

The proofs identify the open solid torus `S¹ × ℂ` with the quotient of hyperbolic 3-space by the
translations by multiples of `2π` along the vertical geodesic from `-1 / (2π)` to `∞`. The official
homeomorphism `Published2.AxisQuotient.homeomorph` is for the vertical geodesic from `0` to `∞`. A
horizontal translation moves the one geodesic to the other.

## Main results

* `Published2.Links.AxisQuotient.fillStructure_homeomorph`: the homeomorphisms agree.
-/

noncomputable section

open Canon.LatticeCusp (fillParam fillStructure)
open Canon.UpperHalfSpace3 (translationMatrix)
open Hyperbolic.UpperHalfSpace (axial toOther)

namespace Published2.Links.AxisQuotient

/-- The translations have the length `2π`. -/
theorem re_fillParam : fillParam.re = 2 * Real.pi :=
  Complex.ofReal_re _

/-- The length of the translations is not zero. -/
theorem re_fillParam_ne_zero : fillParam.re ≠ 0 :=
  re_fillParam ▸ Real.two_pi_pos.ne'

/-- **The two descriptions of the open solid torus agree**: the homeomorphism of the proofs sends
the image of a point `p` in the official solid torus to the orbit of the point which a horizontal
translation makes of `p`, for all points `p` of hyperbolic 3-space. The translation moves the
geodesic from `0` to `∞` to the one from `-1 / (2π)` to `∞`. -/
theorem fillStructure_homeomorph (p : Hyperbolic.UpperHalfSpace) :
    fillStructure (AxisQuotient.homeomorph fillParam re_fillParam_ne_zero (Quotient.mk _ p)) =
      Quotient.mk _ (translationMatrix (-fillParam⁻¹) • toOther p) := by
  rw [← fillStructure.eq_symm_apply, Canon.LatticeCusp.fillStructure_symm_mk]
  have hb : (translationMatrix (-fillParam⁻¹) • toOther p).base + fillParam⁻¹ = p.z := by
    rw [Canon.UpperHalfSpace3.translationMatrix_smul_base, neg_add_cancel_right]
    rfl
  have ht : (translationMatrix (-fillParam⁻¹) • toOther p).height = p.t :=
    Canon.UpperHalfSpace3.translationMatrix_smul_height _ _
  refine Prod.ext (congrArg Circle.exp ?_) ?_
  · change 2 * Real.pi * (Real.log √(‖p.z‖ ^ 2 + p.t ^ 2) / fillParam.re) =
      Real.log (Complex.normSq (_ + _) + _ ^ 2) / 2
    rw [hb, ht, re_fillParam, mul_div_cancel₀ _ Real.two_pi_pos.ne', Complex.normSq_eq_norm_sq,
      Real.log_sqrt (by positivity)]
  · have h (s : ℝ) : (axial (-(s * fillParam)) p).z / ((axial (-(s * fillParam)) p).t : ℂ) =
        p.z / p.t := by
      have e : -(s * fillParam) = ((-(s * (2 * Real.pi)) : ℝ) : ℂ) := by
        rw [fillParam]
        push_cast
        ring
      rw [e]
      simp only [axial, Hyperbolic.UpperHalfSpace.mk_z, Hyperbolic.UpperHalfSpace.mk_t,
        Complex.ofReal_re, Complex.ofReal_mul, Complex.ofReal_exp]
      exact mul_div_mul_left _ _ (Complex.exp_ne_zero _)
    refine (h _).trans ?_
    change _ = (_ + _) / (_ : ℂ)
    rw [hb, ht]

end Published2.Links.AxisQuotient

end
