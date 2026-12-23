/-
The integrals in a value of the recursion kernel.
-/
import Canon.Lemmas.FurtherTheory.ArctanCurve.Functions
import Canon.Lemmas.StatementNotions.EynardOrantin.Integral

/-!
# Integrals on the curve `u = i arctan s²`, `v = -2i arctan s`

They lead from the point `-1` to the conjugate point `1`.

## Main results

* `FurtherTheory.ArctanCurve.integral_bergman`: that of the Bergman kernel with the point `2`.
* `FurtherTheory.ArctanCurve.integral_dlog_ℓ`: the integral of `dv`.
-/

noncomputable section

open TopologicalRecursion
open scoped Manifold OnePoint Real

namespace FurtherTheory.ArctanCurve

open Canon.Models.RiemannSphereOnePoint SphereForms

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The integral of the Bergman kernel, up to the factor `2`. -/
theorem integral_bergman : ∫ t in (0 : ℝ)..1, chartCoeff (bergman (2 : ℂ)) ((0 : ℂ) : OnePoint ℂ)
    (-1 + (t : ℂ) * (1 - -1)) = 1 / 3 := by
  rw [← EynardOrantin.integral_kernel]
  exact intervalIntegral.integral_congr fun t _ => chartCoeff_coe _ _ _

/-- The integral of `dv`, up to the factor `2`. -/
theorem integral_dlog_ℓ : ∫ t in (0 : ℝ)..1, chartCoeff (dlog ℓ) ((0 : ℂ) : OnePoint ℂ)
    (-1 + (t : ℂ) * (1 - -1)) = -2 * Complex.I * (π / 4) := by
  rw [← EynardOrantin.integral_arctan, ← intervalIntegral.integral_const_mul, dv_eq]
  refine intervalIntegral.integral_congr fun t _ => ?_
  exact (chartCoeff_coe _ _ _).trans (mul_one_div _ _).symm

/-- The coefficient of `du`. -/
theorem dlog_x_one : dlog x (1 : ℂ) = 2 * Complex.I := by
  have h := congrFun du_eq (1 : ℂ)
  have h1 : dx (1 : ℂ) = Complex.I := by
    show 2 * Complex.I * 1 / (1 + 1 ^ 4) = _
    ring
  rw [h1] at h
  linear_combination 2 * h

end FurtherTheory.ArctanCurve

end
