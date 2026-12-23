/-
Values of the extended Hessian on waves of the flat torus.
-/
import Canon.Lemmas.InstantonFloer.PhaseForm

/-!
# The Hessian on waves of the torus

The extended Hessian of the flat torus, which is also the Hessian for a perturbation with gradient
zero, is evaluated on pairs that vary along the first coordinate, with
`c = cos (2π q₀) u` and `s = sin (2π q₀) u` the components of `InstantonFloer.Closed.phaseForm u`.

* `GaugeAnalysis.extendedHessian_wave_function`: at `0` the function `s` goes to the 1-form
  `(2π c, 0, 0)`.
* `GaugeAnalysis.extendedHessian_wave_longitudinal`: at `0` the 1-form `(s, 0, 0)` goes to the function
  `-2π c`.
* `GaugeAnalysis.extendedHessian_wave_transverse`: at `0` the 1-form `(0, c, s)` is multiplied
  by `-2π`.
* `GaugeAnalysis.extendedHessian_wave_transverse_abelian`: at `(i, 0, 0)` with `u = j` the bracket adds
  `2 (0, -sin (2π q₀) k, cos (2π q₀) k)`.
-/

open scoped Manifold ContDiff Quaternion
open InstantonFloer.Closed
open SingularInstanton (imUnit)

noncomputable section

namespace GaugeAnalysis

/-- The zero function has derivative zero along the coordinate frame. -/
private theorem deriv_zero_fun (a : Fin 3) (x : Manifold.FlatTorus 3) :
    torusModel.deriv a (0 : Manifold.FlatTorus 3 → ℍ[ℝ]) x = 0 :=
  torusModel_deriv_const a 0 x

/-- At the trivial connection the function `sin (2π q₀) u` goes to `(2π cos (2π q₀) u, 0, 0)`. -/
theorem extendedHessian_wave_function (u : ℍ[ℝ]) :
    extendedHessian torusModel 0 (phaseForm u 2, 0) =
      (0, fun a q => ![(2 * Real.pi) • phaseForm u 1 q, 0, 0] a) := by
  refine Prod.ext (funext fun q => ?_) (funext fun a => funext fun q => ?_)
  · simp [extendedHessian, covAdjoint,
      torusModel_frameDivergence, deriv_zero_fun, Ring.lie_def]
  · simp only [extendedHessian, covDeriv, starCovCurl,
      torusModel_structureFunction]
    fin_cases a <;> simp [deriv_phaseForm, deriv_zero_fun, Ring.lie_def]

/-- At the trivial connection the 1-form `(sin (2π q₀) u, 0, 0)` goes to `-2π cos (2π q₀) u`. -/
theorem extendedHessian_wave_longitudinal (u : ℍ[ℝ]) :
    extendedHessian torusModel 0 (0, ![phaseForm u 2, 0, 0]) =
      ((-(2 * Real.pi)) • phaseForm u 1, 0) := by
  refine Prod.ext (funext fun q => ?_) (funext fun a => funext fun q => ?_)
  · simp [extendedHessian, covAdjoint, Fin.sum_univ_three,
      torusModel_frameDivergence, deriv_phaseForm, deriv_zero_fun, Ring.lie_def]
  · simp only [extendedHessian, covDeriv, starCovCurl,
      torusModel_structureFunction]
    fin_cases a <;> simp [deriv_phaseForm, deriv_zero_fun, Ring.lie_def]

/-- At the trivial connection `(0, cos (2π q₀) u, sin (2π q₀) u)` is an eigenvector of the Hessian
for `-2π`. -/
theorem extendedHessian_wave_transverse (u : ℍ[ℝ]) :
    extendedHessian torusModel 0 (0, phaseForm u) = (0, (-(2 * Real.pi)) • phaseForm u) := by
  refine Prod.ext (funext fun q => ?_) (funext fun a => funext fun q => ?_)
  · simp [extendedHessian, covAdjoint, torusModel_frameDivergence, deriv_phaseForm, Ring.lie_def]
  · simp only [extendedHessian, covDeriv, starCovCurl, torusModel_structureFunction]
    fin_cases a <;> simp [deriv_phaseForm, deriv_zero_fun, Ring.lie_def]; simp [phaseForm]

/-- At `(i, 0, 0)` the Hessian sends `(0, cos (2π q₀) j, sin (2π q₀) j)` to `-2π` times itself plus
`2 (0, -sin (2π q₀) k, cos (2π q₀) k)`. -/
theorem extendedHessian_wave_transverse_abelian :
    extendedHessian torusModel (fun a _ => ![imUnit 0, 0, 0] a) (0, phaseForm (imUnit 1)) =
      (0, fun a q => (-(2 * Real.pi)) • phaseForm (imUnit 1) a q +
        (2 : ℝ) • ![0, -phaseForm (imUnit 2) 2 q, phaseForm (imUnit 2) 1 q] a) := by
  refine Prod.ext (funext fun q => ?_) (funext fun a => funext fun q => ?_)
  · simp [extendedHessian, covAdjoint, Fin.sum_univ_three,
      torusModel_frameDivergence, deriv_phaseForm]
    simp [phaseForm, Ring.lie_def]
  · simp only [extendedHessian, covDeriv, starCovCurl,
      torusModel_structureFunction]
    fin_cases a <;> simp [deriv_phaseForm, deriv_zero_fun] <;> simp [phaseForm, Ring.lie_def] <;>
      ext <;>
        simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
          Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
          Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
          Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
          Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
          smul_eq_mul] <;>
        simp [imUnit] <;> ring

end GaugeAnalysis
