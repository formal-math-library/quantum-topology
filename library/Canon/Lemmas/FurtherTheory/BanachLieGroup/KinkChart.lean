/-
The additive group of the line in a chart that is differentiable only once.
-/
import Canon.Lemmas.Analysis.MulAbs
import Canon.Lemmas.FurtherTheory.BanachLieGroup.SmoothChart
import Canon.Lemmas.Manifold.HalfSpaceKink
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# The line as a group with the chart `x ↦ x + x |x|`

In this chart the addition of the line has a continuous derivative, but no second one at `0`. So the
left Maurer–Cartan form is continuous and not differentiable.

## Main results

* `FurtherTheory.exists_not_contMDiff_maurerCartan`: a group whose product and inverse are
  continuously differentiable and whose left Maurer–Cartan form is not smooth.
-/

open Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

/-- The derivative of the kink. -/
theorem hasDerivAt_kink (x : ℝ) : HasDerivAt kink (1 + 2 * |x|) x :=
  (hasDerivAt_id' x).add (Real.hasDerivAt_mul_abs x)

/-- The kink is continuously differentiable. -/
theorem contDiff_kink : ContDiff ℝ 1 kink :=
  contDiff_id.add Real.contDiff_one_mul_abs

/-- So is its inverse. -/
theorem contDiff_kink_symm : ContDiff ℝ 1 kink.symm :=
  kink.contDiff_symm_deriv (fun x => by positivity) hasDerivAt_kink contDiff_kink

/-- **A group of class `C^1` need not be a Lie group**: there are charts of the line in which the
addition is continuously differentiable, but the left Maurer–Cartan form is not smooth. -/
theorem exists_not_contMDiff_maurerCartan : ∃ (_ : ChartedSpace ℝ (Multiplicative ℝ))
    (_ : LieGroup 𝓘(ℝ, ℝ) 1 (Multiplicative ℝ)),
      ¬ ContMDiff 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, ℝ) ∞ fun w : TangentBundle 𝓘(ℝ, ℝ) (Multiplicative ℝ) =>
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun h => w.1⁻¹ * h) w.1 w.2 : ℝ) := by
  let φ : Multiplicative ℝ ≃ₜ ℝ := kink
  let _ : ChartedSpace ℝ (Multiplicative ℝ) :=
    φ.toOpenPartialHomeomorph.singletonChartedSpace rfl
  have hG : LieGroup 𝓘(ℝ, ℝ) 1 (Multiplicative ℝ) :=
    lieGroup_singleton φ contDiff_kink contDiff_kink_symm
  have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 φ.symm :=
    contMDiffOn_univ.1 (contMDiffOn_chart_symm (x := (1 : Multiplicative ℝ)))
  refine ⟨inferInstance, hG, fun h => ?_⟩
  -- the constant vector field of the chart
  have h4 : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent
      fun y : ℝ => (⟨φ.symm y, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) (Multiplicative ℝ)) := fun y => by
    refine (mdifferentiableAt_totalSpace _ _).2 ⟨h2.mdifferentiable one_ne_zero y, ?_⟩
    refine (mdifferentiableAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    have h0 : HasFDerivWithinAt (fun t => φ (φ.symm t)) (ContinuousLinearMap.id ℝ ℝ)
        (Set.range (id : ℝ → ℝ)) (φ (φ.symm t)) := by
      simpa [Function.id_def] using hasFDerivAt_id (𝕜 := ℝ) t
    exact congrArg (fun f : ℝ →L[ℝ] ℝ => f 1) (h0.fderivWithin (by simp))
  -- the form on this field
  have h5 (y : ℝ) (D : ℝ →L[ℝ] ℝ)
      (hD : D = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun h => (φ.symm y)⁻¹ * h) (φ.symm y)) :
      (1 + 2 * |kink.symm y|)⁻¹ = D 1 := by
    have h8 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun h => (φ.symm y)⁻¹ * h) (φ.symm y) :=
      (contMDiff_mul_left (I := 𝓘(ℝ, ℝ)) (n := 1)).mdifferentiable one_ne_zero _
    have h9 : HasFDerivAt (fun t => kink (-kink.symm y + kink.symm t)) D (φ (φ.symm y)) :=
      hD ▸ HasFDerivWithinAt.hasFDerivAt h8.hasMFDerivAt.2 (Filter.univ_mem' fun p => ⟨p, rfl⟩)
    rw [φ.apply_symm_apply] at h9
    have h10 := (kink.toOpenPartialHomeomorph.hasDerivAt_symm (a := y) (Set.mem_univ y)
      (by positivity) (hasDerivAt_kink _)).const_add (-kink.symm y)
    have h11 := (hasDerivAt_kink (-kink.symm y + kink.symm y)).comp y h10
    refine HasDerivAt.unique ?_ h9.hasDerivAt
    simpa [Function.comp_def] using h11
  have h6 : Differentiable ℝ fun y => (1 + 2 * |kink.symm y|)⁻¹ := fun y =>
    (((h.mdifferentiable (by simp)).comp h4 y).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => h5 t _ rfl)).differentiableAt
  have h7 : Differentiable ℝ fun x : ℝ => (1 + 2 * |x|)⁻¹ := by
    simpa [Function.comp_def] using h6.comp (contDiff_kink.differentiable one_ne_zero)
  have h8 : Differentiable ℝ fun x : ℝ => ((1 + 2 * |x|)⁻¹⁻¹ - 1) / 2 :=
    ((h7.inv fun x => by positivity).sub_const 1).div_const 2
  exact not_differentiableAt_abs_zero (by simpa using h8 0)

end FurtherTheory
