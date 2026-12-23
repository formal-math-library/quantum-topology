import Canon.Lemmas.Manifold.Morse
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Critical points of functions on the line

The critical points, the Hessian and its kernel of a function of one variable are given by the first
and the second derivative.  The third derivative is that along any parametrised line.
-/

open scoped Manifold

namespace Published2.Morse

/-- A critical point of a function of one variable. -/
theorem isCriticalPoint_real_iff {f : ℝ → ℝ} {x : ℝ} :
    Manifold.IsCriticalPoint 𝓘(ℝ, ℝ) f x ↔ DifferentiableAt ℝ f x ∧ deriv f x = 0 := by
  rw [Manifold.isCriticalPoint_iff_fderiv]
  refine and_congr_right fun _ => ⟨fun h => by simp [← fderiv_apply_one_eq_deriv, h], fun h => ?_⟩
  exact ContinuousLinearMap.ext_ring (by simp [h])

/-- The Hessian of a function of one variable. -/
theorem chartHessian_real (f : ℝ → ℝ) (x u v : ℝ) :
    Manifold.chartHessianB 𝓘(ℝ, ℝ) f x u v = u * v * deriv (deriv f) x := by
  have h1 : fderiv ℝ f = ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) ∘ deriv f := by
    ext x
    simp
  rw [Manifold.chartHessian_eq_fderiv_fderiv, h1, ContinuousLinearEquiv.comp_fderiv]
  simp [fderiv_eq_smul_deriv, mul_comm, mul_left_comm]

/-- The Hessian of a function of one variable has the kernel `0` or the line. -/
theorem ker_chartHessian_real_eq_span_iff (f : ℝ → ℝ) (x : ℝ) {v : ℝ} (hv : v ≠ 0) :
    LinearMap.ker (Manifold.chartHessianB 𝓘(ℝ, ℝ) f x : ℝ →ₗ[ℝ] ℝ →L[ℝ] ℝ) = ℝ ∙ v ↔
      deriv (deriv f) x = 0 := by
  rw [(Submodule.span_singleton_eq_top_iff ℝ v).2 fun r => ⟨r / v, by simp [hv]⟩,
    LinearMap.ker_eq_top]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := DFunLike.congr_fun (DFunLike.congr_fun h 1) 1
    simpa using (chartHessian_real f x 1 1).symm.trans this
  · ext
    exact (chartHessian_real f x 1 1).trans (by simp [h])

/-- A non-degenerate critical point of a function of one variable. -/
theorem isNondegenerateCriticalPointB_real_iff {f : ℝ → ℝ} {x : ℝ} :
    Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ) f x ↔
      DifferentiableAt ℝ f x ∧ deriv f x = 0 ∧ deriv (deriv f) x ≠ 0 := by
  rw [Manifold.isNondegenerateCriticalPoint_iff_of_boundaryless, isCriticalPoint_real_iff,
    and_assoc]
  simp only [chartHessian_real]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => ?_, fun h u hu => ⟨1, by simp [hu, h]⟩⟩
  obtain ⟨v, hv⟩ := h 1 one_ne_zero
  exact right_ne_zero_of_mul hv

/-- The third derivative of a function of one variable along `r ↦ x + r v`. -/
theorem iteratedDeriv_three_line {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x v : ℝ) :
    iteratedDeriv 3 (fun r : ℝ => f (x + r • v)) 0 = v ^ 3 * iteratedDeriv 3 f x := by
  have h1 := iteratedDeriv_comp_const_smul (n := 3) (f := fun r => f (x + r))
    (hf.comp (by fun_prop)) v
  have h2 := congrFun (iteratedDeriv_comp_const_add 3 f x) 0
  simp only [smul_eq_mul] at h1
  simp only [smul_eq_mul, mul_comm _ v, h1, mul_zero, h2, add_zero]

end Published2.Morse
