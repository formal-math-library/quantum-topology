import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Derivatives of the slices of a smooth function

For a smooth function of two variables, the iterated derivatives in the second variable are
continuous functions of both.

## Main results

* `Published2.ManifoldSpace.continuous_iteratedFDeriv_slice`: the iterated derivatives of the slices
  are jointly continuous.
-/

open scoped ContDiff

namespace Published2.ManifoldSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivatives of the slices of a smooth function of two variables are continuous functions
of both variables. -/
theorem continuous_iteratedFDeriv_slice {B G : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : B × V → G} (hF : ContDiff ℝ ∞ F) (k : ℕ) :
    Continuous fun z : B × V => iteratedFDeriv ℝ k (fun y => F (z.1, y)) z.2 := by
  have h : ∀ z : B × V, iteratedFDeriv ℝ k (fun y => F (z.1, y)) z.2 =
      (iteratedFDeriv ℝ k F z).compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ B V := by
    intro z
    have hs : (fun y => F (z.1, y)) =
        (fun w => F (w + (z.1, 0))) ∘ ContinuousLinearMap.inr ℝ B V := by
      ext y
      simp
    have hF' : ContDiff ℝ ∞ fun w => F (w + (z.1, 0)) := hF.comp (contDiff_id.add contDiff_const)
    rw [hs, ContinuousLinearMap.iteratedFDeriv_comp_right _ hF' _ (mod_cast le_top),
      iteratedFDeriv_comp_add_right]
    simp
  simp_rw [h]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL
    fun _ : Fin k => ContinuousLinearMap.inr ℝ B V).continuous.comp
      (hF.continuous_iteratedFDeriv (mod_cast le_top))

end Published2.ManifoldSpace
