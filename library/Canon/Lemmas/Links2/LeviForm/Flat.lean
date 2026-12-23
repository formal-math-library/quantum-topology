/-
The exterior derivative of the one-form `-du ∘ L` on a vector space.
-/
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Manifold.OneFormBracket
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The exterior derivative of `-du ∘ L`

For a constant endomorphism `L` of a normed space and a function `u` that is twice continuously
differentiable, `d (-du ∘ L) (v, w) = D²u (w, L v) - D²u (v, L w)`
(`Manifold.extDeriv_neg_fderiv_comp`).
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exterior derivative of the one-form `-du ∘ L`, for a constant endomorphism `L`, on a pair of
vectors. -/
theorem extDeriv_neg_fderiv_comp (L : E →L[ℝ] E) {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x)
    (v w : E) :
    Manifold.extDeriv 𝓘(ℝ, E) (M := E)
        (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) y) ℝ (0 : Fin 1)
          (-(mvfderiv 𝓘(ℝ, E) u y).comp (show TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y
            from L))) x ![v, w] =
      fderiv ℝ (fderiv ℝ u) x w (L v) - fderiv ℝ (fderiv ℝ u) x v (L w) := by
  let F : E → E [⋀^Fin 1]→L[ℝ] ℝ := fun y =>
    ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (-(mvfderiv 𝓘(ℝ, E) u y).comp L)
  have hF : ∀ y a : E, F y ![a] = -fderiv ℝ u y (L a) := fun y a =>
    congrArg (fun T : E →L[ℝ] ℝ => -T (L a)) mfderiv_eq_fderiv
  have h1 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun y => -(fderiv ℝ u y).comp L) x :=
    (h1.clm_comp (differentiableAt_const _)).neg
  have h3 : DifferentiableAt ℝ F x := by
    have h := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp x h2
    exact h.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ContinuousAlternatingMap.ext_fin_one fun a => hF y a)
  have h4 : ∀ a b : E, fderiv ℝ (fun y => F y ![a]) x b = -fderiv ℝ (fderiv ℝ u) x b (L a) := by
    intro a b
    rw [funext fun y => hF y a, fderiv_fun_neg, fderiv_clm_apply h1 (differentiableAt_const _)]
    simp
  refine (Manifold.extDeriv_oneForm_apply h3 v w).trans ?_
  rw [h4, h4]
  ring

end Manifold
