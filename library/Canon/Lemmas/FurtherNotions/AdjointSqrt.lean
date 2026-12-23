import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Square roots of `f† ∘ f` for linear maps

For a linear map `f` between finite-dimensional complex inner product spaces the operator `f† ∘ f` is
positive, so it is the square of a self-adjoint operator.

* `FurtherNotions.exists_adjoint_eq_self_and_adjoint_comp_self_eq`.
-/

namespace FurtherNotions

/-- For a linear map `f` of finite-dimensional complex inner product spaces, `f† ∘ f` is the square
of a self-adjoint operator. -/
theorem exists_adjoint_eq_self_and_adjoint_comp_self_eq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (f : E →ₗ[ℂ] F) :
    ∃ g : E →ₗ[ℂ] E, LinearMap.adjoint g = g ∧ LinearMap.adjoint f ∘ₗ f = g ∘ₗ g := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  let F' : E →L[ℂ] F := LinearMap.toContinuousLinearMap f
  let A : E →L[ℂ] E := ContinuousLinearMap.adjoint F' ∘L F'
  have h0 : (0 : E →L[ℂ] E) ≤ A :=
    (ContinuousLinearMap.nonneg_iff_isPositive _).2
      (ContinuousLinearMap.isPositive_adjoint_comp_self F')
  refine ⟨(CFC.sqrt A : E →L[ℂ] E), ?_, ?_⟩
  · rw [LinearMap.adjoint_eq_toCLM_adjoint]
    exact congrArg (fun c : E →L[ℂ] E => (c : E →ₗ[ℂ] E))
      (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq
  · rw [LinearMap.adjoint_eq_toCLM_adjoint]
    exact congrArg (fun c : E →L[ℂ] E => (c : E →ₗ[ℂ] E)) (CFC.sqrt_mul_sqrt_self A h0).symm

end FurtherNotions
