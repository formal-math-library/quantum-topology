/-
Solutions of linear equations that depend holomorphically on a parameter.
-/
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Linear equations with parameters

If an injective linear map and a vector in its range depend holomorphically on a parameter, so does
the preimage of the vector.

## Main result

* `LaszloRigidity.differentiableAt_of_apply_eq`
-/

open Filter Function Topology

noncomputable section

namespace LaszloRigidity

variable {D V W : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup V]
  [NormedSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [FiniteDimensional ℂ W]

/-- **The solution of a linear equation is holomorphic** in the parameter. -/
theorem differentiableAt_of_apply_eq {A : D → V →L[ℂ] W} {Y : D → W} {w : D → V} {a : D}
    (hA : DifferentiableAt ℂ A a) (hi : Injective (A a)) (hY : DifferentiableAt ℂ Y a)
    (hw : ∀ᶠ b in 𝓝 a, A b (w b) = Y b) : DifferentiableAt ℂ w a := by
  have := FiniteDimensional.complete ℂ V
  obtain ⟨P, hP⟩ := (A a).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  set P' : W →L[ℂ] V := P.toContinuousLinearMap
  have hB : DifferentiableAt ℂ (fun b => P'.comp (A b)) a :=
    (differentiableAt_const P').clm_comp hA
  have h1 : IsUnit (P'.comp (A a)) := by
    rw [show P'.comp (A a) = 1 from ContinuousLinearMap.ext fun v => LinearMap.congr_fun hP v]
    exact isUnit_one
  have hI : DifferentiableAt ℂ (fun b => Ring.inverse (P'.comp (A b))) a :=
    DifferentiableAt.comp a (g := Ring.inverse) (differentiableAt_inverse h1) hB
  refine (hI.clm_apply (P'.differentiableAt.comp a hY)).congr_of_eventuallyEq ?_
  have hu : ∀ᶠ b in 𝓝 a, IsUnit (P'.comp (A b)) :=
    hB.continuousAt.eventually (Units.isOpen.mem_nhds h1)
  filter_upwards [hw, hu] with b hb hb'
  have h2 := DFunLike.congr_fun (Ring.inverse_mul_cancel _ hb') (w b)
  rw [Function.comp_apply, ← hb]
  exact h2.symm

end LaszloRigidity

end
