/-
Regular values of the norm and of its square.
-/
import Canon.Geometry.Manifold.Transversality
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The norm and its square

Every non-zero number is a regular value of the norm of a real inner product space and of its
square.
-/

open scoped Manifold

namespace Published2.RegularDomain

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Every non-zero number is a regular value of the square of the norm. -/
theorem isRegularValue_norm_sq {b : ℝ} (hb : b ≠ 0) :
    Manifold.IsRegularValue 𝓘(ℝ, V) 𝓘(ℝ, ℝ) (fun x : V => ‖x‖ ^ 2) b := fun v hv => by
  refine ⟨((contDiff_norm_sq ℝ (n := 1)).differentiable (by simp) v).mdifferentiableAt, ?_⟩
  have hd : ∀ w, fderiv ℝ (fun x : V => ‖x‖ ^ 2) v w = 2 * inner ℝ v w := fun w => by
    rw [fderiv_norm_sq_apply]
    change (2 • innerSL ℝ v) w = _
    simp
  have hs : Function.Surjective (fderiv ℝ (fun x : V => ‖x‖ ^ 2) v) := fun t => by
    refine ⟨(t / (2 * b)) • v, ?_⟩
    rw [hd, real_inner_smul_right, real_inner_self_eq_norm_sq, show ‖v‖ ^ 2 = b from hv]
    field_simp
  rwa [mfderiv_eq_fderiv]

/-- Every non-zero number is a regular value of the norm. -/
theorem isRegularValue_norm {b : ℝ} (hb : b ≠ 0) :
    Manifold.IsRegularValue 𝓘(ℝ, V) 𝓘(ℝ, ℝ) (fun x : V => ‖x‖) b := fun v hv => by
  have hv' : ‖v‖ = b := hv
  have hd : DifferentiableAt ℝ (fun x : V => ‖x‖) v :=
    (contDiffAt_norm (n := 1) ℝ (norm_ne_zero_iff.1 (hv'.trans_ne hb))).differentiableAt (by simp)
  refine ⟨hd.mdifferentiableAt, ?_⟩
  have hs : Function.Surjective (fderiv ℝ (fun x : V => ‖x‖) v) := fun t => by
    refine ⟨(t / b) • v, ?_⟩
    rw [map_smul, hd.fderiv_norm_self, hv', smul_eq_mul, div_mul_cancel₀ t hb]
  rwa [mfderiv_eq_fderiv]

end Published2.RegularDomain
