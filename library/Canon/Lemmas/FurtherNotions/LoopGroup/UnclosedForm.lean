/-
A nondegenerate two-form that is not closed.
-/
import Canon.Lemmas.FurtherNotions.LoopGroup.ModelSpaceForms
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A nondegenerate two-form that is not closed

On a space of four dimensions a multiple of the symplectic form by a positive function is
nondegenerate, but it is closed only if the function is constant.

## Main definitions

* `FurtherNotions.unclosedForm`: the multiple by the exponential of a coordinate.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

/-- Two copies of the plane. -/
abbrev FourSpace : Type := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)

/-- The first coordinate. -/
def firstCoordinate : FourSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)

/-- The symplectic form of four-space times the exponential of the first coordinate. -/
def unclosedForm (x : FourSpace) : TangentSpace 𝓘(ℝ, FourSpace) x [⋀^Fin 2]→L[ℝ] ℝ :=
  show FourSpace [⋀^Fin 2]→L[ℝ] ℝ from
    Real.exp (firstCoordinate x) • pairForm (EuclideanSpace ℝ (Fin 2))

/-- The form is smooth. -/
theorem isSmoothForm_unclosedForm : Manifold.IsSmoothForm 𝓘(ℝ, FourSpace) unclosedForm :=
  (Manifold.isSmoothForm_self_iff _).2
    ((Real.contDiff_exp.comp firstCoordinate.contDiff).smul contDiff_const :
      ContDiff ℝ ∞ fun x : FourSpace =>
        Real.exp (firstCoordinate x) • pairForm (EuclideanSpace ℝ (Fin 2)))

/-- The form is nondegenerate. -/
theorem eq_zero_of_unclosedForm (x v : FourSpace) (h : ∀ w, unclosedForm x ![v, w] = 0) : v = 0 :=
  eq_zero_of_pairForm _ v fun w => (smul_eq_zero.1 (h w)).resolve_left (Real.exp_ne_zero _)

/-- The form is not closed. -/
theorem extDeriv_unclosedForm_ne_zero : Manifold.extDeriv 𝓘(ℝ, FourSpace) unclosedForm ≠ 0 :=
  fun h => by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i 1
  let η : FourSpace → FourSpace [⋀^Fin 2]→L[ℝ] ℝ := fun x =>
    Real.exp (firstCoordinate x) • pairForm (EuclideanSpace ℝ (Fin 2))
  have hexp :
      HasFDerivAt (fun x : FourSpace => Real.exp (firstCoordinate x)) firstCoordinate 0 := by
    have h := (Real.hasDerivAt_exp _).comp_hasFDerivAt (0 : FourSpace) firstCoordinate.hasFDerivAt
    rwa [map_zero, Real.exp_zero, one_smul] at h
  have hd (w : Fin 2 → FourSpace) (u : FourSpace) : fderiv ℝ (fun x => η x w) 0 u =
      firstCoordinate u * pairForm (EuclideanSpace ℝ (Fin 2)) w :=
    congrArg (fun l : FourSpace →L[ℝ] ℝ => l u) (hexp.mul_const _).fderiv |>.trans (mul_comm _ _)
  have h0 : extDeriv η 0 = 0 := congrFun ((Manifold.extDeriv_self η).symm.trans h) 0
  have hη : DifferentiableAt ℝ η 0 := (hexp.smul_const _).differentiableAt
  have h1 := extDeriv_apply hη ![(e 0, 0), (e 1, 0), (0, e 1)]
  rw [h0, Fin.sum_univ_three] at h1
  simp only [hd] at h1
  have hr : Fin.removeNth 0 ![(e 0, 0), (e 1, 0), (0, e 1)] = ![(e 1, 0), (0, e 1)] := rfl
  simp [hr, firstCoordinate, pairForm_apply, e] at h1

end FurtherNotions
