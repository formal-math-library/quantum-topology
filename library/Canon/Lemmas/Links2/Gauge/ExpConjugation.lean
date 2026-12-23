/-
The derivative of the exponential of a function with values in a Banach algebra.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The derivative of the exponential and conjugation

In a real Banach algebra the exponential is smooth.  Its derivative at `Y` sends the bracket
`Y a - a Y` to `exp Y a - a exp Y`, since the exponential is compatible with conjugation.  On a
manifold the derivative of `exp (t f)` is given by the chain rule; at `t = 0` it grows like `t df`.
-/

open scoped Manifold ContDiff
open NormedSpace

namespace Published2

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- The exponential of a real Banach algebra is smooth. -/
theorem contDiff_exp_algebra : ContDiff ℝ ∞ (exp : 𝔸 → 𝔸) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  exact contDiff_iff_contDiffAt.2 fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt

/-- The derivative of the exponential at `Y` sends the bracket of `Y` and `a` to the bracket of
`exp Y` and `a`. -/
theorem fderiv_exp_mul_sub_mul (Y a : 𝔸) :
    fderiv ℝ exp Y (Y * a - a * Y) = exp Y * a - a * exp Y := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have hconj : ∀ Z : 𝔸,
      HasDerivAt (fun s : ℝ => exp (s • -a) * Z * exp (s • a)) (Z * a - a * Z) 0 := by
    intro Z
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-a) 0
    have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) a 0
    have h3 := (h1.mul_const Z).mul h2
    refine h3.congr_deriv ?_
    simp only [zero_smul, exp_zero, one_mul, mul_one]
    noncomm_ring
  have hd : HasFDerivAt (exp : 𝔸 → 𝔸) (fderiv ℝ exp Y) Y :=
    (contDiff_exp_algebra.differentiable (by simp) Y).hasFDerivAt
  have h0 : exp ((0 : ℝ) • -a) * Y * exp ((0 : ℝ) • a) = Y := by simp
  have h4 := (h0.symm ▸ hd : HasFDerivAt (exp : 𝔸 → 𝔸) (fderiv ℝ exp Y)
    (exp ((0 : ℝ) • -a) * Y * exp ((0 : ℝ) • a))).comp_hasDerivAt 0 (hconj Y)
  have h5 : (fun s : ℝ => exp (exp (s • -a) * Y * exp (s • a))) =
      fun s : ℝ => exp (s • -a) * exp Y * exp (s • a) := by
    funext s
    have hu : exp (s • -a) * exp (s • a) = 1 := by
      rw [smul_neg, ← exp_add_of_commute (Commute.refl (s • a)).neg_left, neg_add_cancel, exp_zero]
    have hu' : exp (s • a) * exp (s • -a) = 1 := by
      rw [smul_neg, ← exp_add_of_commute (Commute.refl (s • a)).neg_right, add_neg_cancel, exp_zero]
    exact exp_units_conj (⟨exp (s • -a), exp (s • a), hu, hu'⟩ : 𝔸ˣ) Y
  exact h4.unique ((hconj (exp Y)).congr_of_eventuallyEq (.of_forall fun s => congrFun h5 s))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The derivative of `exp (t f)`. -/
theorem mvfderiv_exp_smul_apply {f : M → 𝔸} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, 𝔸) f x) (t : ℝ)
    (v : TangentSpace I x) :
    mvfderiv I (fun y => exp (t • f y)) x v = fderiv ℝ exp (t • f x) (t • mvfderiv I f x v) := by
  have h1 : HasFDerivAt (fun Y : 𝔸 => exp (t • Y))
      (fderiv ℝ exp (t • f x) ∘L (t • ContinuousLinearMap.id ℝ 𝔸)) (f x) :=
    (contDiff_exp_algebra.differentiable (by simp) (t • f x)).hasFDerivAt.comp (f x)
      (t • ContinuousLinearMap.id ℝ 𝔸).hasFDerivAt
  have h2 := h1.hasMFDerivAt.comp x hf.hasMFDerivAt
  have h3 : mfderiv I 𝓘(ℝ, 𝔸) (fun y => exp (t • f y)) x = _ := h2.mfderiv
  show NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ, 𝔸) (fun y => exp (t • f y)) x v) = _
  rw [h3]
  rfl

/-- To first order in `t` the derivative of the exponential at `t X` sends `t Y` to `t Y`. -/
theorem hasDerivAt_fderiv_exp_smul (X Y : 𝔸) :
    HasDerivAt (fun t : ℝ => fderiv ℝ exp (t • X) (t • Y)) Y 0 := by
  have hs : ∀ Z : 𝔸, HasDerivAt (fun t : ℝ => t • Z) Z 0 := fun Z => by
    have h := (hasDerivAt_id' (0 : ℝ)).smul_const Z
    rwa [one_smul] at h
  have h1 : ContDiff ℝ 1 (fderiv ℝ (exp : 𝔸 → 𝔸)) :=
    contDiff_exp_algebra.fderiv_right (m := 1) (by norm_cast)
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ (exp : 𝔸 → 𝔸) (t • X))
      (fderiv ℝ (fderiv ℝ (exp : 𝔸 → 𝔸)) ((0 : ℝ) • X) X) 0 :=
    (h1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 (hs X)
  refine (h2.clm_apply (hs Y)).congr_deriv ?_
  rw [zero_smul, zero_smul, map_zero, zero_add, (hasFDerivAt_exp_zero (𝕂 := ℝ)).fderiv]
  rfl

end Published2
