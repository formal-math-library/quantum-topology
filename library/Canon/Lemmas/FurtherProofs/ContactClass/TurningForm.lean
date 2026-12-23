/-
The one-form that measures how a complex function turns.
-/
import Canon.Lemmas.GaugeAnalysis.ContactExistence.Perturbation

/-!
# The turning form of a complex function

A smooth complex function `F` on a three-manifold has the one-form `Im (conj F dF)`, which is
`‖F‖ ^ 2 dθ` where `F` has the argument `θ`.  Its contact volume is zero.

## Main definitions

* `ContactClass.turningForm F`: the form `Im (conj F dF)`.

## Main results

* `ContactClass.turningForm_apply`, `ContactClass.extDeriv_turningForm_apply`: its values and those
  of its exterior derivative.
* `ContactClass.contactVolume_turningForm`: the form has no contact volume.
* `ContactClass.crossTerm_turningForm_apply`: the cross term with another form on a frame.
-/

open Set Filter Module GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff Topology ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M]

/-- The differential of a complex function on a tangent vector. -/
def dC (F : M → ℂ) (x : M) (a : TangentSpace (𝓡 3) x) : ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F x a

variable [IsManifold (𝓡 3) ∞ M]

/-- The one-form `Im (conj F dF)` of a complex function: it is `‖F‖ ^ 2 dθ` where `F` has the
argument `θ`. -/
def turningForm (F : M → ℂ) : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  (fun x => (F x).re • Manifold.differential (𝓡 3) (fun y => (F y).im) x) +
    fun x => (-(F x).im) • Manifold.differential (𝓡 3) (fun y => (F y).re) x

variable {F : M → ℂ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F)
include hF

omit [IsManifold (𝓡 3) ∞ M] in
/-- The real part of a smooth function is smooth. -/
theorem contMDiff_re : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F y).re :=
  Complex.reCLM.contMDiff.comp hF

omit [IsManifold (𝓡 3) ∞ M] in
/-- The imaginary part of a smooth function is smooth. -/
theorem contMDiff_im : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F y).im :=
  Complex.imCLM.contMDiff.comp hF

/-- The differential of the real part. -/
theorem differential_re_apply (x : M) (a : TangentSpace (𝓡 3) x) :
    Manifold.differential (𝓡 3) (fun y => (F y).re) x ![a] = (dC F x a).re := by
  rw [Manifold.differential_apply ((contMDiff_re hF).mdifferentiable (by simp) x)]
  have h := mfderiv_comp_apply (I := 𝓡 3) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℝ)) x
    (Complex.reCLM.differentiableAt (x := F x)).mdifferentiableAt
    (hF.mdifferentiable (by simp) x) a
  refine h.trans ?_
  rw [mfderiv_eq_fderiv, Complex.reCLM.fderiv]
  rfl

/-- The differential of the imaginary part. -/
theorem differential_im_apply (x : M) (a : TangentSpace (𝓡 3) x) :
    Manifold.differential (𝓡 3) (fun y => (F y).im) x ![a] = (dC F x a).im := by
  rw [Manifold.differential_apply ((contMDiff_im hF).mdifferentiable (by simp) x)]
  have h := mfderiv_comp_apply (I := 𝓡 3) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℝ)) x
    (Complex.imCLM.differentiableAt (x := F x)).mdifferentiableAt
    (hF.mdifferentiable (by simp) x) a
  refine h.trans ?_
  rw [mfderiv_eq_fderiv, Complex.imCLM.fderiv]
  rfl

/-- The turning form of a smooth function is smooth. -/
theorem isSmoothForm_turningForm : Manifold.IsSmoothForm (𝓡 3) (turningForm F) :=
  ((Manifold.isSmoothForm_differential (contMDiff_im hF)).fun_smul (contMDiff_re hF)).add
    ((Manifold.isSmoothForm_differential (contMDiff_re hF)).fun_smul (contMDiff_im hF).neg)

/-- The values of the turning form. -/
theorem turningForm_apply (x : M) (a : TangentSpace (𝓡 3) x) :
    turningForm F x ![a] = (conj (F x) * dC F x a).im := by
  simp only [turningForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, differential_re_apply hF, differential_im_apply hF,
    smul_eq_mul, Complex.mul_im, Complex.conj_re, Complex.conj_im]

/-- The values of the exterior derivative of the turning form. -/
theorem extDeriv_turningForm_apply (x : M) (a b : TangentSpace (𝓡 3) x) :
    Manifold.extDeriv (𝓡 3) (turningForm F) x ![a, b] =
      2 * (conj (dC F x a) * dC F x b).im := by
  have hre := Manifold.isSmoothForm_differential (contMDiff_re hF)
  have him := Manifold.isSmoothForm_differential (contMDiff_im hF)
  have hn : ∀ a : TangentSpace (𝓡 3) x,
      Manifold.differential (𝓡 3) (fun y => -(F y).im) x ![a] = -(dC F x a).im := fun a => by
    have h := mfderiv_neg (I := 𝓡 3) (f := fun y => (F y).im) (x := x)
    rw [Manifold.differential_apply ((contMDiff_im hF).neg.mdifferentiable (by simp) x),
      ← differential_im_apply hF, Manifold.differential_apply
        ((contMDiff_im hF).mdifferentiable (by simp) x)]
    exact congrArg (fun L : Space3 →L[ℝ] ℝ => L a) h
  have hdd : ∀ {f : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      Manifold.extDeriv (𝓡 3) (Manifold.differential (𝓡 3) f) = 0 := fun hf =>
    Manifold.extDeriv_extDeriv (Manifold.isSmoothForm_functionForm hf)
  rw [turningForm, Manifold.extDeriv_add (him.fun_smul (contMDiff_re hF))
    (hre.fun_smul (contMDiff_im hF).neg), Manifold.extDeriv_fun_smul (contMDiff_re hF) him,
    Manifold.extDeriv_fun_smul (contMDiff_im hF).neg hre, hdd (contMDiff_re hF),
    hdd (contMDiff_im hF)]
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, Pi.zero_apply, smul_zero,
    add_zero, Manifold.wedgeOne_apply_one,
    ContinuousLinearMap.mul_apply', hn, differential_re_apply hF, differential_im_apply hF,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The turning form has no contact volume. -/
theorem contactVolume_turningForm (x : M) (v : Fin 3 → TangentSpace (𝓡 3) x) :
    contactVolume (turningForm F) x v = 0 := by
  have hv : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
  rw [hv, contactVolume, Manifold.wedgeOne_apply_two]
  simp only [turningForm_apply hF, extDeriv_turningForm_apply hF, ContinuousLinearMap.mul_apply',
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The cross term of a form with a turning form, on a frame. -/
theorem crossTerm_turningForm_apply (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (x : M)
    (a b c : TangentSpace (𝓡 3) x) :
    crossTerm α (turningForm F) x ![a, b, c] =
      2 * (α x ![a] * (conj (dC F x b) * dC F x c).im - α x ![b] * (conj (dC F x a) * dC F x c).im +
        α x ![c] * (conj (dC F x a) * dC F x b).im) +
      ((conj (F x) * dC F x a).im * Manifold.extDeriv (𝓡 3) α x ![b, c] -
        (conj (F x) * dC F x b).im * Manifold.extDeriv (𝓡 3) α x ![a, c] +
        (conj (F x) * dC F x c).im * Manifold.extDeriv (𝓡 3) α x ![a, b]) := by
  simp only [crossTerm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    Manifold.wedgeOne_apply_two, turningForm_apply hF, extDeriv_turningForm_apply hF,
    ContinuousLinearMap.mul_apply']
  ring

end ContactClass
