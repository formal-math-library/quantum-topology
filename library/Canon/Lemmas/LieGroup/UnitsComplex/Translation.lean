import Canon.Lemmas.LieGroup.UnitsComplex.Abelian
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Translations and three smooth functions on `ℂˣ`

The group `ℂˣ` of nonzero complex numbers is a real Lie group, an open subset of `ℂ`, with
tangent space `ℂ` at every point. This file computes the derivatives of its translations, of the
composite of a smooth function with a translation, and of the functions `z ↦ log |z|`,
`z ↦ Re z` and `z ↦ Im z`.
-/

open scoped Manifold ContDiff LieGroup

noncomputable section

namespace LieGroup.UnitsComplex

/-- A map into a normed space that factors through the inclusion `ℂˣ → ℂ` has the derivative of
the factor. -/
theorem mfderiv_comp_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : ℂ → E)
    (z : ℂˣ) (hG : DifferentiableAt ℝ G (z : ℂ)) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun a : ℂˣ => G (a : ℂ)) z = fderiv ℝ G (z : ℂ) :=
  (hasMFDerivAt_comp_val z hG.hasFDerivAt).mfderiv

/-- A self-map of `ℂˣ` that is the restriction of a differentiable self-map of `ℂ` has the
derivative of that map. -/
theorem mfderiv_of_val_eq (f : ℂˣ → ℂˣ) (F : ℂ → ℂ) (h : ∀ a : ℂˣ, ((f a : ℂˣ) : ℂ) = F (a : ℂ))
    (z : ℂˣ) (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (hF : DifferentiableAt ℝ F (z : ℂ)) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z = fderiv ℝ F (z : ℂ) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Units.val : ℂˣ → ℂ) (f z) :=
    (Units.contMDiff_val (𝕜 := ℝ) (n := 1) (f z)).mdifferentiableAt one_ne_zero
  have h1 := mfderiv_comp z hd hf
  rw [mfderiv_val] at h1
  have h2 : (Units.val : ℂˣ → ℂ) ∘ f = fun a : ℂˣ => F (a : ℂ) := funext h
  rw [h2, mfderiv_comp_val F z hF] at h1
  exact h1.symm

/-- The derivative of the right translation by `x`, at any point, is `w ↦ w x`. -/
theorem mfderiv_mul_right (x z : ℂˣ) (w : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun a : ℂˣ => a * x) z w = w * (x : ℂ) := by
  have hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun a : ℂˣ => a * x) z :=
    ((contMDiff_mul_right (I := 𝓘(ℝ, ℂ)) (n := 1) (a := x)) z).mdifferentiableAt one_ne_zero
  have hF : HasFDerivAt (fun c : ℂ => c * (x : ℂ)) ((x : ℂ) • ContinuousLinearMap.id ℝ ℂ)
      (z : ℂ) := (hasFDerivAt_id (𝕜 := ℝ) (z : ℂ)).mul_const (x : ℂ)
  have hw : fderiv ℝ (fun c : ℂ => c * (x : ℂ)) (z : ℂ) w = w * (x : ℂ) := by
    rw [hF.fderiv]
    simp [mul_comm]
  rw [mfderiv_of_val_eq (fun a : ℂˣ => a * x) (fun c : ℂ => c * (x : ℂ)) (fun a => by simp) z hf
    hF.differentiableAt]
  exact hw

/-- The derivative of the left translation by `x`, at any point, is `w ↦ x w`. -/
theorem mfderiv_mul_left (x z : ℂˣ) (w : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun a : ℂˣ => x * a) z w = (x : ℂ) * w := by
  have hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun a : ℂˣ => x * a) z :=
    ((contMDiff_mul_left (I := 𝓘(ℝ, ℂ)) (n := 1) (a := x)) z).mdifferentiableAt one_ne_zero
  have hF : HasFDerivAt (fun c : ℂ => (x : ℂ) * c) ((x : ℂ) • ContinuousLinearMap.id ℝ ℂ)
      (z : ℂ) := (hasFDerivAt_id (𝕜 := ℝ) (z : ℂ)).const_mul (x : ℂ)
  have hw : fderiv ℝ (fun c : ℂ => (x : ℂ) * c) (z : ℂ) w = (x : ℂ) * w := by
    rw [hF.fderiv]
    simp
  rw [mfderiv_of_val_eq (fun a : ℂˣ => x * a) (fun c : ℂ => (x : ℂ) * c) (fun a => by simp) z hf
    hF.differentiableAt]
  exact hw

/-- The derivative at the identity of the right translation by `z` is `v ↦ v z`. -/
theorem mfderiv_mul_right_one (z : ℂˣ) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun a : ℂˣ => a * z) 1 v = v * (z : ℂ) :=
  mfderiv_mul_right z 1 v

/-- The chain rule for a smooth function composed with a left translation. -/
theorem mfderiv_comp_smoothLeftMul (φ : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯) (x z : ℂˣ) (w : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (φ.comp (𝑳 𝓘(ℝ, ℂ) x)) z w =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ (x * z) ((x : ℂ) * w) := by
  have hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun a : ℂˣ => x * a) z :=
    ((contMDiff_mul_left (I := 𝓘(ℝ, ℂ)) (n := 1) (a := x)) z).mdifferentiableAt one_ne_zero
  have hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ (x * z) :=
    (φ.contMDiff (x * z)).mdifferentiableAt (by simp)
  have h : (⇑(φ.comp (𝑳 𝓘(ℝ, ℂ) x)) : ℂˣ → ℝ) = φ ∘ fun a : ℂˣ => x * a := rfl
  rw [h, mfderiv_comp z hφ hf]
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ (x * z)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun a : ℂˣ => x * a) z w) = _
  rw [mfderiv_mul_left]

/-- The chain rule for a smooth function composed with a right translation. -/
theorem mfderiv_comp_smoothRightMul (φ : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯) (x z : ℂˣ) (w : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (φ.comp (𝑹 𝓘(ℝ, ℂ) x)) z w =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ (z * x) (w * (x : ℂ)) := by
  have hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun a : ℂˣ => a * x) z :=
    ((contMDiff_mul_right (I := 𝓘(ℝ, ℂ)) (n := 1) (a := x)) z).mdifferentiableAt one_ne_zero
  have hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ (z * x) :=
    (φ.contMDiff (z * x)).mdifferentiableAt (by simp)
  have h : (⇑(φ.comp (𝑹 𝓘(ℝ, ℂ) x)) : ℂˣ → ℝ) = φ ∘ fun a : ℂˣ => a * x := rfl
  rw [h, mfderiv_comp z hφ hf]
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ (z * x)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun a : ℂˣ => a * x) z w) = _
  rw [mfderiv_mul_right]

/-- On `ℂ`, `log |c|` is half the logarithm of `(Re c)² + (Im c)²`. -/
theorem log_norm_eq (c : ℂ) : Real.log ‖c‖ = Real.log (c.re * c.re + c.im * c.im) / 2 := by
  rw [Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg c), Complex.normSq_apply]

/-- The derivative of `c ↦ log |c|` at a nonzero complex number `z`, in coordinates. -/
theorem hasFDerivAt_log_norm {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun c : ℂ => Real.log ‖c‖)
      ((2 : ℝ)⁻¹ • (z.re * z.re + z.im * z.im)⁻¹ •
        (z.re • Complex.reCLM + z.re • Complex.reCLM +
          (z.im • Complex.imCLM + z.im • Complex.imCLM))) z := by
  have hne : z.re * z.re + z.im * z.im ≠ 0 := by
    rw [← Complex.normSq_apply]
    exact (Complex.normSq_pos.2 hz).ne'
  have hre : HasFDerivAt (fun c : ℂ => c.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun c : ℂ => c.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have h := (((hre.mul hre).add (him.mul him)).log hne).const_mul (2 : ℝ)⁻¹
  have hfun : (fun c : ℂ => Real.log ‖c‖) =
      fun c : ℂ => (2 : ℝ)⁻¹ * Real.log (c.re * c.re + c.im * c.im) := by
    funext c
    rw [log_norm_eq, div_eq_inv_mul]
  rw [hfun]
  exact h

/-- The derivative of `c ↦ log |c|` at a nonzero `z`, evaluated: `w ↦ Re (w / z)`. -/
theorem fderiv_log_norm_apply {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    fderiv ℝ (fun c : ℂ => Real.log ‖c‖) z w = (w / z).re := by
  have hne : z.re * z.re + z.im * z.im ≠ 0 := by
    rw [← Complex.normSq_apply]
    exact (Complex.normSq_pos.2 hz).ne'
  rw [(hasFDerivAt_log_norm hz).fderiv, Complex.div_re, Complex.normSq_apply]
  simp only [smul_apply, add_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  field_simp
  ring

/-- The function `z ↦ log |z|` is smooth on `ℂˣ`. -/
theorem contMDiff_log_norm :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun z : ℂˣ => Real.log ‖(z : ℂ)‖) := by
  intro z
  have hne : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im ≠ 0 := by
    rw [← Complex.normSq_apply]
    exact (Complex.normSq_pos.2 z.ne_zero).ne'
  have hG : ContDiffAt ℝ ∞ (fun c : ℂ => Real.log ‖c‖) (z : ℂ) := by
    have hfun : (fun c : ℂ => Real.log ‖c‖) =
        fun c : ℂ => Real.log (c.re * c.re + c.im * c.im) / 2 := funext log_norm_eq
    rw [hfun]
    have hre : ContDiffAt ℝ ∞ (fun c : ℂ => c.re) (z : ℂ) := Complex.reCLM.contDiff.contDiffAt
    have him : ContDiffAt ℝ ∞ (fun c : ℂ => c.im) (z : ℂ) := Complex.imCLM.contDiff.contDiffAt
    exact (((hre.mul hre).add (him.mul him)).log hne).div_const 2
  exact hG.contMDiffAt.comp z (Units.contMDiff_val (𝕜 := ℝ) z)

/-- The smooth function `z ↦ log |z|` on `ℂˣ`. -/
def logNorm : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯ :=
  ⟨fun z => Real.log ‖(z : ℂ)‖, contMDiff_log_norm⟩

/-- The value of `logNorm` at `z` is `Real.log ‖z‖`. -/
theorem logNorm_apply (z : ℂˣ) : logNorm z = Real.log ‖(z : ℂ)‖ := rfl

/-- The derivative of `z ↦ log |z|` at `z` is `w ↦ Re (w / z)`. -/
theorem mfderiv_logNorm (z : ℂˣ) (w : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) logNorm z w = (w / (z : ℂ)).re := by
  have h : (⇑logNorm : ℂˣ → ℝ) = fun a : ℂˣ => (fun c : ℂ => Real.log ‖c‖) (a : ℂ) := rfl
  rw [h, mfderiv_comp_val _ z (hasFDerivAt_log_norm z.ne_zero).differentiableAt]
  exact fderiv_log_norm_apply z.ne_zero w

/-- The smooth function `z ↦ Re z` on `ℂˣ`. -/
def reVal : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯ :=
  ⟨fun z => (z : ℂ).re, fun z =>
    Complex.reCLM.contDiff.contDiffAt.contMDiffAt.comp z (Units.contMDiff_val (𝕜 := ℝ) z)⟩

/-- The value of `reVal` at `z` is the real part of `z`. -/
theorem reVal_apply (z : ℂˣ) : reVal z = (z : ℂ).re := rfl

/-- The derivative of `reVal` at `z` sends a tangent vector `w` to its real part. -/
theorem mfderiv_reVal (z : ℂˣ) (w : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) reVal z w = w.re := by
  have h : (⇑reVal : ℂˣ → ℝ) = fun a : ℂˣ => Complex.reCLM (a : ℂ) := rfl
  rw [h, mfderiv_comp_val _ z Complex.reCLM.differentiableAt, ContinuousLinearMap.fderiv]
  rfl

/-- The smooth function `z ↦ Im z` on `ℂˣ`. -/
def imVal : C^∞⟮𝓘(ℝ, ℂ), ℂˣ; ℝ⟯ :=
  ⟨fun z => (z : ℂ).im, fun z =>
    Complex.imCLM.contDiff.contDiffAt.contMDiffAt.comp z (Units.contMDiff_val (𝕜 := ℝ) z)⟩

/-- The value of `imVal` at `z` is the imaginary part of `z`. -/
theorem imVal_apply (z : ℂˣ) : imVal z = (z : ℂ).im := rfl

/-- The derivative of `imVal` at `z` sends a tangent vector `w` to its imaginary part. -/
theorem mfderiv_imVal (z : ℂˣ) (w : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) imVal z w = w.im := by
  have h : (⇑imVal : ℂˣ → ℝ) = fun a : ℂˣ => Complex.imCLM (a : ℂ) := rfl
  rw [h, mfderiv_comp_val _ z Complex.imCLM.differentiableAt, ContinuousLinearMap.fderiv]
  rfl

end LieGroup.UnitsComplex
