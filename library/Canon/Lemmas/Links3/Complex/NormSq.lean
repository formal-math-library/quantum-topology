/-
The two-forms `dd^c` of the square of the norm and of its logarithm.
-/
import Canon.Lemmas.Links3.Complex.ConjugateDerivative
import Canon.Published3.Complex.LeviForm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The two-forms of the norm

## Main results

* `Published3.ComplexForm.ddc_norm_sq`: `dd^c ‖z‖²` is four times the symplectic form.
* `Published3.ComplexForm.ddc_log_norm_sq`: `dd^c log ‖z‖²`.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Complex (I)

noncomputable section

namespace Published3.ComplexForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

attribute [local instance] InnerProductSpace.complexToReal

/-- The derivative of the square of the norm. -/
theorem fderiv_norm_sq_apply (z u : E) :
    fderiv ℝ (fun z : E => ‖z‖ ^ 2) z u = 2 * (⟪z, u⟫_ℂ).re := by
  rw [_root_.fderiv_norm_sq_apply]
  simp [real_inner_eq_re_inner ℂ]

/-- The second derivative of the square of the norm. -/
theorem fderiv_fderiv_norm_sq (z u v : E) :
    fderiv ℝ (fderiv ℝ (fun z : E => ‖z‖ ^ 2)) z u v = 2 * (⟪u, v⟫_ℂ).re := by
  have h : fderiv ℝ (fderiv ℝ (fun z : E => ‖z‖ ^ 2)) z = 2 • innerSL ℝ (E := E) := by
    rw [_root_.fderiv_norm_sq]
    exact (2 • innerSL ℝ (E := E)).hasFDerivAt.fderiv
  rw [h]
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  exact congrArg (2 * ·) (real_inner_eq_re_inner ℂ u v)

theorem inner_im_symm (u v : E) : (⟪v, u⟫_ℂ).im = -(⟪u, v⟫_ℂ).im := by
  rw [← inner_conj_symm, Complex.conj_im]

/-- The one-form `d^c (‖z‖² / 4)`. -/
theorem dc_norm_sq (z v : E) :
    dc (ofFunction fun z : E => ‖z‖ ^ 2 / 4) z ![v] = (⟪z, v⟫_ℂ).im / 2 := by
  have hd : DifferentiableAt ℝ (fun z : E => ‖z‖ ^ 2) z :=
    (contDiff_norm_sq ℝ).differentiable one_ne_zero z
  have hd' : DifferentiableAt ℝ (fun z : E => ‖z‖ ^ 2 / 4) z := by
    simpa only [div_eq_mul_inv] using hd.mul_const (4 : ℝ)⁻¹
  refine (dc_apply hd'.mdifferentiableAt v).trans ?_
  rw [mfderiv_eq_fderiv]
  have h : fderiv ℝ (fun z : E => ‖z‖ ^ 2 / 4) z (I • v) =
      fderiv ℝ (fun z : E => ‖z‖ ^ 2) z (I • v) / 4 := by
    simp only [div_eq_mul_inv]
    rw [(hd.hasFDerivAt.mul_const (4 : ℝ)⁻¹).fderiv]
    exact mul_comm _ _
  change -(fderiv ℝ (fun z : E => ‖z‖ ^ 2 / 4) z (I • v) : ℝ) = _
  rw [h, fderiv_norm_sq_apply, inner_smul_right, Complex.I_mul_re]
  ring

/-- **The two-form `dd^c ‖z‖²`** is four times the imaginary part of the inner product. -/
theorem ddc_norm_sq (z u v : E) : ddc E (fun z : E => ‖z‖ ^ 2) z ![u, v] = 4 * (⟪u, v⟫_ℂ).im := by
  refine (extDeriv_dc_apply (contDiff_norm_sq ℝ).contDiffAt u v).trans ?_
  rw [fderiv_fderiv_norm_sq, fderiv_fderiv_norm_sq, inner_smul_right, inner_smul_right,
    Complex.I_mul_re, Complex.I_mul_re, inner_im_symm u v]
  ring

/-- The derivative of the logarithm of the square of the norm. -/
theorem fderiv_log_norm_sq {z : E} (hz : z ≠ 0) : fderiv ℝ (fun z : E => Real.log (‖z‖ ^ 2)) z =
    (‖z‖ ^ 2)⁻¹ • fderiv ℝ (fun z : E => ‖z‖ ^ 2) z :=
  (((contDiff_norm_sq ℝ).differentiable one_ne_zero z).hasFDerivAt.log
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hz))).fderiv

/-- The second derivative of the logarithm of the square of the norm. -/
theorem fderiv_fderiv_log_norm_sq {z : E} (hz : z ≠ 0) (u v : E) :
    fderiv ℝ (fderiv ℝ (fun z : E => Real.log (‖z‖ ^ 2))) z u v =
      2 * (⟪u, v⟫_ℂ).re / ‖z‖ ^ 2 - 4 * (⟪z, u⟫_ℂ).re * (⟪z, v⟫_ℂ).re / ‖z‖ ^ 4 := by
  have hn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  have h₁ : fderiv ℝ (fun z : E => Real.log (‖z‖ ^ 2)) =ᶠ[𝓝 z] fun z =>
      (‖z‖ ^ 2)⁻¹ • fderiv ℝ (fun z : E => ‖z‖ ^ 2) z :=
    (continuousAt_id.eventually_ne hz).mono fun y hy => fderiv_log_norm_sq hy
  have h₂ := ((contDiff_norm_sq ℝ (E := E)).differentiable one_ne_zero z).hasFDerivAt
  have h₃ : DifferentiableAt ℝ (fderiv ℝ (fun z : E => ‖z‖ ^ 2)) z := by
    rw [_root_.fderiv_norm_sq]
    exact (2 • innerSL ℝ (E := E)).differentiableAt
  have h₄ := ((hasDerivAt_inv hn).comp_hasFDerivAt z h₂).smul h₃.hasFDerivAt
  have h₅ : fderiv ℝ (fderiv ℝ (fun z : E => Real.log (‖z‖ ^ 2))) z u v =
      (‖z‖ ^ 2)⁻¹ * fderiv ℝ (fderiv ℝ (fun z : E => ‖z‖ ^ 2)) z u v +
        (-((‖z‖ ^ 2) ^ 2)⁻¹ * fderiv ℝ (fun z : E => ‖z‖ ^ 2) z u) *
          fderiv ℝ (fun z : E => ‖z‖ ^ 2) z v := by
    rw [h₁.fderiv_eq]
    exact congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L u v) h₄.fderiv
  rw [h₅, fderiv_fderiv_norm_sq, fderiv_norm_sq_apply, fderiv_norm_sq_apply]
  field_simp
  ring

/-- **The two-form `dd^c log ‖z‖²`.** -/
theorem ddc_log_norm_sq {z : E} (hz : z ≠ 0) (u v : E) :
    ddc E (fun z : E => Real.log (‖z‖ ^ 2)) z ![u, v] =
      4 * (⟪u, v⟫_ℂ).im / ‖z‖ ^ 2 - 4 * (⟪u, z⟫_ℂ * ⟪z, v⟫_ℂ).im / ‖z‖ ^ 4 := by
  have hn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  have hs : ContDiffAt ℝ 2 (fun z : E => Real.log (‖z‖ ^ 2)) z :=
    (contDiff_norm_sq ℝ).contDiffAt.log hn
  refine (extDeriv_dc_apply hs u v).trans ?_
  rw [fderiv_fderiv_log_norm_sq hz, fderiv_fderiv_log_norm_sq hz]
  simp only [inner_smul_right, Complex.I_mul_re, Complex.mul_im]
  rw [inner_im_symm u v, inner_im_symm z u, ← inner_conj_symm u z, Complex.conj_re]
  ring

end Published3.ComplexForm

end
