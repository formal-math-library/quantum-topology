/-
A regular direction for a smooth complex function on three-space, by Sard's theorem.
-/
import Canon.Lemmas.Analysis.Sard
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A regular direction for a complex function

For a smooth complex function `Φ` on `ℝ³` and a unit complex number `u`, the set where `Φ` takes
a value on the open ray `ℝ_{>0} u` is the part of the zero set of the real function
`Im (conj u * Φ)` on which `Re (conj u * Φ)` is positive.  Sard's theorem for the argument of
`-Φ`, a smooth real function where `-Φ` lies in the slit plane, gives a direction `u` in the open
left half-plane for which the differential of `Im (conj u * Φ)` vanishes nowhere on that set
(`Knot.exists_regular_direction`).
-/

open scoped ContDiff ComplexConjugate
open Set

namespace Knot

/-- The points of `ℝ³` at which the complex function `Φ` takes a value on the open ray
`ℝ_{>0} u`. -/
def rayLevel (Φ : EuclideanSpace ℝ (Fin 3) → ℂ) (u : ℂ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ r : ℝ, 0 < r ∧ Φ x = r • u}

/-- The differential of the imaginary part of a constant multiple of a complex function. -/
theorem fderiv_im_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : E → ℂ}
    {p : E} (hΦ : DifferentiableAt ℝ Φ p) (a : ℂ) (v : E) :
    fderiv ℝ (fun x => (a * Φ x).im) p v = (a * fderiv ℝ Φ p v).im := by
  have h : HasFDerivAt (fun x => (a * Φ x).im) (Complex.imCLM.comp (a • fderiv ℝ Φ p)) p :=
    Complex.imCLM.hasFDerivAt.comp p (hΦ.hasFDerivAt.const_mul a)
  rw [h.fderiv]
  simp

/-- The differential of the real part of a constant multiple of a complex function. -/
theorem fderiv_re_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : E → ℂ}
    {p : E} (hΦ : DifferentiableAt ℝ Φ p) (a : ℂ) (v : E) :
    fderiv ℝ (fun x => (a * Φ x).re) p v = (a * fderiv ℝ Φ p v).re := by
  have h : HasFDerivAt (fun x => (a * Φ x).re) (Complex.reCLM.comp (a • fderiv ℝ Φ p)) p :=
    Complex.reCLM.hasFDerivAt.comp p (hΦ.hasFDerivAt.const_mul a)
  rw [h.fderiv]
  simp

/-- The differential of the argument of `-Φ` at a point where `-Φ` lies in the slit plane. -/
theorem fderiv_im_log_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : E → ℂ}
    {p : E} (hΦ : DifferentiableAt ℝ Φ p) (hp : -Φ p ∈ Complex.slitPlane) (v : E) :
    fderiv ℝ (fun x => (Complex.log (-Φ x)).im) p v = ((Φ p)⁻¹ * fderiv ℝ Φ p v).im := by
  have h := Complex.imCLM.hasFDerivAt.comp p
    ((Complex.hasStrictFDerivAt_log_real hp).hasFDerivAt.comp p hΦ.hasFDerivAt.neg)
  have h' : HasFDerivAt (fun x => (Complex.log (-Φ x)).im) (Complex.imCLM.comp
      (((-Φ p)⁻¹ • (1 : ℂ →L[ℝ] ℂ)).comp (-fderiv ℝ Φ p))) p := h
  rw [h'.fderiv]
  simp [inv_neg]

/-- The argument of `-Φ` is smooth on the set where `-Φ` lies in the slit plane. -/
theorem contDiffOn_im_log_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : E → ℂ}
    (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiffOn ℝ ∞ (fun x => (Complex.log (-Φ x)).im) {x | -Φ x ∈ Complex.slitPlane} := by
  intro x hx
  have h1 : ContDiffAt ℂ ∞ Complex.log (-Φ x) := Complex.contDiffAt_log hx
  have h2 : ContDiffAt ℝ ∞ (Complex.log ∘ fun x => -Φ x) x :=
    (h1.restrict_scalars ℝ).comp x hΦ.neg.contDiffAt
  exact (Complex.imCLM.contDiff.contDiffAt.comp x h2).contDiffWithinAt

/-- **A regular direction.**  For a smooth complex function `Φ` on `ℝ³` there is a unit complex
number `u` with negative real part such that the differential of `Im (conj u * Φ)` is non-zero
at every point where `Φ` takes a value on the open ray `ℝ_{>0} u`. -/
theorem exists_regular_direction {Φ : EuclideanSpace ℝ (Fin 3) → ℂ} (hΦ : ContDiff ℝ ∞ Φ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u.re < 0 ∧ ∀ p ∈ rayLevel Φ u,
      fderiv ℝ (fun x => (conj u * Φ x).im) p ≠ 0 := by
  have hΩ : IsOpen {x | -Φ x ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage hΦ.continuous.neg
  have hnull := Sard.volume_image_setOf_fderiv_eq_zero hΩ (contDiffOn_im_log_neg hΦ)
  -- a value `c` of the argument in `(-π/2, π/2)` that is not critical
  obtain ⟨c, hc, hcreg⟩ : ∃ c ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      c ∉ (fun x => (Complex.log (-Φ x)).im) ''
        {x | x ∈ {x | -Φ x ∈ Complex.slitPlane} ∧
          fderiv ℝ (fun x => (Complex.log (-Φ x)).im) x = 0} := by
    by_contra hcon
    push Not at hcon
    have hle := MeasureTheory.measure_mono (μ := MeasureTheory.volume)
      (fun c hc => hcon c hc : Ioo (-(Real.pi / 2)) (Real.pi / 2) ⊆ _)
    rw [hnull, Real.volume_Ioo, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    linarith [Real.pi_pos]
  have hcos : 0 < Real.cos c := Real.cos_pos_of_mem_Ioo hc
  have hu : ‖-Complex.exp (c * Complex.I)‖ = 1 := by
    rw [norm_neg, Complex.norm_exp_ofReal_mul_I]
  -- the direction is `u = -exp (c i)`
  refine ⟨-Complex.exp (c * Complex.I), hu, ?_, fun p hp hzero => hcreg ?_⟩
  · rw [Complex.neg_re, Complex.exp_ofReal_mul_I_re]
    linarith
  · obtain ⟨r, hr, hpr⟩ := hp
    have hneg : -Φ p = r * (Complex.cos c + Complex.sin c * Complex.I) := by
      rw [hpr, Complex.exp_mul_I, Complex.real_smul]
      ring
    have hmem : -Φ p ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff, hneg]
      left
      simpa [Complex.cos_ofReal_re] using mul_pos hr hcos
    -- the argument of `-Φ p` is `c`, and its differential at `p` is that of `Im (conj u * Φ)`
    -- divided by `r`
    have hgp : (Complex.log (-Φ p)).im = c := by
      rw [Complex.log_im, hneg]
      exact Complex.arg_mul_cos_add_sin_mul_I hr
        ⟨by linarith [hc.1, Real.pi_pos], by linarith [hc.2, Real.pi_pos]⟩
    refine ⟨p, ⟨hmem, ?_⟩, hgp⟩
    ext v
    have hd : DifferentiableAt ℝ Φ p := hΦ.differentiable (by simp) p
    have h1 := fderiv_im_const_mul hd (conj (-Complex.exp (c * Complex.I))) v
    rw [hzero] at h1
    rw [fderiv_im_log_neg hd hmem v, hpr, Complex.real_smul, mul_inv, Complex.inv_eq_conj hu,
      mul_assoc, ← Complex.ofReal_inv, Complex.im_ofReal_mul, ← h1]
    simp

end Knot
