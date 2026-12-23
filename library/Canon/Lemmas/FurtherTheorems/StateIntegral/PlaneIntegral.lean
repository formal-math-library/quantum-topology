/-
The integral of the state integral of the figure-eight knot over one of its two variables.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightMatrices
import Canon.Lemmas.FurtherTheorems.StateIntegral.FourierTransform
import Canon.Lemmas.FurtherTheorems.StateIntegral.LineIntegrand

/-!
# The integrals over the plane behind the state integral of the figure-eight knot

The state integral of the figure-eight knot is an integral over the plane.  One of the two
integrations is the Fourier transform of a quantum dilogarithm, and leaves an integral over a line.

## Main results

* `FurtherTheorems.StateIntegral.FigureEight.integrable_planeKernel_iff`: when the integral over the
  plane converges absolutely.
* `FurtherTheorems.StateIntegral.FigureEight.integral_plane`: its value as an integral over a line.
-/

noncomputable section

open Complex MeasureTheory AndersenKashaev

open scoped Matrix Real

namespace FurtherTheorems.StateIntegral.FigureEight

variable {b : ℂ} {D : NeumannZagierDatum Bool} {l m : Bool → ℤ}

/-- The two coordinates. -/
theorem exists_measurePreserving : ∃ e : (Bool → ℝ) ≃ᵐ ℝ × ℝ, MeasurePreserving e ∧
    ∀ t, e t = (t false, t true) := by
  refine ⟨(MeasurableEquiv.piCongrLeft (fun _ => ℝ) finTwoEquiv).symm.trans
    MeasurableEquiv.finTwoArrow, ?_, fun t => ?_⟩
  · exact (volume_preserving_finTwoArrow ℝ).comp
      ((volume_measurePreserving_piCongrLeft (fun _ : Bool => ℝ) finTwoEquiv).symm _)
  · rfl

/-- The integrand in the plane, without constant factors. -/
def planeKernel (b u v x y : ℂ) : ℂ :=
  exp (-(π * I * (x + y) ^ 2) - π * (b + b⁻¹) * (x + y) + 2 * π * (u * x + v * y)) *
    (faddeevPhiC b x * faddeevPhiC b y)

section Plane

variable {u v w₁ w₂ : ℂ}

/-- The modulus of the integrand in the plane is a product of functions of one variable. -/
theorem norm_planeKernel (s t : ℝ) : ‖planeKernel b u v (s + w₁) (t + w₂)‖ =
    ‖exp (-(π * I * (w₁ + w₂) ^ 2) - π * (b + b⁻¹) * (w₁ + w₂) + 2 * π * (u * w₁ + v * w₂))‖ *
      (Real.exp (2 * π * (w₁.im + w₂.im - width b / 2 + u.re) * s) * ‖faddeevPhiC b (s + w₁)‖ *
        (Real.exp (2 * π * (w₁.im + w₂.im - width b / 2 + v.re) * t) *
          ‖faddeevPhiC b (t + w₂)‖)) := by
  have e : -(π * I * ((s + w₁) + (t + w₂)) ^ 2) - π * (b + b⁻¹) * ((s + w₁) + (t + w₂)) +
      2 * π * (u * (s + w₁) + v * (t + w₂)) =
        (-(π * I * (w₁ + w₂) ^ 2) - π * (b + b⁻¹) * (w₁ + w₂) + 2 * π * (u * w₁ + v * w₂)) +
          (((s + t : ℝ) : ℂ) * (-(2 * π * I * (w₁ + w₂)) - π * (b + b⁻¹)) +
            2 * π * (u * s + v * t) - (π * (s + t) ^ 2 : ℝ) * I) := by
    push_cast
    ring
  rw [planeKernel, e, exp_add, norm_mul, norm_mul, norm_mul, mul_assoc, norm_exp (_ - _)]
  congr 1
  have h : (((s + t : ℝ) : ℂ) * (-(2 * π * I * (w₁ + w₂)) - π * (b + b⁻¹)) +
      2 * π * (u * s + v * t) - (π * (s + t) ^ 2 : ℝ) * I).re =
        2 * π * (w₁.im + w₂.im - width b / 2 + u.re) * s +
          2 * π * (w₁.im + w₂.im - width b / 2 + v.re) * t := by
    simp [-ofReal_add, -ofReal_mul, -ofReal_pow, width, -inv_re]
    ring
  rw [h, Real.exp_add]
  ring

/-- The integrand in the plane is absolutely integrable exactly if the exponents in both variables
lie between those at the ends. -/
theorem integrable_planeKernel_iff (hb : 0 < b.re) (h₁ : |w₁.im| < width b / 2)
    (h₂ : |w₂.im| < width b / 2) :
    (Integrable fun s : ℝ × ℝ => planeKernel b u v (s.1 + w₁) (s.2 + w₂)) ↔
      w₁.im + w₂.im - width b / 2 + u.re ∈ Set.Ioo 0 w₁.im ∧
        w₁.im + w₂.im - width b / 2 + v.re ∈ Set.Ioo 0 w₂.im := by
  have hc : Continuous fun s : ℝ × ℝ => planeKernel b u v (s.1 + w₁) (s.2 + w₂) := by
    have h3 := (continuous_faddeevPhiC_add hb h₁).comp (continuous_fst (X := ℝ) (Y := ℝ))
    have h4 := (continuous_faddeevPhiC_add hb h₂).comp (continuous_snd (X := ℝ) (Y := ℝ))
    exact (by fun_prop : Continuous fun s : ℝ × ℝ => exp _).mul (h3.mul h4)
  have key {κ : ℝ} {w : ℂ} (hw : |w.im| < width b / 2) :
      (Integrable fun s : ℝ => Real.exp (2 * π * κ * s) * ‖faddeevPhiC b (s + w)‖) ↔
        κ ∈ Set.Ioo 0 w.im := by
    simpa using integrable_exp_mul_norm_faddeevPhiC_pow_iff hb hw 1
  rw [← integrable_norm_iff hc.aestronglyMeasurable]
  simp only [norm_planeKernel]
  rw [integrable_const_mul_iff (norm_ne_zero_iff.2 (exp_ne_zero _)).isUnit, ← key h₁, ← key h₂]
  refine ⟨fun h => ?_, fun h => h.1.mul_prod h.2⟩
  have h0 (κ : ℝ) {w : ℂ} (hw : |w.im| < width b / 2) (s : ℝ) :
      IsUnit (Real.exp (2 * π * κ * s) * ‖faddeevPhiC b (s + w)‖) := by
    rw [faddeevPhiC_eq_exp_faddeevPhiLog hb (by simpa using hw)]
    exact (mul_ne_zero (Real.exp_ne_zero _) (norm_ne_zero_iff.2 (exp_ne_zero _))).isUnit
  rw [Measure.volume_eq_prod] at h
  obtain ⟨s, hs⟩ := h.prod_right_ae.exists
  obtain ⟨t, ht⟩ := h.prod_left_ae.exists
  exact ⟨(integrable_mul_const_iff (h0 _ h₂ t) _).1 ht,
    (integrable_const_mul_iff (h0 _ h₁ s) _).1 hs⟩

/-- The integral over one of the two variables. -/
theorem integral_planeKernel_right (hb : 0 < b.re) (h₂ : |w₂.im| < width b / 2)
    {x : ℂ} (h : x.im + w₂.im - width b / 2 + v.re ∈ Set.Ioo 0 w₂.im) :
    ∫ t : ℝ, planeKernel b u v x (t + w₂) =
      exp (-(π * I * (((b + b⁻¹) / 2 - v) ^ 2 + 1 / 4))) *
        (exp (2 * π * (u - v) * x) * (faddeevPhiC b x / faddeevPhiC b (-x - I * v))) := by
  have hre := re_half b
  set H := (b + b⁻¹) / 2 with hH
  set M := -x + I * (H - v) with hM
  have hMim : M.im = -x.im + width b / 2 - v.re := by
    simp [hM, hre]
    ring
  have e (p q r s z : ℂ) (h : p + q = r + s) : exp p * (z * exp q) = exp r * z * exp s := by
    rw [mul_left_comm, ← exp_add, h, exp_add]
    ring
  have key (t : ℝ) : planeKernel b u v x (t + w₂) =
      exp (-(π * I * x ^ 2) - 2 * π * H * x + 2 * π * u * x + π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12) *
        faddeevPhiC b x * (exp (-(2 * π * I * M * ((-t : ℝ) + -w₂))) /
          faddeevPhiC b ((-t : ℝ) + -w₂)) := by
    have hz : |((t : ℂ) + w₂).im| < width b / 2 := by simpa using h₂
    have h1 := faddeevPhiC_mul_neg_of_abs_im_lt hb hz
    have h0 : faddeevPhiC b (-(t + w₂)) ≠ 0 := by
      rw [faddeevPhiC_eq_exp_faddeevPhiLog hb (by rwa [neg_im, abs_neg])]
      exact exp_ne_zero _
    rw [show ((-t : ℝ) : ℂ) + -w₂ = -(t + w₂) by push_cast; ring, mul_div_assoc', eq_div_iff h0,
      planeKernel, mul_assoc, mul_assoc (faddeevPhiC b x), h1]
    refine e _ _ _ _ _ ?_
    rw [hM, show b + b⁻¹ = 2 * H by rw [hH]; ring]
    linear_combination (-2 * π * (H - v) * (t + w₂)) * I_sq
  simp only [key, integral_const_mul]
  rw [integral_neg_eq_self (fun t : ℝ => exp (-(2 * π * I * M * (t + -w₂))) /
    faddeevPhiC b (t + -w₂)), integral_exp_div_faddeevPhiC hb (by rw [hMim]; linarith [h.2])
      (by rw [hMim, neg_im]; linarith [h.1]) (by rw [neg_im]; linarith [(abs_lt.1 h₂).2]), ← hH,
    show M - I * H = -x - I * v by rw [hM]; ring]
  have e' (p q r s z w : ℂ) (h : p + q = r + s) :
      exp p * z * (exp q / w) = exp r * (exp s * (z / w)) := by
    rw [mul_div_assoc', mul_right_comm, ← exp_add, h, exp_add]
    ring
  have h0 : b ≠ 0 := AndersenKashaev.ne_zero_of_re_pos hb
  have hq : b ^ 2 + (b ^ 2)⁻¹ = 4 * H ^ 2 - 2 := by
    rw [hH]
    field_simp
    ring
  refine e' _ _ _ _ _ _ ?_
  rw [hM, hq, show b + b⁻¹ = 2 * H by rw [hH]; ring]
  linear_combination (π * I * (H - v) ^ 2 - 2 * π * x * (H - v)) * I_sq

/-- The integral over the plane is one over a line. -/
theorem integral_planeKernel (hb : 0 < b.re) (h₁ : |w₁.im| < width b / 2)
    (h₂ : |w₂.im| < width b / 2)
    (h : Integrable fun s : ℝ × ℝ => planeKernel b u v (s.1 + w₁) (s.2 + w₂)) :
    ∫ s : ℝ × ℝ, planeKernel b u v (s.1 + w₁) (s.2 + w₂) =
      exp (-(π * I * (((b + b⁻¹) / 2 - v) ^ 2 + 1 / 4))) * ∫ s : ℝ,
        exp (2 * π * (u - v) * (s + w₁)) *
          (faddeevPhiC b (s + w₁) / faddeevPhiC b (-(s + w₁) - I * v)) := by
  have h' := ((integrable_planeKernel_iff hb h₁ h₂).1 h).2
  rw [Measure.volume_eq_prod] at h ⊢
  rw [integral_prod _ h]
  simp only
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun s =>
    integral_planeKernel_right hb h₂ (by simpa using h'))

/-- **The integral over the plane** `ℝ² + i ε`: when it converges absolutely, and its value as an
integral over a line. -/
theorem integral_plane (hb : 0 < b.re) {ε : Bool → ℝ} (hε : ∀ j, ε j ∈ Set.Ioo 0 (width b / 2)) :
    let f : (Bool → ℝ) → ℂ := fun t =>
      planeKernel b u v (t false + ε false * I) (t true + ε true * I)
    (Integrable f ↔ ε false + ε true - width b / 2 + u.re ∈ Set.Ioo 0 (ε false) ∧
      ε false + ε true - width b / 2 + v.re ∈ Set.Ioo 0 (ε true)) ∧
    (Integrable f → ∫ t, f t =
      exp (-(π * I * (((b + b⁻¹) / 2 - v) ^ 2 + 1 / 4))) * ∫ s : ℝ,
        exp (2 * π * (u - v) * (s + ε false * I)) *
          (faddeevPhiC b (s + ε false * I) / faddeevPhiC b (-(s + ε false * I) - I * v))) := by
  intro f
  obtain ⟨e, he, he'⟩ := exists_measurePreserving
  let P : ℝ × ℝ → ℂ := fun s => planeKernel b u v (s.1 + ε false * I) (s.2 + ε true * I)
  have key : f = P ∘ e := funext fun t => by rw [Function.comp_apply, he']
  have him (j : Bool) : ((ε j : ℂ) * I).im = ε j := by simp
  have h (j : Bool) : |((ε j : ℂ) * I).im| < width b / 2 := by
    rw [him, abs_of_pos (hε j).1]
    exact (hε j).2
  have hint : Integrable f ↔ Integrable P := by
    rw [key, he.integrable_comp_emb e.measurableEmbedding]
  refine ⟨by rw [hint, integrable_planeKernel_iff hb (h _) (h _), him, him], fun hf => ?_⟩
  rw [key]
  exact (he.integral_comp e.measurableEmbedding P).trans
    (integral_planeKernel hb (h _) (h _) (hint.1 hf))

end Plane

/-- The integrand of the state integral with the integer parameters `l`, `m`. -/
theorem integrand_eq_planeKernel (hb : b ≠ 0) (x : Bool → ℂ) :
    (∏ j, faddeevPhiC b (x j) ^ (1 : Bool → ℕ) j) *
      exp (-(π * I * (x ⬝ᵥ (Matrix.of fun _ _ => 1) *ᵥ x)) +
        2 * π * ∑ j, ((l j - 1 / 2) * b - (m j + 1 / 2) / b) * x j) =
      planeKernel b (frequency b (l false) (m false)) (frequency b (l true) (m true)) (x false)
        (x true) := by
  rw [planeKernel, mul_comm]
  simp only [Pi.one_apply, pow_one, Fintype.prod_bool, Fintype.sum_bool, frequency]
  rw [mul_comm (faddeevPhiC b (x true))]
  congr 2
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_bool]
  field_simp
  ring

/-- The heights of the planes over which the state integral converges absolutely. -/
def planeHeights (b : ℂ) (l m : Bool → ℤ) : Set (Bool → ℝ) :=
  {ε | (∀ j, ε j ∈ Set.Ioo 0 (width b / 2)) ∧
    ∀ j, ε false + ε true - width b / 2 + (frequency b (l j) (m j)).re ∈ Set.Ioo 0 (ε j)}

/-- **The integral over the plane with the integer parameters** `l`, `m`: when it converges
absolutely, and its value as an integral over a line. -/
theorem integral_plane_parameters (hb : 0 < b.re) (ε : Bool → ℝ) :
    let f : (Bool → ℝ) → ℂ := fun t => planeKernel b (frequency b (l false) (m false))
      (frequency b (l true) (m true)) (t false + ε false * I) (t true + ε true * I)
    ((∀ j, 0 < ε j ∧ ε j < (b + b⁻¹).re / 2) ∧ Integrable f ↔ ε ∈ planeHeights b l m) ∧
    (ε ∈ planeHeights b l m → ∫ t, f t =
      exp (-(π * I * (((b + b⁻¹) / 2 - frequency b (l true) (m true)) ^ 2 + 1 / 4))) *
        ∫ t : ℝ, lineIntegrand b l m (t + ε false * I)) := by
  intro f
  have h : (∀ j, 0 < ε j ∧ ε j < (b + b⁻¹).re / 2) ∧ Integrable f ↔ ε ∈ planeHeights b l m := by
    rw [planeHeights, Set.mem_ofPred_eq, show (b + b⁻¹).re = width b from rfl]
    refine and_congr_right fun h => ?_
    rw [Bool.forall_bool]
    exact (integral_plane hb h).1
  refine ⟨h, fun hε => ?_⟩
  rw [(integral_plane hb hε.1).2 (h.2 hε).2]
  rfl

end FurtherTheorems.StateIntegral.FigureEight

end
