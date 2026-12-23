/-
A criterion for the crossing of the axes of two matrices.
-/
import Canon.Lemmas.Links3.Hyperbolic.Axis
import Canon.Published3.Hyperbolic.AxesCross

/-!
# Crossing axes and traces

## Main statements

* `Published3.Hyperbolic.axesCross_slDilation_iff`: the axis of `z ↦ (a z + b) / (c z + d)` crosses
  the imaginary axis if and only if `b c > 0`.
* `Published3.Hyperbolic.axesCross_iff`: the axes of `g` and `h` cross if and only if `(tr g)² > 4`,
  `(tr h)² > 4` and the traces of `g`, `h` and `g h` satisfy a strict inequality of Cauchy and
  Schwarz.
-/

namespace Published3.Hyperbolic

open Matrix MatrixGroups UpperHalfPlane

variable {g h : SL(2, ℝ)}

/-- The axes of the conjugates of `g` and `h` by one matrix cross if those of `g` and `h` do. -/
theorem axesCross_conj (hgh : AxesCross (.constSMul g) (.constSMul h)) (p : SL(2, ℝ)) :
    AxesCross (.constSMul (p * g * p⁻¹)) (.constSMul (p * h * p⁻¹)) := by
  obtain ⟨c, d, hc, hd, z, ⟨⟨s, hs⟩, t, ht⟩, hu⟩ := hgh
  refine ⟨_, _, isAxis_conj hc p, isAxis_conj hd p, p • z,
    ⟨⟨s, congrArg (p • ·) hs⟩, t, congrArg (p • ·) ht⟩, ?_⟩
  rintro w ⟨⟨s', hs'⟩, t', ht'⟩
  rw [← hu (p⁻¹ • w) ⟨⟨s', eq_inv_smul_iff.2 hs'⟩, t', eq_inv_smul_iff.2 ht'⟩, smul_inv_smul]

/-- The axis of `z ↦ (a z + b) / (c z + d)` crosses the imaginary axis if and only if `b c > 0`. -/
theorem axesCross_slDilation_iff {a : ℝ} (ha : a ≠ 0) (ha1 : a ^ 2 ≠ 1) :
    AxesCross (.constSMul (slDilation a ha)) (.constSMul h) ↔ 0 < h 0 1 * h 1 0 := by
  have hr : ∀ {c : ℝ → ℍ}, IsAxis (slDilation a ha • ·) c → ∀ z, z ∈ Set.range c ↔ z.re = 0 :=
    fun hc _ => mem_range_iff_of_isAxis_slDilation ha1 hc
  have hq : ∀ {d : ℝ → ℍ}, IsAxis (h • ·) d → ∀ z : ℍ, z.re = 0 →
      (z ∈ Set.range d ↔ h 1 0 * z.im ^ 2 = h 0 1) := by
    intro d hd z hz
    rw [range_eq_of_isAxis hd, ← sub_eq_zero (b := h 0 1)]
    change _ = _ ↔ _
    rw [hz]
    ring_nf
  have hdet : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact h.det_coe
  constructor
  · rintro ⟨c, d, hc, hd, z, ⟨hz, hz'⟩, hu⟩
    rw [hr hc] at hz
    rw [hq hd z hz] at hz'
    have h0 : h 1 0 ≠ 0 := by
      intro h0
      have h1 : ∀ t, imAxis t = z := fun t =>
        hu _ ⟨(hr hc _).2 rfl, (hq hd _ rfl).2 (by rw [← hz', h0, zero_mul, zero_mul])⟩
      exact zero_ne_one (isometry_imAxis.injective ((h1 0).trans (h1 1).symm))
    rw [← hz', mul_right_comm]
    exact mul_pos (mul_self_pos.2 h0) (pow_pos z.im_pos 2)
  · intro h0
    have h1 : h 1 0 ≠ 0 := by
      intro h1
      simp [h1] at h0
    obtain ⟨c, hc⟩ := exists_isAxis_slDilation ha ha1
    obtain ⟨d, hd⟩ := exists_isAxis_iff.2
      (show 4 < (h 0 0 + h 1 1) ^ 2 by nlinarith [sq_nonneg (h 0 0 - h 1 1)])
    have h2 : 0 < h 0 1 / h 1 0 := by
      rw [← mul_div_mul_right _ _ h1]
      exact div_pos h0 (mul_self_pos.2 h1)
    refine ⟨c, d, hc, hd, ⟨⟨0, √(h 0 1 / h 1 0)⟩, Real.sqrt_pos.2 h2⟩, ⟨(hr hc _).2 rfl, ?_⟩, ?_⟩
    · rw [hq hd _ rfl]
      change h 1 0 * √(h 0 1 / h 1 0) ^ 2 = h 0 1
      rw [Real.sq_sqrt h2.le, mul_div_cancel₀ _ h1]
    · rintro w ⟨hw, hw'⟩
      rw [hr hc] at hw
      rw [hq hd w hw] at hw'
      refine UpperHalfPlane.ext (Complex.ext hw ?_)
      change w.im = √(h 0 1 / h 1 0)
      rw [← hw', mul_div_cancel_left₀ _ h1, Real.sqrt_sq w.im_pos.le]

/-- The axes of the Möbius maps of `g` and `h` cross if and only if both have an axis and the trace
form of the parts without trace satisfies the strict inequality of Cauchy and Schwarz. -/
theorem axesCross_iff : AxesCross (.constSMul g) (.constSMul h) ↔
    4 < (g 0 0 + g 1 1) ^ 2 ∧ 4 < (h 0 0 + h 1 1) ^ 2 ∧
      (2 * ((g * h) 0 0 + (g * h) 1 1) - (g 0 0 + g 1 1) * (h 0 0 + h 1 1)) ^ 2 <
        ((g 0 0 + g 1 1) ^ 2 - 4) * ((h 0 0 + h 1 1) ^ 2 - 4) := by
  by_cases hg : 4 < (g 0 0 + g 1 1) ^ 2
  swap
  · exact iff_of_false (fun ⟨c, _, hc, _⟩ => hg (four_lt_of_isAxis hc)) fun H => hg H.1
  obtain ⟨p, a, ha, ha1, rfl⟩ := exists_conj_slDilation g hg
  obtain ⟨h, rfl⟩ : ∃ h', p * h' * p⁻¹ = h := ⟨p⁻¹ * h * p, by group⟩
  have h1 : AxesCross (.constSMul (p * slDilation a ha * p⁻¹)) (.constSMul (p * h * p⁻¹)) ↔
      AxesCross (.constSMul (slDilation a ha)) (.constSMul h) := by
    refine ⟨fun H => ?_, fun H => axesCross_conj H p⟩
    have H' := axesCross_conj H p⁻¹
    rwa [show p⁻¹ * (p * slDilation a ha * p⁻¹) * p⁻¹⁻¹ = slDilation a ha by group,
      show p⁻¹ * (p * h * p⁻¹) * p⁻¹⁻¹ = h by group] at H'
  have hdet : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact h.det_coe
  rw [h1, axesCross_slDilation_iff ha ha1, and_iff_right hg,
    show p * slDilation a ha * p⁻¹ * (p * h * p⁻¹) = p * (slDilation a ha * h) * p⁻¹ by group,
    trace_conj, trace_conj, trace_conj]
  have e1 : slDilation a ha 0 0 = a := rfl
  have e2 : slDilation a ha 0 1 = 0 := rfl
  have e3 : slDilation a ha 1 0 = 0 := rfl
  have e4 : slDilation a ha 1 1 = a⁻¹ := rfl
  have e5 : (slDilation a ha * h) 0 0 = a * h 0 0 := by simp [Matrix.mul_apply, e1, e2]
  have e6 : (slDilation a ha * h) 1 1 = a⁻¹ * h 1 1 := by simp [Matrix.mul_apply, e3, e4]
  rw [e1, e4, e5, e6]
  have h4 : a - a⁻¹ ≠ 0 := by
    intro h
    field_simp at h
    exact ha1 (by linarith)
  have h5 : (a + a⁻¹) ^ 2 - 4 = (a - a⁻¹) ^ 2 := by
    field_simp
    ring
  have h6 : 2 * (a * h 0 0 + a⁻¹ * h 1 1) - (a + a⁻¹) * (h 0 0 + h 1 1) =
      (a - a⁻¹) * (h 0 0 - h 1 1) := by ring
  rw [h5, h6, mul_pow, mul_lt_mul_iff_right₀ (by positivity)]
  constructor
  · intro h0
    constructor <;> nlinarith [sq_nonneg (h 0 0 - h 1 1)]
  · rintro ⟨-, h0⟩
    nlinarith

end Published3.Hyperbolic
