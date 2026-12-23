/-
Curves that a Möbius map carries along run to its attracting point.
-/
import Canon.Lemmas.Teichmuller.Penner.CuspCoordinate
import Canon.Lemmas.Teichmuller.Penner.CuspOrder

/-!
# Rays along a deck transformation

A curve of the hyperbolic plane that a fixed point free Möbius map carries along by one unit of time
runs to the attracting fixed point of the map, parabolic or hyperbolic.

## Main statements

* `GarsideBaxter.HigherTeichmuller.exists_orbit`: there is such a curve.
* `GarsideBaxter.HigherTeichmuller.tendsto_norm_orbit` and
  `GarsideBaxter.HigherTeichmuller.tendsto_horoCayley_smul`: it runs to the attracting point.
-/

open Set Filter Topology Teichmuller Matrix
open scoped UpperHalfPlane MatrixGroups

namespace GarsideBaxter.HigherTeichmuller

/-- A fixed point free map carries a curve through a given point along. -/
theorem exists_orbit {M : SL(2, ℝ)} (hM : ∀ z : ℍ, M • z ≠ z) (z : ℍ) :
    ∃ u : ℝ → ℍ, Continuous u ∧ u 0 = z ∧ ∀ t, u (t + 1) = M • u t := by
  have key : ∀ {k : ℝ → SL(2, ℝ)} {c : SL(2, ℝ)} {s : ℝ}, Continuous k → k 0 = 1 →
      (∀ a b, k (a + b) = k a * k b) → (∀ w : ℍ, M • c • w = c • k s • w) →
      ∃ u : ℝ → ℍ, Continuous u ∧ u 0 = z ∧ ∀ t, u (t + 1) = M • u t :=
    fun {k c s} hk hk0 hadd h => ⟨fun t => c • k (s * t) • c⁻¹ • z, (continuous_const_smul c).comp
      ((hk.comp (continuous_const_mul s)).smul continuous_const), by
        simp only [mul_zero, hk0, one_smul, smul_inv_smul], fun t => by
        show c • k (s * (t + 1)) • _ = _
        rw [h, ← mul_smul (k s), ← hadd, mul_add_one, add_comm]⟩
  obtain ⟨c, ⟨s, -, h⟩ | ⟨s, -, h⟩⟩ := exists_translation_or_dilation hM
  · exact key continuous_trans trans_zero trans_add h
  · exact key continuous_dil dil_zero dil_add h

/-- A curve that an expansion towards infinity carries along runs to infinity. -/
theorem tendsto_norm_orbit {T : SL(2, ℝ)} (h10 : T 1 0 = 0) (h00 : 1 ≤ T 0 0 ^ 2)
    (h01 : T 0 0 ^ 2 = 1 → T 0 1 ≠ 0) {w : ℝ → ℍ} (hw : Continuous w)
    (hT : ∀ t, w (t + 1) = T • w t) : Tendsto (fun t => ‖(w t : ℂ)‖) atTop atTop := by
  have hcoe := fun t => (congrArg UpperHalfPlane.coe (hT t)).trans
    (smul_coe_of_lower_left_eq_zero h10 (w t))
  have hre : ∀ t, (w (t + 1)).re = T 0 0 ^ 2 * (w t).re + T 0 0 * T 0 1 := fun t => by
    simpa [pow_two] using congrArg Complex.re (hcoe t)
  have him : ∀ t, (w (t + 1)).im = T 0 0 ^ 2 * (w t).im := fun t => by
    simpa [pow_two] using congrArg Complex.im (hcoe t)
  rcases h00.eq_or_lt with h1 | h1
  · -- the real part moves at constant speed on average
    set b := T 0 0 * T 0 1
    have hb : b ≠ 0 := mul_ne_zero (fun h => by norm_num [h] at h1) (h01 h1.symm)
    have hper : Function.Periodic (fun t => (w t).re - t * b) 1 := fun t => by
      simp only [hre, ← h1]
      ring
    obtain ⟨C, hC⟩ := (hper.isBounded_of_continuous one_ne_zero (by fun_prop)).exists_norm_le
    refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-C)
      (tendsto_id.const_mul_atTop (abs_pos.2 hb)))
    have h2 := hC _ (mem_range_self t)
    have h3 := abs_sub_abs_le_abs_sub (t * b) (w t).re
    have h4 := Complex.abs_re_le_norm (w t)
    rw [Real.norm_eq_abs, abs_sub_comm] at h2
    have h5 := mul_le_mul_of_nonneg_right (le_abs_self t) (abs_nonneg b)
    rw [abs_mul] at h3
    simp only [id, UpperHalfPlane.coe_re] at h4 ⊢
    linarith
  · set k := Real.log (T 0 0 ^ 2)
    have hk : 0 < k := Real.log_pos h1
    have hper : Function.Periodic (fun t => Real.exp (k * t) / (w t).im) 1 := fun t => by
      simp only [him, mul_add_one, Real.exp_add, k, Real.exp_log (zero_lt_one.trans h1)]
      rw [mul_comm, mul_div_mul_left _ _ (zero_lt_one.trans h1).ne']
    obtain ⟨C, hC⟩ := (hper.isBounded_of_continuous one_ne_zero ((by fun_prop : Continuous fun t =>
      Real.exp (k * t)).div (by fun_prop) fun t => (w t).im_pos.ne')).exists_norm_le
    have hle : ∀ t, Real.exp (k * t) ≤ C * (w t).im := fun t =>
      (div_le_iff₀ (w t).im_pos).1 ((le_abs_self _).trans (hC _ (mem_range_self t)))
    have hC0 : 0 < C := pos_of_mul_pos_left ((Real.exp_pos _).trans_le (hle 0)) (w 0).im_pos.le
    refine tendsto_atTop_mono (fun t => ?_) ((Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop hk)).atTop_div_const hC0)
    rw [div_le_iff₀' hC0]
    exact (hle t).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (Complex.abs_im_le_norm (w t))) hC0.le)

/-- A curve that runs to infinity in the coordinate `c` runs to the first column of `c`. -/
theorem tendsto_horoCayley_smul (c : SL(2, ℝ)) {w : ℝ → ℍ}
    (hw : Tendsto (fun t => ‖(w t : ℂ)‖) atTop atTop) :
    Tendsto (fun t => horoCayley (c • w t)) atTop (𝓝 (horoCentre (c 0 0, c 1 0))) := by
  set α : ℂ := c 0 0 + c 1 0 * Complex.I
  set β : ℂ := c 0 1 + c 1 1 * Complex.I
  have hα : α ≠ 0 := ofReal_add_ofReal_mul_I_ne_zero (w := (c 0 0, c 1 0)) fun h => by
    have := sl2_det c
    rw [show c 0 0 = 0 from congrArg Prod.fst h, show c 1 0 = 0 from congrArg Prod.snd h] at this
    simp at this
  have hlim : Tendsto (fun t => -2 * Complex.I / α * (α * w t + β)⁻¹) atTop
      (𝓝 (-2 * Complex.I / α * 0)) :=
    (tendsto_inv₀_cobounded.comp ((tendsto_add_const_cobounded β).comp
      ((tendsto_mul_left_cobounded hα).comp (tendsto_norm_atTop_iff_cobounded.1 hw)))).const_mul _
  rw [mul_zero] at hlim
  refine tendsto_sub_nhds_zero_iff.1 (hlim.congr fun t => ?_)
  have hd := sl2_denom_ne_zero c (w t)
  have hz := (eq_div_iff hd).1 (sl2_smul_coe c (w t))
  have hzI := coe_add_I_ne_zero (c • w t)
  have hdet : (c 0 0 : ℂ) * c 1 1 - c 0 1 * c 1 0 = 1 := by exact_mod_cast sl2_det c
  have hαβ : α * w t + β = (c 1 0 * w t + c 1 1) * ((c • w t : ℍ) + Complex.I) := by
    linear_combination -hz
  rw [hαβ, horoCayley, horoCentre, div_sub_div _ _ hzI hα, ← div_eq_mul_inv, div_div,
    div_eq_div_iff (mul_ne_zero hα (mul_ne_zero hd hzI)) (mul_ne_zero hzI hα)]
  linear_combination (2 * Complex.I * α * ((c • w t : ℍ) + Complex.I)) * (hdet - c 1 0 * hz)

end GarsideBaxter.HigherTeichmuller
