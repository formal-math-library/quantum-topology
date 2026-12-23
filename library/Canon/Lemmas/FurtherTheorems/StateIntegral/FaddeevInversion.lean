/-
The inversion relation of Faddeev's quantum dilogarithm in the whole plane.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.FaddeevPlane

/-!
# The inversion relation of the quantum dilogarithm in the whole plane

The product `Φ_b(z) Φ_b(-z)` is `exp (πi (b² + b⁻²) / 12) exp (πi z²)` in the whole plane.

## Main results

* `FurtherTheorems.StateIntegral.inv_faddeevPhiC`: the inversion relation, also at zeros and poles.
-/

open Complex Filter Topology Finset
open AndersenKashaev (width width_pos)

open scoped Real

namespace FurtherTheorems.StateIntegral

variable {b : ℂ}

/-- Two functions that are holomorphic in a strip and agree on the real line are equal. -/
theorem eq_of_eq_ofReal {f g : ℂ → ℂ} {w : ℝ}
    (hf : ∀ z : ℂ, |z.im| < w → DifferentiableAt ℂ f z)
    (hg : ∀ z : ℂ, |z.im| < w → DifferentiableAt ℂ g z) (h : ∀ x : ℝ, f x = g x) {z : ℂ}
    (hz : |z.im| < w) : f z = g z := by
  have hU : IsOpen {z : ℂ | |z.im| < w} := isOpen_lt (by fun_prop) continuous_const
  have hc : Convex ℝ {z : ℂ | |z.im| < w} := by
    have : {z : ℂ | |z.im| < w} = Complex.imLm ⁻¹' Set.Ioo (-w) w := by
      ext z
      simp [abs_lt]
    rw [this]
    exact (convex_Ioo _ _).linear_preimage _
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (z₀ := 0)
    (DifferentiableOn.analyticOnNhd (fun z hz => (hf z hz).differentiableWithinAt) hU)
    (DifferentiableOn.analyticOnNhd (fun z hz => (hg z hz).differentiableWithinAt) hU)
    hc.isPreconnected ?_ ?_ hz
  · show |(0 : ℂ).im| < w
    simpa using (abs_nonneg _).trans_lt hz
  refine (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩ : Tendsto (fun r : ℝ => (r : ℂ))
    (𝓝[>] 0) (𝓝[≠] (0 : ℂ))).frequently (Eventually.of_forall h).frequently
  · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    simpa using (ne_of_gt (show (0 : ℝ) < r from hr))

/-- The inversion relation in the strip. -/
theorem exp_faddeevPhiLog_mul_neg (hb : 0 < b.re) {z : ℂ} (hz : |z.im| < width b / 2) :
    exp (faddeevPhiLog b z) * exp (faddeevPhiLog b (-z)) =
      exp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12) * exp (π * I * z ^ 2) := by
  refine eq_of_eq_ofReal (f := fun z => exp (faddeevPhiLog b z) * exp (faddeevPhiLog b (-z)))
    (g := fun z => exp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12) * exp (π * I * z ^ 2))
    (fun z hz => ?_) (fun z _ => by fun_prop) (AndersenKashaev.exp_faddeevPhiLog_mul_neg hb) hz
  have h (z : ℂ) (hz : |z.im| < width b / 2) : DifferentiableAt ℂ (faddeevPhiLog b) z :=
    (AndersenKashaev.hasDerivAt_logPhi hb (AndersenKashaev.isHeight_default hb).2
      hz).differentiableAt
  exact (h z hz).cexp.mul ((h (-z) (by simpa using hz)).comp z differentiableAt_id.neg).cexp

/-- The factors of the functional equation at the opposite point. -/
theorem prod_one_add_exp_neg (β z : ℂ) (n : ℕ) :
    ∏ j ∈ range n, (1 + exp (2 * π * β * (-z + (j + 1 / 2) * β * I))) =
      exp (-(2 * π * β * (n * z - n ^ 2 / 2 * β * I))) *
        ∏ j ∈ range n, (1 + exp (2 * π * β * (z - (j + 1 / 2) * β * I))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : exp (2 * π * β * (-z + (n + 1 / 2) * β * I)) *
        exp (2 * π * β * (z - (n + 1 / 2) * β * I)) = 1 := by
      rw [← exp_add, ← exp_zero]
      ring_nf
    have h' : exp (-(2 * π * β * ((n + 1 : ℕ) * z - (n + 1 : ℕ) ^ 2 / 2 * β * I))) =
        exp (-(2 * π * β * (n * z - n ^ 2 / 2 * β * I))) *
          exp (2 * π * β * (-z + (n + 1 / 2) * β * I)) := by
      rw [← exp_add]
      push_cast
      ring_nf
    rw [prod_range_succ, prod_range_succ, ih, h']
    linear_combination (-(exp (-(2 * π * β * (n * z - n ^ 2 / 2 * β * I))) *
      ∏ j ∈ range n, (1 + exp (2 * π * β * (z - (j + 1 / 2) * β * I))))) * h

/-- **The inversion relation in the whole plane.**  It holds also at the zeros and the poles. -/
theorem inv_faddeevPhiC (hb : 0 < b.re) (z : ℂ) :
    (faddeevPhiC b z)⁻¹ = faddeevPhiC b (-z) *
      (exp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12) * exp (π * I * z ^ 2))⁻¹ := by
  wlog hz : 0 ≤ z.im generalizing z
  · have h := congrArg (·⁻¹) (this (-z) (by rw [neg_im]; linarith))
    simp only [inv_inv, neg_neg, mul_inv_rev] at h
    rw [h]
    field_simp
  obtain ⟨hp, hw, -, -⟩ := AndersenKashaev.faddeevPeriod_spec hb
  rcases hz.eq_or_lt with h0 | h0
  · have hz' : |z.im| < width b / 2 := by simpa [← h0] using width_pos hb
    rw [AndersenKashaev.faddeevPhiC_eq_exp_faddeevPhiLog hb hz',
      AndersenKashaev.faddeevPhiC_eq_exp_faddeevPhiLog hb (by simpa using hz'),
      ← exp_faddeevPhiLog_mul_neg hb hz', mul_inv_rev, mul_inv_cancel_left₀ (exp_ne_zero _)]
  simp only [faddeevPhiC, if_neg hb.le.not_gt, if_neg hb.not_ge, if_pos hz, neg_im, abs_neg,
    if_neg (not_le.2 (neg_neg_of_pos h0)), prod_one_add_exp_neg]
  set β := faddeevPeriod b
  set n : ℕ := ⌊|z.im| / β.re⌋₊ with hn
  have hle : (n : ℝ) * β.re ≤ |z.im| := (le_div_iff₀ hp).1 (Nat.floor_le (by positivity))
  have hlt : |z.im| < (n + 1) * β.re := (div_lt_iff₀ hp).1 (Nat.lt_floor_add_one _)
  rw [abs_of_nonneg hz] at hle hlt
  have hwz : |(z - n * β * I).im| < width b / 2 := by
    rw [show (z - n * β * I).im = z.im - n * β.re by simp, abs_of_nonneg (by linarith)]
    linarith
  have key := exp_faddeevPhiLog_mul_neg hb hwz
  have h2 : exp (π * I * (z - n * β * I) ^ 2) *
      exp (-(2 * π * β * (n * z - n ^ 2 / 2 * β * I))) = exp (π * I * z ^ 2) := by
    rw [← exp_add]
    congr 1
    linear_combination (-2 * π * n * β * z + π * I * n ^ 2 * β ^ 2) * I_sq
  rw [show -(z - n * β * I) = -z + n * β * I by ring] at key
  rw [← h2, ← mul_assoc (exp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12)), ← key]
  have h3 := exp_ne_zero (faddeevPhiLog b (-z + n * β * I))
  have h4 := exp_ne_zero (-(2 * π * β * (n * z - n ^ 2 / 2 * β * I)))
  field_simp

end FurtherTheorems.StateIntegral
