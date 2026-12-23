/-
The turn of a rectangle late in the upper end is nearly a half turn of the strip.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Ends

/-!
# The turn near the upper end

Late in the upper end of the height `k` the turn is, up to an error that tends to zero, the half
turn `(s, t) ↦ (1 - s, k - t)`, and its derivative is nearly `-1`.  The turned time is never less
than one below the smaller of zero and `k - t`.

## Main results

* `FloerTheory.RectangleSigns.exists_turnStrip_near`: the half turn.
* `FloerTheory.RectangleSigns.sub_one_le_turnStrip_snd`: the bound from below on the turned time.
-/

open Complex Set Metric Filter FloerAnalysis
open FloerAnalysis.Punctured
open scoped Real Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {k : ℝ} {x : ℝ × ℝ}

/-- The turned point as a point of the half plane, times the point itself. -/
theorem cornerExp_turnStrip_mul (hx : x ∈ puncturedStrip ({0, k} : Finset ℝ)) :
    cornerExp 0 (equivRealProdCLM.symm (holoMap (turnStrip k) x)) *
        cornerExp k (equivRealProdCLM.symm x) = cornerExp k (equivRealProdCLM.symm x) - 1 := by
  rw [holoMap, ContinuousLinearEquiv.symm_apply_apply,
    cornerExp_zero_turnStrip (cornerExp_ne_one_of_mem hx (by simp)), sub_mul, one_mul,
    inv_mul_cancel₀ (show cornerExp k (equivRealProdCLM.symm x) ≠ 0 from Complex.exp_ne_zero _)]

/-- The time of a turned point. -/
theorem turnStrip_snd (hx : x ∈ puncturedStrip ({0, k} : Finset ℝ)) :
    (holoMap (turnStrip k) x).2 =
      k - x.2 - Real.log ‖cornerExp k (equivRealProdCLM.symm x) - 1‖ / π := by
  have h := congrArg norm (cornerExp_turnStrip_mul hx)
  rw [norm_mul, norm_cornerExp_prod, norm_cornerExp_prod, ← Real.exp_add] at h
  rw [← h, Real.log_exp]
  field_simp
  ring

/-- **The turned time from below.** -/
theorem sub_one_le_turnStrip_snd (hx : x ∈ puncturedStrip ({0, k} : Finset ℝ)) :
    min 0 (k - x.2) - 1 ≤ (holoMap (turnStrip k) x).2 := by
  set E := cornerExp k (equivRealProdCLM.symm x)
  have hne : 0 < ‖E - 1‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 (cornerExp_ne_one_of_mem hx (by simp)))
  have hle : ‖E - 1‖ ≤ 2 * Real.exp (max 0 (-(π * (x.2 - k)))) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_cornerExp_prod]
    linarith [Real.exp_le_exp.2 (le_max_right 0 (-(π * (x.2 - k)))),
      Real.one_le_exp (le_max_left 0 (-(π * (x.2 - k))))]
  have hlog := Real.log_le_log hne hle
  rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at hlog
  rw [turnStrip_snd hx]
  have hπ := Real.pi_gt_three
  have h2 := Real.log_two_lt_d9
  rcases le_total 0 (k - x.2) with h | h
  · rw [min_eq_left h]
    rw [max_eq_right (show (0 : ℝ) ≤ -(π * (x.2 - k)) by nlinarith)] at hlog
    have : Real.log ‖E - 1‖ / π ≤ 1 + (k - x.2) := by
      rw [div_le_iff₀ Real.pi_pos]
      nlinarith
    linarith
  · rw [min_eq_right h]
    rw [max_eq_left (show -(π * (x.2 - k)) ≤ 0 by nlinarith)] at hlog
    have : Real.log ‖E - 1‖ / π ≤ 1 := by
      rw [div_le_iff₀ Real.pi_pos]
      linarith
    linarith

/-- The cosine of the angle of a turned point is that of the half turned point up to twice the
modulus of the point of the half plane. -/
theorem abs_cos_turnStrip_sub_le (hx : x ∈ puncturedStrip ({0, k} : Finset ℝ)) :
    |Real.cos (π * (holoMap (turnStrip k) x).1) - Real.cos (π * (1 - x.1))| ≤
      2 * ‖cornerExp k (equivRealProdCLM.symm x)‖ := by
  set y := holoMap (turnStrip k) x
  set E := cornerExp k (equivRealProdCLM.symm x) with hE
  set w := cexp ((-(π * x.1) : ℝ) * I) with hw
  have hw1 : ‖w‖ = 1 := norm_exp_ofReal_mul_I _
  have hy : cornerExp 0 (equivRealProdCLM.symm y) =
      (Real.exp (-(π * y.2)) : ℂ) * cexp ((π * y.1 : ℝ) * I) := by
    rw [cornerExp_eq]
    simp [equivRealProdCLM_symm_apply]
  have hEw : E * w = (‖E‖ : ℂ) := by
    rw [hE, norm_cornerExp_prod, cornerExp_eq, hw, mul_assoc, ← Complex.exp_add]
    simp [equivRealProdCLM_symm_apply]
  have key : (‖E - 1‖ : ℂ) * cexp ((π * y.1 : ℝ) * I) = (E - 1) * w := by
    rw [← cornerExp_turnStrip_mul hx, norm_mul, hy, norm_mul, norm_exp_ofReal_mul_I, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_one, mul_assoc _ E w, hEw, ofReal_mul]
    ring
  have hre := congrArg Complex.re key
  rw [re_ofReal_mul, exp_ofReal_mul_I_re, sub_mul, one_mul, Complex.sub_re] at hre
  have h1 : Real.cos (π * (1 - x.1)) = -w.re := by
    rw [hw, exp_ofReal_mul_I_re, Real.cos_neg, mul_sub, mul_one, Real.cos_pi_sub]
  have h2 : |(E * w).re| ≤ ‖E‖ :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hw1, mul_one])
  have h3 : |‖E - 1‖ - 1| ≤ ‖E‖ := by
    simpa [norm_sub_rev] using abs_norm_sub_norm_le (E - 1) (-1)
  have h5 : |(‖E - 1‖ - 1) * Real.cos (π * y.1)| ≤ ‖E‖ := (abs_mul _ _).trans_le
    ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans h3)
  rw [h1]
  rw [abs_le] at h2 h5 ⊢
  constructor <;> linarith [h2.1, h2.2, h5.1, h5.2]

/-- **Late in the upper end the turn is nearly the half turn**, with derivative nearly `-1`. -/
theorem exists_turnStrip_near (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ L, ∀ x ∈ puncturedStrip ({0, k} : Finset ℝ), L ≤ x.2 →
      ‖holoMap (turnStrip k) x - (1 - x.1, k - x.2)‖ ≤ ε ∧
        ‖turnDeriv k (equivRealProdCLM.symm x) + 1‖ ≤ ε := by
  obtain ⟨δ, hδ, hcos⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      Real.continuous_arccos.continuousOn) (π * ε) (mul_pos Real.pi_pos hε)
  set η := min (min (1 / 2) (ε / 2)) (δ / 3)
  have hη : 0 < η := lt_min (lt_min (by norm_num) (half_pos hε)) (by positivity)
  refine ⟨k - Real.log η / π, fun x hx hL => ?_⟩
  set E := cornerExp k (equivRealProdCLM.symm x) with hE
  have hEn : ‖E‖ ≤ η := by
    rw [hE, norm_cornerExp_prod, ← Real.exp_log hη, Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left (show -(Real.log η / π) ≤ x.2 - k by linarith)
      Real.pi_pos.le
    rw [mul_neg, mul_div_cancel₀ _ Real.pi_pos.ne'] at h
    linarith
  have hη1 : η ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ δ / 3 := min_le_right _ _
  have hne : 0 < ‖E - 1‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 (cornerExp_ne_one_of_mem hx (by simp)))
  have habs : |‖E - 1‖ - 1| ≤ ‖E‖ := by
    simpa [norm_sub_rev] using abs_norm_sub_norm_le (E - 1) (-1)
  rw [abs_le] at habs
  refine ⟨(Prod.norm_def _).trans_le (max_le ?_ ?_), ?_⟩
  · set y := holoMap (turnStrip k) x
    have hy := (mapsTo_turnStrip_puncturedStrip hk hx).1.1
    have hx1 := hx.1.1
    have hac : ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 → Real.arccos (Real.cos (π * s)) = π * s := fun s hs =>
      Real.arccos_cos (mul_nonneg Real.pi_pos.le hs.1)
        (mul_le_of_le_one_right Real.pi_pos.le hs.2)
    have h := hcos _ (Real.cos_mem_Icc (π * y.1)) _ (Real.cos_mem_Icc (π * (1 - x.1))) (by
      rw [Real.dist_eq]
      exact (abs_cos_turnStrip_sub_le hx).trans_lt (by linarith))
    rw [Real.dist_eq, hac _ hy, hac _ ⟨by linarith [hx1.2], by linarith [hx1.1]⟩, ← mul_sub,
      abs_mul, abs_of_pos Real.pi_pos] at h
    simpa using (lt_of_mul_lt_mul_left h Real.pi_pos.le).le
  · simp only [Prod.snd_sub, turnStrip_snd hx, sub_sub_cancel_left, Real.norm_eq_abs, abs_neg,
      abs_div, abs_of_pos Real.pi_pos]
    rw [div_le_iff₀ Real.pi_pos]
    have h1 := Real.log_le_sub_one_of_pos hne
    have h2 := Real.one_sub_inv_le_log_of_pos hne
    have h3 : ‖E - 1‖⁻¹ ≤ 1 + 2 * ‖E‖ := by
      rw [inv_le_iff_one_le_mul₀' hne]
      nlinarith [norm_nonneg E]
    rw [abs_le]
    constructor <;> nlinarith [Real.pi_gt_three, norm_nonneg E]
  · rw [turnDeriv, show -(1 + cornerDeriv k (equivRealProdCLM.symm x)) + 1 =
      -cornerDeriv k (equivRealProdCLM.symm x) by ring, norm_neg, cornerDeriv, norm_div,
      ← hE, norm_sub_rev 1 E, div_le_iff₀ hne]
    nlinarith [norm_nonneg E]

end FloerTheory.RectangleSigns

end
