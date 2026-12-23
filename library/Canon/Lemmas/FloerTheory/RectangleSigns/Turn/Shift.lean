/-
The displacement between the translations in the bands at a height and at the dual height.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Points
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandEquation

/-!
# The displacement of the turn

A change of the height is read at a height by a translation in the band there and at the dual
height by one in the band there.  Under the turn the two differ by a vertical displacement, an
explicit function of the point of the half plane.  It is smooth off the puncture at the height and
vanishes near it; far in the strip it is the translation down, and near the origin it vanishes to
the first order.

## Main definitions

* `FloerTheory.RectangleSigns.turnRate`: minus the derivative of the dual height.
* `FloerTheory.RectangleSigns.turnShift`: the displacement.

## Main results

* `FloerTheory.RectangleSigns.hasDerivAt_dualHeight`: the derivative of the dual height.
* `FloerTheory.RectangleSigns.turnShift_eq`: the displacement from the two translations.
* `FloerTheory.RectangleSigns.exists_turnShift_far`, `FloerTheory.RectangleSigns.exists_turnShift_zero`,
  `FloerTheory.RectangleSigns.exists_turnShift_height`: the displacement in the four ends.
-/

open Complex Set Filter HeegaardFloer FloerAnalysis
open FloerAnalysis.Punctured
open scoped Real Topology ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

/-- Minus the derivative of the dual height. -/
def turnRate (k : ℝ) : ℝ :=
  (Real.exp (π * k) - 1)⁻¹

/-- The turned time as a function of the point `e` of the half plane. -/
def turnedTime (k : ℝ) (e : ℂ) : ℝ :=
  -Real.log ‖1 - (Real.exp (-(π * k)) : ℂ) / e‖ / π

/-- The displacement as a function of the point `e` of the half plane. -/
def shiftFactor (k : ℝ) (e : ℂ) : ℂ :=
  (rectangleBandWeight k (-Real.log ‖e‖ / π) : ℂ) - 1 +
    (turnRate k * rectangleBandWeight (dualHeight k) (turnedTime k e) : ℝ) *
      ((Real.exp (π * k) : ℂ) * e - 1)

/-- The displacement at a point of the strip. -/
def turnShift (k : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  equivRealProdCLM (I * shiftFactor k (cornerExp 0 (equivRealProdCLM.symm x)))

variable {k : ℝ}

/-- The rate is positive. -/
theorem turnRate_pos (hk : 0 < k) : 0 < turnRate k :=
  inv_pos.2 (sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hk)))

/-- **The derivative of the dual height.** -/
theorem hasDerivAt_dualHeight (hk : 0 < k) : HasDerivAt dualHeight (-turnRate k) k := by
  have hlt := sub_pos.2 (exp_neg_pi_mul_lt_one hk)
  have h := ((((((hasDerivAt_id k).const_mul π).neg).exp).const_sub 1).log hlt.ne').neg.div_const π
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => rfl)
  have he : Real.exp (π * k) ≠ 1 :=
    (Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hk)).ne'
  have h0 := Real.exp_ne_zero (π * k)
  have h1 := sub_ne_zero.2 he
  simp only [id, turnRate, mul_one, Pi.neg_apply, Real.exp_neg]
  field_simp

/-- The derivative of the turn in closed form. -/
theorem turnDeriv_eq_inv {z : ℂ} (hz : cornerExp k z ≠ 1) :
    turnDeriv k z = (cornerExp k z - 1)⁻¹ := by
  have h1 : cornerExp k z - 1 ≠ 0 := sub_ne_zero.2 hz
  have h2 : 1 - cornerExp k z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  rw [turnDeriv, cornerDeriv]
  field_simp
  ring

/-- The modulus of the point of the half plane at the origin gives the time. -/
theorem neg_log_norm_cornerExp_zero (x : ℝ × ℝ) :
    -Real.log ‖cornerExp 0 (equivRealProdCLM.symm x)‖ / π = x.2 := by
  rw [cornerExp, Complex.norm_exp, Real.log_exp]
  simp [equivRealProdCLM_symm_apply]

/-- At a turned point the turned time is the time there. -/
theorem turnedTime_cornerExp {x : ℝ × ℝ}
    (hx : cornerExp k (equivRealProdCLM.symm x) ≠ 1) :
    turnedTime k (cornerExp 0 (equivRealProdCLM.symm x)) = (holoMap (turnStrip k) x).2 := by
  conv_rhs => rw [← neg_log_norm_cornerExp_zero (holoMap (turnStrip k) x)]
  rw [turnedTime, holoMap, ContinuousLinearEquiv.symm_apply_apply, cornerExp_zero_turnStrip hx,
    cornerExp_eq_mul k, mul_inv, ← ofReal_inv, ← Real.exp_neg, ← div_eq_mul_inv]

/-- **The displacement from the two translations.** -/
theorem turnShift_eq {x : ℝ × ℝ} (hx : cornerExp k (equivRealProdCLM.symm x) ≠ 1) :
    turnShift k x = (0, rectangleBandWeight k x.2 - 1) +
      turnRate k • planeMul (turnDeriv k (equivRealProdCLM.symm x))⁻¹
        (0, rectangleBandWeight (dualHeight k) (holoMap (turnStrip k) x).2) := by
  rw [turnShift, shiftFactor, neg_log_norm_cornerExp_zero, turnedTime_cornerExp hx,
    turnDeriv_eq_inv hx, inv_inv, cornerExp_eq_mul k]
  refine equivRealProdCLM.symm.injective ?_
  rw [ContinuousLinearEquiv.symm_apply_apply]
  simp [equivRealProdCLM_symm_apply, planeMul_apply]
  refine Complex.ext ?_ ?_ <;> simp <;> ring

/-- It is tangent to the edges. -/
theorem turnShift_fst_eq_zero {x : ℝ × ℝ} (he : x.1 = 0 ∨ x.1 = 1) : (turnShift k x).1 = 0 := by
  have him : (cornerExp 0 (equivRealProdCLM.symm x)).im = 0 := by
    rw [cornerExp, Complex.exp_im]
    rcases he with h | h <;> simp [equivRealProdCLM_symm_apply, h]
  simp [turnShift, shiftFactor, equivRealProdCLM_apply, him, -Complex.ofReal_exp]

/-- It is smooth off the puncture at the height. -/
theorem contDiffAt_turnShift {x : ℝ × ℝ} (hx : cornerExp k (equivRealProdCLM.symm x) ≠ 1) :
    ContDiffAt ℝ ∞ (turnShift k) x := by
  set e := fun y : ℝ × ℝ => cornerExp 0 (equivRealProdCLM.symm y)
  have hexp : ContDiff ℂ ∞ fun z : ℂ => cornerExp 0 z :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).cexp
  have he : ContDiffAt ℝ ∞ e x :=
    ((hexp.restrict_scalars ℝ).comp equivRealProdCLM.symm.contDiff).contDiffAt
  have hne : e x ≠ 0 := Complex.exp_ne_zero _
  have hone : 1 - (Real.exp (-(π * k)) : ℂ) / e x ≠ 0 := fun h => hx (by
    rw [cornerExp_eq_mul k]
    rw [sub_eq_zero, eq_div_iff hne, one_mul] at h
    rw [show cornerExp 0 (equivRealProdCLM.symm x) = e x from rfl, h, ← ofReal_mul,
      ← Real.exp_add]
    simp)
  have h₁ : ContDiffAt ℝ ∞ (fun y => -Real.log ‖e y‖ / π) x :=
    (((he.norm ℂ hne).log (norm_ne_zero_iff.2 hne)).neg).div_const π
  have h₂ : ContDiffAt ℝ ∞ (fun y => turnedTime k (e y)) x := by
    have hf : ContDiffAt ℝ ∞ (fun y => 1 - (Real.exp (-(π * k)) : ℂ) / e y) x :=
      contDiffAt_const.sub (contDiffAt_const.mul (he.inv hne) |>.congr_of_eventuallyEq
        (Eventually.of_forall fun y => div_eq_mul_inv _ _))
    exact (((hf.norm ℂ hone).log (norm_ne_zero_iff.2 hone)).neg).div_const π
  refine equivRealProdCLM.contDiff.contDiffAt.comp x (contDiffAt_const.mul ?_)
  exact ((ofRealCLM.contDiff.contDiffAt.comp x (contDiff_bandWeight.contDiffAt.comp x h₁)).sub
    contDiffAt_const).add ((ofRealCLM.contDiff.contDiffAt.comp x
      (contDiffAt_const.mul (contDiff_bandWeight.contDiffAt.comp x h₂))).mul
        ((contDiffAt_const.mul he).sub contDiffAt_const))

/-- Near zero and near infinity of the half plane the displacement is the translation down. -/
theorem shiftFactor_eq_neg_one (hk : 0 < k) {e : ℂ}
    (h₁ : -Real.log ‖e‖ / π ≤ k / 4 ∨ 3 * k ≤ -Real.log ‖e‖ / π)
    (h₂ : turnedTime k e ≤ dualHeight k / 4 ∨ 3 * dualHeight k ≤ turnedTime k e) :
    shiftFactor k e = -1 := by
  simp [shiftFactor, bandWeight_eq_zero hk h₁, bandWeight_eq_zero (dualHeight_pos hk) h₂]

/-- **Far in the strip it is the translation down.** -/
theorem exists_turnShift_far (hk : 0 < k) :
    ∃ N : ℝ, ∀ x : ℝ × ℝ, N ≤ |x.2| → turnShift k x = (0, -1) := by
  set a := Real.exp (-(π * k)) with ha
  have hh := dualHeight_pos hk
  have ha0 : 0 < a := Real.exp_pos _
  set q := 1 - Real.exp (-(π * (dualHeight k / 4))) with hq
  have hq0 : 0 < q := sub_pos.2 (exp_neg_pi_mul_lt_one (by linarith))
  refine ⟨max (3 * k) (max (k + 1) (Real.log (a / q) / π)), fun x hx => ?_⟩
  obtain ⟨hk3, hk1, hl⟩ := max_le_iff.1 hx |>.imp_right max_le_iff.1
  set e := cornerExp 0 (equivRealProdCLM.symm x) with he
  have hn : ‖e‖ = Real.exp (-(π * x.2)) := by
    rw [he, cornerExp, Complex.norm_exp]
    simp [equivRealProdCLM_symm_apply]
  have hne : e ≠ 0 := Complex.exp_ne_zero _
  have hdiv : ‖(a : ℂ) / e‖ = a * Real.exp (π * x.2) := by
    rw [norm_div, hn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0, Real.exp_neg,
      div_inv_eq_mul]
  rw [turnShift, ← he, shiftFactor_eq_neg_one hk ?_ (Or.inl ?_)]
  · simp [equivRealProdCLM_apply]
  · rw [he, neg_log_norm_cornerExp_zero]
    rcases abs_choice x.2 with h | h <;> rw [h] at hk3
    · exact Or.inr hk3
    · exact Or.inl (by linarith)
  · rw [turnedTime, ← ha, div_le_iff₀ Real.pi_pos, neg_le]
    rcases abs_choice x.2 with h | h <;> rw [h] at hk1 hl
    · have h2 : 2 ≤ ‖(a : ℂ) / e‖ := by
        rw [hdiv, ha, ← Real.exp_add]
        refine le_trans ?_ (Real.exp_le_exp.2 (show π ≤ -(π * k) + π * x.2 by
          nlinarith [Real.pi_pos]))
        linarith [Real.add_one_le_exp π, Real.pi_gt_three]
      refine le_trans ?_ (Real.log_nonneg ?_)
      · nlinarith [Real.pi_pos]
      · have := norm_sub_norm_le ((a : ℂ) / e) 1
        rw [norm_one] at this
        rw [norm_sub_rev]
        linarith
    · have h2 : ‖(a : ℂ) / e‖ ≤ q := by
        rw [hdiv, ← le_div_iff₀' ha0]
        refine (Real.exp_le_exp.2 (show π * x.2 ≤ -Real.log (a / q) from ?_)).trans ?_
        · rw [div_le_iff₀ Real.pi_pos] at hl
          linarith
        · rw [Real.exp_neg, Real.exp_log (div_pos ha0 hq0), inv_div]
      have h3 : Real.exp (-(π * (dualHeight k / 4))) ≤ ‖1 - (a : ℂ) / e‖ := by
        have := norm_sub_norm_le (1 : ℂ) ((a : ℂ) / e)
        rw [norm_one] at this
        linarith
      have h4 := Real.log_le_log (Real.exp_pos _) h3
      rw [Real.log_exp] at h4
      linarith

/-- The point of the half plane deep at a puncture. -/
theorem norm_cornerExp_sub_le {c : ℝ} {x : ℝ × ℝ} {η : ℝ} (hη : 0 ≤ η)
    (h : cornerSize c (equivRealProdCLM.symm x) ≤ η ^ 2) :
    ‖cornerExp 0 (equivRealProdCLM.symm x) - (Real.exp (-(π * c)) : ℂ)‖ ≤
      Real.exp (-(π * c)) * η := by
  have hn : ‖cornerExp c (equivRealProdCLM.symm x) - 1‖ ≤ η := by
    rw [cornerSize, normSq_eq_norm_sq] at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hη two_ne_zero).1 h
  have he : cornerExp 0 (equivRealProdCLM.symm x) - (Real.exp (-(π * c)) : ℂ) =
      (Real.exp (-(π * c)) : ℂ) * (cornerExp c (equivRealProdCLM.symm x) - 1) := by
    rw [cornerExp_eq_mul c, mul_sub, mul_one, ← mul_assoc, ← ofReal_mul, ← Real.exp_add]
    simp
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le

/-- A property of the half plane near a puncture holds deep there. -/
theorem exists_cornerSize_of_eventually {c : ℝ} {p : ℂ → Prop}
    (h : ∀ᶠ e in 𝓝 ((Real.exp (-(π * c)) : ℝ) : ℂ), p e) :
    ∃ ε > 0, ∀ x : ℝ × ℝ, cornerSize c (equivRealProdCLM.symm x) ≤ ε →
      p (cornerExp 0 (equivRealProdCLM.symm x)) := by
  obtain ⟨r, hr, hp⟩ := Metric.eventually_nhds_iff.1 h
  have hc := Real.exp_pos (-(π * c))
  refine ⟨(r / 2 / Real.exp (-(π * c))) ^ 2, by positivity, fun x hx => hp ?_⟩
  rw [dist_eq_norm]
  refine (norm_cornerExp_sub_le (by positivity) hx).trans_lt ?_
  field_simp
  linarith

/-- **Near the origin it vanishes to the first order.** -/
theorem exists_turnShift_zero (hk : 0 < k) :
    ∃ ε > 0, ∀ x : ℝ × ℝ, cornerSize 0 (equivRealProdCLM.symm x) ≤ ε →
      turnShift k x = equivRealProdCLM (I * ((turnRate k * Real.exp (π * k) : ℝ) *
        (cornerExp 0 (equivRealProdCLM.symm x) - 1))) := by
  have hh := dualHeight_pos hk
  have ha := exp_neg_pi_mul_lt_one hk
  have h₁ : ∀ᶠ e : ℂ in 𝓝 1, -Real.log ‖e‖ / π ≤ k / 4 := by
    have hc : ContinuousAt (fun e : ℂ => -Real.log ‖e‖ / π) 1 :=
      ((continuous_norm.continuousAt.log (by simp)).neg).div_const π
    refine (hc.eventually_le_const ?_)
    simpa using show 0 < k / 4 by linarith
  have h₂ : ∀ᶠ e : ℂ in 𝓝 1, turnedTime k e ∈ Icc (dualHeight k / 2) (2 * dualHeight k) := by
    have hn : ‖1 - (Real.exp (-(π * k)) : ℂ) / 1‖ = 1 - Real.exp (-(π * k)) := by
      rw [div_one, ← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (sub_pos.2 ha)]
    have hc : ContinuousAt (turnedTime k) 1 := by
      refine ((ContinuousAt.log ?_ ?_).neg).div_const π
      · exact (continuousAt_const.sub (continuousAt_const.div continuousAt_id one_ne_zero)).norm
      · rw [hn]
        exact (sub_pos.2 ha).ne'
    refine hc.eventually (Icc_mem_nhds ?_ ?_) <;>
      rw [turnedTime, hn, ← exp_neg_dualHeight hk, Real.log_exp, neg_neg,
        mul_div_cancel_left₀ _ Real.pi_ne_zero] <;> linarith
  obtain ⟨ε, hε, hp⟩ := exists_cornerSize_of_eventually (c := 0)
    (p := fun e => -Real.log ‖e‖ / π ≤ k / 4 ∧
      turnedTime k e ∈ Icc (dualHeight k / 2) (2 * dualHeight k))
    (by simpa using h₁.and h₂)
  refine ⟨ε, hε, fun x hx => ?_⟩
  obtain ⟨p₁, p₂⟩ := hp x hx
  rw [turnShift, shiftFactor, bandWeight_eq_zero hk (Or.inl p₁), bandWeight_eq_one hh p₂]
  congr 2
  have he : Real.exp (π * k) - 1 ≠ 0 := sub_ne_zero.2
    (Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hk)).ne'
  have h1 : turnRate k * (Real.exp (π * k) - 1) = 1 := inv_mul_cancel₀ he
  have h2 : (turnRate k : ℂ) * ((Real.exp (π * k) : ℂ) - 1) = 1 := by exact_mod_cast h1
  push_cast [-Complex.ofReal_exp]
  linear_combination h2

/-- **Near the puncture at the height it vanishes.** -/
theorem exists_turnShift_height (hk : 0 < k) :
    ∃ ε > 0, ∀ x : ℝ × ℝ, cornerSize k (equivRealProdCLM.symm x) ≤ ε → turnShift k x = 0 := by
  set a : ℂ := ((Real.exp (-(π * k)) : ℝ) : ℂ) with ha
  have hh := dualHeight_pos hk
  have ha0 : a ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have h₁ : ∀ᶠ e : ℂ in 𝓝 a, -Real.log ‖e‖ / π ∈ Icc (k / 2) (2 * k) := by
    have hc : ContinuousAt (fun e : ℂ => -Real.log ‖e‖ / π) a :=
      ((continuous_norm.continuousAt.log (norm_ne_zero_iff.2 ha0)).neg).div_const π
    refine hc.eventually (Icc_mem_nhds ?_ ?_) <;>
      simp only [ha] <;> rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.log_exp,
        neg_neg, mul_div_cancel_left₀ _ Real.pi_ne_zero] <;> linarith
  have h₂ : ∀ᶠ e : ℂ in 𝓝 a, ‖1 - a / e‖ < Real.exp (-(π * (3 * dualHeight k))) := by
    have hc : ContinuousAt (fun e : ℂ => ‖1 - a / e‖) a :=
      (continuousAt_const.sub (continuousAt_const.div continuousAt_id ha0)).norm
    exact hc.eventually_lt_const (by simp [div_self ha0, Real.exp_pos])
  obtain ⟨ε, hε, hp⟩ := exists_cornerSize_of_eventually (c := k)
    (p := fun e => -Real.log ‖e‖ / π ∈ Icc (k / 2) (2 * k) ∧
      ‖1 - a / e‖ < Real.exp (-(π * (3 * dualHeight k)))) (h₁.and h₂)
  refine ⟨ε, hε, fun x hx => ?_⟩
  obtain ⟨p₁, p₂⟩ := hp x hx
  have h0 : rectangleBandWeight (dualHeight k)
      (turnedTime k (cornerExp 0 (equivRealProdCLM.symm x))) = 0 := by
    refine bandWeight_eq_zero hh ?_
    rw [turnedTime]
    rcases (norm_nonneg (1 - a / cornerExp 0 (equivRealProdCLM.symm x))).eq_or_lt with h | h
    · left
      rw [← ha, ← h]
      simp
      linarith
    · right
      have h4 := Real.log_lt_log h p₂
      rw [Real.log_exp] at h4
      rw [← ha, le_div_iff₀ Real.pi_pos]
      linarith
  simp [turnShift, shiftFactor, bandWeight_eq_one hk p₁, h0]

end FloerTheory.RectangleSigns

end
