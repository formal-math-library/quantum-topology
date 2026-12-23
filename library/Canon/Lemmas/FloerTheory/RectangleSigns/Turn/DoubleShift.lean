/-
The displacement of two turns between translations in the band at one height.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.BandPath

/-!
# The displacement of two turns

Turned twice, a change of the height is again the same change of the height.  The translations in
the band that read it before and after differ by the composite of the displacements of the two
turns, in which the band at the dual height drops out.  It is smooth off the two punctures,
vanishes to the first order near both, and far in the strip it is vertical up to a term that decays
exponentially.

## Main definitions

* `FloerTheory.RectangleSigns.doubleShift`: the displacement.

## Main results

* `FloerTheory.RectangleSigns.turnRate_mul_dual`: the rates of the two turns multiply to one.
* `FloerTheory.RectangleSigns.doubleShift_eq`: the displacement from those of the two turns.
* `FloerTheory.RectangleSigns.exists_doubleShift_zero`,
  `FloerTheory.RectangleSigns.exists_doubleShift_height`,
  `FloerTheory.RectangleSigns.exists_doubleShift_far`: the displacement in the four ends.
-/

open Complex Set Filter HeegaardFloer FloerAnalysis
open scoped Real Topology ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

/-- The time of the twice turned point, as a function of the point `e` of the half plane. -/
def doubleTime (k : ℝ) (e : ℂ) : ℝ :=
  turnedTime (dualHeight k) (1 - (Real.exp (-(π * k)) : ℂ) / e)

/-- The displacement of two turns as a function of the point `e` of the half plane. -/
def doubleShiftFactor (k : ℝ) (e : ℂ) : ℂ :=
  (rectangleBandWeight k (-Real.log ‖e‖ / π) : ℂ) - 1 +
    (turnRate k : ℂ) * ((Real.exp (π * k) : ℂ) * e - 1) *
      (1 - (1 - e⁻¹) * (rectangleBandWeight k (doubleTime k e) : ℂ))

/-- The displacement of two turns at a point of the strip. -/
def doubleShift (k : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  equivRealProdCLM (I * doubleShiftFactor k (cornerExp 0 (equivRealProdCLM.symm x)))

variable {k : ℝ}

/-- The rates of the two turns multiply to one. -/
theorem turnRate_mul_dual (hk : 0 < k) : turnRate k * turnRate (dualHeight k) = 1 := by
  have ha : 0 < 1 - Real.exp (-(π * k)) := sub_pos.2 (exp_neg_pi_mul_lt_one hk)
  have hd := Real.exp_neg (π * dualHeight k)
  rw [exp_neg_dualHeight hk] at hd
  have he : Real.exp (π * k) - 1 ≠ 0 :=
    sub_ne_zero.2 (Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hk)).ne'
  have hm : Real.exp (π * k) * Real.exp (-(π * k)) = 1 := by rw [← Real.exp_add]; simp
  rw [turnRate, turnRate, ← inv_inv (Real.exp (π * dualHeight k)), ← hd, ← mul_inv]
  refine inv_eq_one.2 ?_
  field_simp
  linear_combination hm

/-- The multiplication of the plane in the coordinates of the strip. -/
theorem planeMul_equivRealProd (a z : ℂ) :
    planeMul a (equivRealProdCLM z) = equivRealProdCLM (a * z) := by
  simp only [planeMul, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, mul_comm]

/-- **The displacement from those of the two turns.** -/
theorem doubleShift_eq (hk : 0 < k) {x : ℝ × ℝ} (hx : x ∈ openStrip) :
    doubleShift k x = turnShift k x - turnRate k •
      planeMul (turnDeriv k (equivRealProdCLM.symm x))⁻¹
        (turnShift (dualHeight k) (holoMap (turnStrip k) x)) := by
  set z := equivRealProdCLM.symm x with hz_def
  have hz : z ∈ complexStrip := by
    simpa [hz_def, complexStrip, equivRealProdCLM_symm_apply, openStrip] using hx.1
  have hE := sub_ne_zero.1 (cornerExp_sub_one_ne_zero (c := k) hz)
  set e := cornerExp 0 z with he
  have hne : e ≠ 0 := Complex.exp_ne_zero _
  set a : ℂ := (Real.exp (-(π * k)) : ℂ) with ha
  have he₁ : cornerExp 0 (equivRealProdCLM.symm (holoMap (turnStrip k) x)) = 1 - a / e := by
    rw [holoMap, ContinuousLinearEquiv.symm_apply_apply, cornerExp_zero_turnStrip hE,
      cornerExp_eq_mul k, mul_inv, ← ofReal_inv, ← Real.exp_neg, ← div_eq_mul_inv]
  have hr' : ((turnRate (dualHeight k) : ℝ) : ℂ) *
      ((Real.exp (π * dualHeight k) : ℂ) * (1 - a / e) - 1) = 1 - e⁻¹ := by
    have h0 : 0 < 1 - Real.exp (-(π * k)) := sub_pos.2 (exp_neg_pi_mul_lt_one hk)
    have hd := Real.exp_neg (π * dualHeight k)
    rw [exp_neg_dualHeight hk] at hd
    have hA : (Real.exp (π * dualHeight k) : ℂ) = (1 - a)⁻¹ := by
      rw [ha, ← ofReal_one, ← ofReal_sub, ← ofReal_inv, hd, inv_inv]
    have hB : ((turnRate (dualHeight k) : ℝ) : ℂ) = ((1 - a)⁻¹ - 1)⁻¹ := by
      rw [turnRate, ofReal_inv, ofReal_sub, ofReal_one, hA]
    have h1 : (1 : ℂ) - a ≠ 0 := by
      rw [ha, ← ofReal_one, ← ofReal_sub, ofReal_ne_zero]; exact h0.ne'
    have h2 : a ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
    rw [hA, hB, show (1 - a)⁻¹ - 1 = a / (1 - a) by field_simp; ring]
    field_simp
    ring
  have hturn : (turnDeriv k z)⁻¹ = (Real.exp (π * k) : ℂ) * e - 1 := by
    rw [turnDeriv_eq_inv hE, inv_inv, cornerExp_eq_mul k]
  rw [doubleShift, turnShift, turnShift, he₁, ← hz_def, ← he, hturn, planeMul_equivRealProd,
    ← map_smul, ← map_sub]
  refine congrArg _ ?_
  rw [shiftFactor, shiftFactor, doubleShiftFactor, doubleTime, dualHeight_dualHeight hk,
    real_smul, ← ha]
  push_cast [-Complex.ofReal_exp]
  have hτ : (-Real.log ‖(1 : ℂ) - a / e‖ / π : ℝ) = turnedTime k e := rfl
  rw [hτ]
  linear_combination (I * ((turnRate k : ℂ) * ((Real.exp (π * k) : ℂ) * e - 1) *
    (rectangleBandWeight k (turnedTime (dualHeight k) (1 - a / e)) : ℂ))) * hr'

/-- It is tangent to the edges. -/
theorem doubleShift_fst_eq_zero {x : ℝ × ℝ} (he : x.1 = 0 ∨ x.1 = 1) :
    (doubleShift k x).1 = 0 := by
  have him : (cornerExp 0 (equivRealProdCLM.symm x)).im = 0 := by
    rw [cornerExp, Complex.exp_im]
    rcases he with h | h <;> simp [equivRealProdCLM_symm_apply, h]
  simp [doubleShift, doubleShiftFactor, equivRealProdCLM_apply, him, -Complex.ofReal_exp]

/-- It is smooth off the two punctures. -/
theorem contDiffAt_doubleShift (hk : 0 < k) {x : ℝ × ℝ}
    (h0 : cornerExp 0 (equivRealProdCLM.symm x) ≠ 1)
    (hx : cornerExp k (equivRealProdCLM.symm x) ≠ 1) : ContDiffAt ℝ ∞ (doubleShift k) x := by
  set a : ℂ := (Real.exp (-(π * k)) : ℂ) with ha
  set a' : ℂ := (Real.exp (-(π * dualHeight k)) : ℂ) with ha'
  have haa : a' = 1 - a := by rw [ha', exp_neg_dualHeight hk, ha, ofReal_sub, ofReal_one]
  set e := fun y : ℝ × ℝ => cornerExp 0 (equivRealProdCLM.symm y)
  have hexp : ContDiff ℂ ∞ fun z : ℂ => cornerExp 0 z :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).cexp
  have he : ContDiffAt ℝ ∞ e x :=
    ((hexp.restrict_scalars ℝ).comp equivRealProdCLM.symm.contDiff).contDiffAt
  have hne : e x ≠ 0 := Complex.exp_ne_zero _
  have h1 : 1 - a / e x ≠ 0 := fun h => hx (by
    rw [cornerExp_eq_mul k]
    rw [sub_eq_zero, eq_div_iff hne, one_mul] at h
    rw [show cornerExp 0 (equivRealProdCLM.symm x) = e x from rfl, h, ha, ← ofReal_mul,
      ← Real.exp_add]
    simp)
  have h2 : 1 - a' / (1 - a / e x) ≠ 0 := fun h => h0 (by
    rw [sub_eq_zero, eq_div_iff h1, one_mul, haa, sub_right_inj, div_eq_iff hne] at h
    exact mul_left_cancel₀ (show a ≠ 0 from ofReal_ne_zero.2 (Real.exp_pos _).ne')
      (by rw [mul_one]; exact h.symm))
  have hdiv : ∀ (c : ℂ) {f : ℝ × ℝ → ℂ}, ContDiffAt ℝ ∞ f x → f x ≠ 0 →
      ContDiffAt ℝ ∞ (fun y => 1 - c / f y) x := fun c f hf hf0 =>
    (contDiffAt_const.sub (contDiffAt_const.mul (hf.inv hf0))).congr_of_eventuallyEq
      (Eventually.of_forall fun y => congrArg (1 - ·) (div_eq_mul_inv c (f y)))
  have hf := hdiv a' (hdiv a he hne) h1
  have h₁ : ContDiffAt ℝ ∞ (fun y => -Real.log ‖e y‖ / π) x :=
    (((he.norm ℂ hne).log (norm_ne_zero_iff.2 hne)).neg).div_const π
  have h₂ : ContDiffAt ℝ ∞ (fun y => doubleTime k (e y)) x :=
    (((hf.norm ℂ h2).log (norm_ne_zero_iff.2 h2)).neg).div_const π
  refine equivRealProdCLM.contDiff.contDiffAt.comp x (contDiffAt_const.mul ?_)
  exact ((ofRealCLM.contDiff.contDiffAt.comp x (contDiff_bandWeight.contDiffAt.comp x h₁)).sub
    contDiffAt_const).add ((contDiffAt_const.mul ((contDiffAt_const.mul he).sub
      contDiffAt_const)).mul (contDiffAt_const.sub ((contDiffAt_const.sub (he.inv hne)).mul
        (ofRealCLM.contDiff.contDiffAt.comp x (contDiff_bandWeight.contDiffAt.comp x h₂)))))

/-- A negative log of a norm at least one is at most zero. -/
theorem neg_log_norm_div_le {w : ℂ} (h : 1 ≤ ‖w‖) : -Real.log ‖w‖ / π ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Real.log_nonneg h)) Real.pi_pos.le

/-- **Near the origin it vanishes to the first order.** -/
theorem exists_doubleShift_zero (hk : 0 < k) :
    ∃ ε > 0, ∀ x : ℝ × ℝ, cornerSize 0 (equivRealProdCLM.symm x) ≤ ε →
      doubleShift k x = equivRealProdCLM (I * ((turnRate k * Real.exp (π * k) : ℝ) *
        (cornerExp 0 (equivRealProdCLM.symm x) - 1))) := by
  set a : ℂ := (Real.exp (-(π * k)) : ℂ) with ha
  set a' : ℂ := (Real.exp (-(π * dualHeight k)) : ℂ) with ha'
  have haa : a' = 1 - a := by rw [ha', exp_neg_dualHeight hk, ha, ofReal_sub, ofReal_one]
  have h0 : a' ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have h₁ : ∀ᶠ e : ℂ in 𝓝 1, -Real.log ‖e‖ / π ≤ k / 4 :=
    ((((continuous_norm.continuousAt.log (by simp)).neg).div_const π :
      ContinuousAt (fun e : ℂ => -Real.log ‖e‖ / π) 1)).eventually_le_const
        (by simpa using show 0 < k / 4 by linarith)
  have hc : ContinuousAt (fun e : ℂ => ‖1 - a' / (1 - a / e)‖) 1 :=
    (continuousAt_const.sub (continuousAt_const.div
      (continuousAt_const.sub (continuousAt_const.div continuousAt_id one_ne_zero))
      (by show (1 : ℂ) - a / 1 ≠ 0; rw [div_one, ← haa]; exact h0))).norm
  have h₂ : ∀ᶠ e : ℂ in 𝓝 1, ‖1 - a' / (1 - a / e)‖ < Real.exp (-(π * (3 * k))) :=
    hc.eventually_lt_const (by simp [← haa, div_self h0, Real.exp_pos])
  obtain ⟨ε, hε, hp⟩ := exists_cornerSize_of_eventually (c := 0)
    (p := fun e => -Real.log ‖e‖ / π ≤ k / 4 ∧
      ‖1 - a' / (1 - a / e)‖ < Real.exp (-(π * (3 * k)))) (by simpa using h₁.and h₂)
  refine ⟨ε, hε, fun x hx => ?_⟩
  obtain ⟨p₁, p₂⟩ := hp x hx
  set e := cornerExp 0 (equivRealProdCLM.symm x)
  have hw : rectangleBandWeight k (doubleTime k e) = 0 := by
    refine bandWeight_eq_zero hk ?_
    rw [doubleTime, turnedTime, ← ha, ← ha']
    rcases (norm_nonneg (1 - a' / (1 - a / e))).eq_or_lt with h | h
    · left
      rw [← h]
      simp
      linarith
    · right
      have h4 := Real.log_lt_log h p₂
      rw [Real.log_exp] at h4
      rw [le_div_iff₀ Real.pi_pos]
      linarith
  rw [doubleShift, doubleShiftFactor, bandWeight_eq_zero hk (Or.inl p₁), hw]
  congr 2
  have he : Real.exp (π * k) - 1 ≠ 0 := sub_ne_zero.2
    (Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hk)).ne'
  have h2 : (turnRate k : ℂ) * ((Real.exp (π * k) : ℂ) - 1) = 1 := by
    exact_mod_cast (inv_mul_cancel₀ he : turnRate k * (Real.exp (π * k) - 1) = 1)
  push_cast [-Complex.ofReal_exp]
  linear_combination h2

/-- **Near the puncture at the height it vanishes to the first order.** -/
theorem exists_doubleShift_height (hk : 0 < k) :
    ∃ ε > 0, ∀ x : ℝ × ℝ, cornerSize k (equivRealProdCLM.symm x) ≤ ε →
      doubleShift k x = equivRealProdCLM
        (I * ((turnRate k : ℂ) * (cornerExp k (equivRealProdCLM.symm x) - 1))) := by
  set a : ℂ := ((Real.exp (-(π * k)) : ℝ) : ℂ) with ha
  set a' : ℂ := (Real.exp (-(π * dualHeight k)) : ℂ) with ha'
  have ha0 : a ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have h₁ : ∀ᶠ e : ℂ in 𝓝 a, -Real.log ‖e‖ / π ∈ Icc (k / 2) (2 * k) := by
    have hc : ContinuousAt (fun e : ℂ => -Real.log ‖e‖ / π) a :=
      ((continuous_norm.continuousAt.log (norm_ne_zero_iff.2 ha0)).neg).div_const π
    refine hc.eventually (Icc_mem_nhds ?_ ?_) <;>
      simp only [ha] <;> rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        Real.log_exp, neg_neg, mul_div_cancel_left₀ _ Real.pi_ne_zero] <;> linarith
  have h₂ : ∀ᶠ e : ℂ in 𝓝 a, ‖1 - a / e‖ < ‖a'‖ / 2 := by
    have hc : ContinuousAt (fun e : ℂ => ‖1 - a / e‖) a :=
      (continuousAt_const.sub (continuousAt_const.div continuousAt_id ha0)).norm
    exact hc.eventually_lt_const (by simp [div_self ha0, ha'])
  obtain ⟨ε, hε, hp⟩ := exists_cornerSize_of_eventually (c := k)
    (p := fun e => -Real.log ‖e‖ / π ∈ Icc (k / 2) (2 * k) ∧ ‖1 - a / e‖ < ‖a'‖ / 2) (h₁.and h₂)
  refine ⟨ε, hε, fun x hx => ?_⟩
  obtain ⟨p₁, p₂⟩ := hp x hx
  have hw : rectangleBandWeight k (doubleTime k (cornerExp 0 (equivRealProdCLM.symm x))) = 0 := by
    refine bandWeight_eq_zero hk (Or.inl ?_)
    rw [doubleTime, turnedTime, ← ha, ← ha']
    refine (neg_log_norm_div_le ?_).trans (by linarith)
    set e₁ := 1 - a / cornerExp 0 (equivRealProdCLM.symm x)
    rcases eq_or_ne e₁ 0 with h | h
    · simp [h]
    have h3 : 2 ≤ ‖a' / e₁‖ := by
      rw [norm_div, le_div_iff₀ (norm_pos_iff.2 h)]
      linarith
    have := norm_sub_norm_le (a' / e₁) 1
    rw [norm_one] at this
    rw [norm_sub_rev]
    linarith
  rw [doubleShift, doubleShiftFactor, bandWeight_eq_one hk p₁, hw, cornerExp_eq_mul k]
  congr 2
  push_cast [-Complex.ofReal_exp]
  ring

/-- **Far in the strip it is vertical** up to a term that decays exponentially. -/
theorem exists_doubleShift_far (hk : 0 < k) :
    ∃ N B : ℝ, ∀ x : ℝ × ℝ, N ≤ |x.2| → ‖doubleShift k x‖ ≤ B ∧
      |(doubleShift k x).1| ≤ B * Real.exp (-(π * |x.2|)) := by
  set a : ℂ := ((Real.exp (-(π * k)) : ℝ) : ℂ) with ha
  set a' : ℂ := (Real.exp (-(π * dualHeight k)) : ℂ) with ha'
  have ha0 : a ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have haa : a' = 1 - a := by rw [ha', exp_neg_dualHeight hk, ha, ofReal_sub, ofReal_one]
  have h₁ : ∀ᶠ e : ℂ in 𝓝 0, Real.exp (-(π * (k / 4))) < ‖1 - a' * (e / (e - a))‖ := by
    have hc : ContinuousAt (fun e : ℂ => ‖1 - a' * (e / (e - a))‖) 0 :=
      (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.div
        (continuousAt_id.sub continuousAt_const) (by simp)))).norm
    exact hc.eventually_const_lt (by simp [Real.pi_pos, hk])
  have h₂ : ∀ᶠ u : ℂ in 𝓝 0, -Real.log ‖1 - a' / (1 - a * u)‖ / π ∈ Icc (k / 2) (2 * k) := by
    have hv : ‖1 - a' / (1 - a * 0)‖ = Real.exp (-(π * k)) := by
      rw [mul_zero, sub_zero, div_one, haa, sub_sub_cancel, ha, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    have hc : ContinuousAt (fun u : ℂ => -Real.log ‖1 - a' / (1 - a * u)‖ / π) 0 :=
      (((continuousAt_const.sub (continuousAt_const.div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
        (by simp))).norm.log
          (by show ‖1 - a' / (1 - a * 0)‖ ≠ 0; rw [hv]; exact (Real.exp_pos _).ne')).neg).div_const
        π
    refine hc.eventually (Icc_mem_nhds ?_ ?_) <;>
      beta_reduce <;>
      rw [hv, Real.log_exp, neg_neg, mul_div_cancel_left₀ _ Real.pi_ne_zero] <;> linarith
  obtain ⟨δ₁, hδ₁, hp₁⟩ := Metric.eventually_nhds_iff.1 h₁
  obtain ⟨δ₂, hδ₂, hp₂⟩ := Metric.eventually_nhds_iff.1 h₂
  set δ := min (min δ₁ δ₂) (Real.exp (-(π * (3 * k)))) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (Real.exp_pos _)
  set r := turnRate k
  have hr : 0 < r := turnRate_pos hk
  set E := Real.exp (π * k) with hE
  have hrE : r * (E - 1) = 1 := inv_mul_cancel₀ (sub_ne_zero.2
    (Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos hk)).ne')
  have hrE' : (r : ℂ) * ((E : ℂ) - 1) = 1 := by exact_mod_cast hrE
  refine ⟨-Real.log δ / π + 1, 1 + r + r * E, fun x hx => ?_⟩
  set e := cornerExp 0 (equivRealProdCLM.symm x) with he
  have hn : ‖e‖ = Real.exp (-(π * x.2)) := by
    rw [he, cornerExp, Complex.norm_exp]
    simp [equivRealProdCLM_symm_apply]
  have hsmall : Real.exp (-(π * |x.2|)) < δ := by
    rw [← Real.exp_log hδ]
    refine Real.exp_lt_exp.2 ?_
    have : -Real.log δ / π < |x.2| := by linarith
    rw [div_lt_iff₀ Real.pi_pos] at this
    linarith
  have hexp1 : Real.exp (-(π * |x.2|)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg Real.pi_pos.le (abs_nonneg _)))
  have hδ3 : 3 * k ≤ |x.2| := by
    have := Real.exp_lt_exp.1 (hsmall.trans_le (min_le_right _ _))
    nlinarith [Real.pi_pos]
  have hzero : ∀ {A c : ℝ} {G : ℂ}, |A| ≤ 1 + r → |c| ≤ r * E →
      ‖G‖ ≤ Real.exp (-(π * |x.2|)) → doubleShiftFactor k e = (A : ℂ) + (c : ℂ) * G →
      ‖doubleShift k x‖ ≤ 1 + r + r * E ∧
        |(doubleShift k x).1| ≤ (1 + r + r * E) * Real.exp (-(π * |x.2|)) := by
    intro A c G hA hc hG hF
    rw [doubleShift, ← he, hF, equivRealProdCLM_apply, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs, show (I * ((A : ℂ) + (c : ℂ) * G)).re = -(c * G.im) by simp,
      show (I * ((A : ℂ) + (c : ℂ) * G)).im = A + c * G.re by simp]
    have him : |c * G.im| ≤ r * E * Real.exp (-(π * |x.2|)) := by
      rw [abs_mul]
      exact mul_le_mul hc ((abs_im_le_norm G).trans hG) (abs_nonneg _) ((abs_nonneg c).trans hc)
    have hre : |c * G.re| ≤ r * E := by
      rw [abs_mul]
      exact (mul_le_mul hc ((abs_re_le_norm G).trans (hG.trans hexp1)) (abs_nonneg _)
        ((abs_nonneg c).trans hc)).trans_eq (mul_one _)
    refine ⟨max_le ?_ ((abs_add_le _ _).trans (add_le_add hA hre)), ?_⟩
    · rw [abs_neg]
      nlinarith [mul_pos hr (Real.exp_pos (π * k))]
    · rw [abs_neg]
      nlinarith [Real.exp_pos (-(π * |x.2|))]
  rcases le_or_gt 0 x.2 with hs | hs
  · rw [abs_of_nonneg hs] at hδ3
    have hlt : ‖e‖ < δ := by rwa [hn, ← abs_of_nonneg hs]
    have hne : e ≠ 0 := Complex.exp_ne_zero _
    have hea : e - a ≠ 0 := sub_ne_zero.2 fun h => by
      have h1 : Real.exp (-(π * k)) < Real.exp (-(π * (3 * k))) := by
        have := hlt.trans_le (min_le_right _ _)
        rwa [h, ha, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at this
      nlinarith [Real.exp_lt_exp.1 h1, Real.pi_pos]
    have hw : rectangleBandWeight k (doubleTime k e) = 0 := by
      refine bandWeight_eq_zero hk (Or.inl ?_)
      have h := hp₁ (y := e) (by
        rw [dist_zero_right]; exact hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      rw [doubleTime, turnedTime, ← ha, ← ha', show a' / (1 - a / e) = a' * (e / (e - a)) by
        field_simp]
      have h4 := Real.log_lt_log (Real.exp_pos _) h
      rw [Real.log_exp] at h4
      rw [div_le_iff₀ Real.pi_pos]
      linarith
    refine hzero (A := -(1 + r)) (c := r * E) (G := e) (by rw [abs_neg, abs_of_pos (by linarith)])
      (by rw [abs_of_pos (mul_pos hr (Real.exp_pos _))]) (by rw [hn, abs_of_nonneg hs]) ?_
    rw [doubleShiftFactor, hw,
      show -Real.log ‖e‖ / π = x.2 from neg_log_norm_cornerExp_zero x,
      bandWeight_eq_zero hk (Or.inr hδ3)]
    push_cast [-Complex.ofReal_exp]
    ring
  · rw [abs_of_neg hs] at hδ3
    have hne : e ≠ 0 := Complex.exp_ne_zero _
    have hlt : ‖e⁻¹‖ < δ := by
      rw [norm_inv, hn, ← Real.exp_neg, neg_neg]
      rwa [abs_of_neg hs, mul_neg, neg_neg] at hsmall
    have hw : rectangleBandWeight k (doubleTime k e) = 1 := by
      refine bandWeight_eq_one hk ?_
      rw [doubleTime, turnedTime, ← ha, ← ha', div_eq_mul_inv a e]
      exact hp₂ (y := e⁻¹) (by
        rw [dist_zero_right]; exact hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    refine hzero (A := r) (c := -r) (G := e⁻¹) (by rw [abs_of_pos hr]; linarith)
      (by rw [abs_neg, abs_of_pos hr]; nlinarith [Real.one_le_exp (mul_pos Real.pi_pos hk).le])
      (by rw [norm_inv, hn, ← Real.exp_neg, neg_neg, abs_of_neg hs, mul_neg, neg_neg]) ?_
    rw [doubleShiftFactor, hw,
      show -Real.log ‖e‖ / π = x.2 from neg_log_norm_cornerExp_zero x,
      bandWeight_eq_zero hk (Or.inl (by linarith))]
    push_cast [-Complex.ofReal_exp]
    field_simp
    linear_combination e * hrE'

end FloerTheory.RectangleSigns

end
