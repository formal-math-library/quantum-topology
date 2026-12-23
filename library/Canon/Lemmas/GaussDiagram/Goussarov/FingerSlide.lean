import Canon.Lemmas.GaussDiagram.Goussarov.FingerChart
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The slide of a strand along an arc

In the chart along an arc the strand through the first crossing is pushed along the axis, past
the second crossing.  During the slide it meets the rest of the curve only on the arc and on the
strand at its end, and at the end of the slide it crosses the arc once and that strand twice.

## Main definitions

* `GaussWord.profile₀`: the shape of the finger.
* `GaussWord.FingerShape.curve`: the curves of the slide.

## Main results

* `GaussWord.FingerShape.curve_meet`: the double points during the slide.
* `GaussWord.FingerShape.crossSign_cross`: the signs of the two new crossings.
-/

open scoped ContDiff Topology
open Set Filter Diagram

namespace GaussWord

/-- The shape of the finger: a smooth bump of height one on `|δ| < e`. -/
noncomputable def profile₀ (e δ : ℝ) : ℝ := Real.exp 1 * expNegInvGlue (1 - (δ / e) ^ 2)

section Profile

variable {e δ : ℝ}

/-- The bump is smooth. -/
theorem contDiff_profile₀ (e : ℝ) : ContDiff ℝ ∞ (profile₀ e) :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (by fun_prop))

/-- The bump is not negative. -/
theorem profile₀_nonneg (e δ : ℝ) : 0 ≤ profile₀ e δ :=
  mul_nonneg (Real.exp_pos _).le (expNegInvGlue.nonneg _)

/-- Off its interval the bump vanishes. -/
theorem profile₀_eq_zero (he : 0 < e) (h : e ≤ |δ|) : profile₀ e δ = 0 := by
  have : 1 ≤ (δ / e) ^ 2 := by
    rw [← sq_abs, abs_div, abs_of_pos he]
    exact one_le_pow₀ ((one_le_div₀ he).2 h)
  simp [profile₀, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 this)]

/-- The exponent of the bump is positive on its interval. -/
theorem one_sub_sq_pos (he : 0 < e) (h : |δ| < e) : 0 < 1 - (δ / e) ^ 2 := by
  have : |δ / e| < 1 := by rwa [abs_div, abs_of_pos he, div_lt_one he]
  nlinarith [sq_abs (δ / e), abs_nonneg (δ / e)]

/-- The bump on its interval. -/
theorem profile₀_eq_exp (he : 0 < e) (h : |δ| < e) :
    profile₀ e δ = Real.exp (1 - (1 - (δ / e) ^ 2)⁻¹) := by
  rw [profile₀, expNegInvGlue, if_neg (not_le.2 (one_sub_sq_pos he h)), ← Real.exp_add,
    ← sub_eq_add_neg]

/-- The bump is at most one. -/
theorem profile₀_le_one (he : 0 < e) : profile₀ e δ ≤ 1 := by
  rcases lt_or_ge |δ| e with h | h
  · rw [profile₀_eq_exp he h, Real.exp_le_one_iff]
    have hp := one_sub_sq_pos he h
    have h1 : (1 - (δ / e) ^ 2) ≤ 1 := sub_le_self _ (sq_nonneg _)
    linarith [(one_le_inv₀ hp).2 h1]
  · simp [profile₀_eq_zero he h]

/-- At the centre the bump is one. -/
theorem profile₀_zero (he : 0 < e) : profile₀ e 0 = 1 := by
  simp [profile₀_eq_exp he (show |(0 : ℝ)| < e by rwa [abs_zero])]

/-- The derivative of the bump on its interval. -/
theorem hasDerivAt_profile₀ (he : 0 < e) (h : |δ| < e) :
    HasDerivAt (profile₀ e)
      (-(2 * δ) / (e ^ 2 * (1 - (δ / e) ^ 2) ^ 2) * profile₀ e δ) δ := by
  have hp := one_sub_sq_pos he h
  have h1 : HasDerivAt (fun u => 1 - (u / e) ^ 2) (-(2 * δ / e ^ 2)) δ := by
    have h0 := ((((hasDerivAt_id δ).div_const e).fun_pow 2).const_sub 1)
    simp only [id_eq] at h0
    refine h0.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have h2 := ((h1.inv hp.ne').const_sub 1).exp
  have hev : profile₀ e =ᶠ[𝓝 δ] fun u => Real.exp (1 - (1 - (u / e) ^ 2)⁻¹) :=
    (((continuous_abs.tendsto δ).eventually (eventually_lt_nhds h))).mono fun u hu =>
      profile₀_eq_exp he hu
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  rw [profile₀_eq_exp he h]
  refine h2.congr_deriv ?_
  simp only [Pi.inv_apply]
  generalize 1 - (δ / e) ^ 2 = X
  ring

/-- Where a stretched bump takes the value one. -/
theorem exp_mul_profile₀_eq_one_iff (he : 0 < e) {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) :
    Real.exp (c ^ 2 / (1 - c ^ 2)) * profile₀ e δ = 1 ↔ |δ| = c * e := by
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith
  rcases lt_or_ge |δ| e with h | h
  · have hp := one_sub_sq_pos he h
    have e1 : c ^ 2 / (1 - c ^ 2) = (1 - c ^ 2)⁻¹ - 1 := by field_simp; ring
    rw [profile₀_eq_exp he h, ← Real.exp_add, Real.exp_eq_one_iff, e1]
    constructor
    · intro h0
      have : 1 - (δ / e) ^ 2 = 1 - c ^ 2 := inv_injective (by linarith)
      have : |δ / e| = |c| := sq_eq_sq_iff_abs_eq_abs _ _ |>.1 (by linarith)
      rwa [abs_div, abs_of_pos he, abs_of_nonneg hc, div_eq_iff he.ne'] at this
    · intro h0
      have : (δ / e) ^ 2 = c ^ 2 := by
        rw [← sq_abs, abs_div, abs_of_pos he, h0, mul_div_assoc, div_self he.ne', mul_one]
      rw [this]
      ring
  · simp only [profile₀_eq_zero he h, mul_zero, zero_ne_one, false_iff]
    intro h0
    nlinarith

end Profile

variable {γ : ℝ → EuclideanSpace ℝ (Fin 2)}

/-- A site of a slide with the size of the chart and the shape of the finger. -/
structure FingerShape (F : FingerSite γ) where
  /-- The half width of the chart, and of the moving stretch. -/
  a : ℝ
  /-- The relative place of the new crossings. -/
  c : ℝ
  /-- The width is positive. -/
  pos : 0 < a
  /-- The width is small. -/
  lt_one : a < 1
  /-- Beyond the end of the arc the chart stays within the margin. -/
  mul_lt : a * (F.p - F.s) < F.η
  /-- The moving stretch stays within the margin. -/
  lt_η : a < F.η
  /-- The chart is injective. -/
  injOn : InjOn F.chart (FingerSite.rect a)
  /-- The chart keeps orientation. -/
  det_pos : ∀ v ∈ FingerSite.rect a,
    0 < planeDet (fderiv ℝ F.chart v (1, 0)) (fderiv ℝ F.chart v (0, 1))
  /-- The curve in the chart. -/
  chart_meet : ∀ t v, v ∈ FingerSite.rect a → γ t = F.chart v →
    (v.2 = 0 ∧ t = F.arcParam v.1) ∨ (v.1 = 0 ∧ t = F.q + ((F.z : ℤ) : ℝ) * v.2) ∨
      (v.1 = 1 ∧ t = F.r + ((F.σ : ℤ) : ℝ) * v.2)
  /-- The new crossings are off the middle. -/
  c_pos : 0 < c
  /-- The new crossings are inside. -/
  c_lt : c < 1
  /-- The tip of the finger stays in the chart. -/
  tip_le : Real.exp (c ^ 2 / (1 - c ^ 2)) ≤ 1 + a
  /-- The moving strand is away from the arc. -/
  q_far : ∀ u ∈ Icc (F.s - F.η) (F.p + F.η), F.η ≤ |F.q - u|
  /-- The two crossing strands are apart. -/
  q_far_r : 2 * F.η ≤ |F.q - F.r|

/-- The sign of a unit as a real number has square one. -/
theorem units_mul_self_real (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  exact_mod_cast Int.units_coe_mul_self u

/-- The sign of a unit as a real number has absolute value one. -/
theorem abs_units_real (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

/-- Shapes exist at every site with strands far apart. -/
theorem FingerSite.exists_shape (F : FingerSite γ)
    (h₁ : ∀ u ∈ Icc (F.s - F.η) (F.p + F.η), F.η ≤ |F.q - u|) (h₂ : 2 * F.η ≤ |F.q - F.r|) :
    Nonempty (FingerShape F) := by
  obtain ⟨a, ha, ha1, hm, hη, hi, hd, hc⟩ := F.exists_chart
  have hcont : ContinuousAt (fun c : ℝ => Real.exp (c ^ 2 / (1 - c ^ 2))) 0 := by
    refine Real.continuous_exp.continuousAt.comp ?_
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), Real.exp (c ^ 2 / (1 - c ^ 2)) ≤ 1 + a ∧ c < 1 :=
    nhdsWithin_le_nhds ((hcont.eventually (eventually_le_nhds (by simpa using ha))).and
      (eventually_lt_nhds one_pos))
  obtain ⟨c, ⟨hc1, hc2⟩, hc0⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨⟨a, c, ha, ha1, hm, hη, hi, hd, hc, hc0, hc2, hc1, h₁, h₂⟩⟩

namespace FingerShape

variable {F : FingerSite γ} (S : FingerShape F)

/-- The height of the finger. -/
noncomputable def tip : ℝ := Real.exp (S.c ^ 2 / (1 - S.c ^ 2))

/-- The coordinate across the arc of a parameter of the moving strand. -/
def offset (_ : FingerShape F) (t : ℝ) : ℝ := ((F.z : ℤ) : ℝ) * (t - F.q)

/-- The position in the chart of a point of the moving strand at the stage `u`. -/
noncomputable def place (u t : ℝ) : ℝ × ℝ :=
  (u * S.tip * profile₀ S.a (S.offset t), S.offset t)

/-- The curve at the stage `u` of the slide. -/
noncomputable def curve (u t : ℝ) : EuclideanSpace ℝ (Fin 2) := F.chart (S.place u t)

/-- The end of the moving strand over the arc. -/
noncomputable def tipParam (u : ℝ) : ℝ := F.arcParam (u * S.tip)

/-- The curves depend smoothly on the stage and the parameter. -/
theorem contDiff_curve : ContDiff ℝ ∞ fun v : ℝ × ℝ => S.curve v.1 v.2 := by
  refine F.contDiff_chart.comp ?_
  have hδ : ContDiff ℝ ∞ fun v : ℝ × ℝ => S.offset v.2 := by unfold offset; fun_prop
  exact ((contDiff_fst.mul contDiff_const).mul ((contDiff_profile₀ S.a).comp hδ)).prodMk hδ

/-- The offset has the size of the distance to the crossing. -/
theorem abs_offset (t : ℝ) : |S.offset t| = |t - F.q| := by
  rw [offset, abs_mul, abs_units_real, one_mul]

/-- The parameter is given back by the offset. -/
theorem param_offset (t : ℝ) : F.q + ((F.z : ℤ) : ℝ) * S.offset t = t := by
  rw [offset, ← mul_assoc, units_mul_self_real]
  ring

/-- Off the moving stretch the curve stands still. -/
theorem curve_of_le {u t : ℝ} (h : S.a ≤ |t - F.q|) : S.curve u t = γ t := by
  rw [curve, place, profile₀_eq_zero S.pos (by rwa [abs_offset]), mul_zero, F.chart_left,
    param_offset]

/-- At the first stage the curve is the given one. -/
theorem curve_zero (t : ℝ) : S.curve 0 t = γ t := by
  rw [curve, place, zero_mul, zero_mul, F.chart_left, param_offset]

/-- The height of the finger is at least one. -/
theorem one_lt_tip : 1 < S.tip := by
  refine Real.one_lt_exp_iff.2 (div_pos (by have := S.c_pos; positivity) ?_)
  nlinarith [S.c_pos, S.c_lt]

/-- The moving points stay in the chart. -/
theorem place_mem {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h : |t - F.q| ≤ S.a) :
    S.place u t ∈ FingerSite.rect S.a := by
  have hk : S.tip ≤ 1 + S.a := S.tip_le
  have h0 : 0 ≤ S.tip := (zero_le_one.trans S.one_lt_tip.le)
  have hp := profile₀_nonneg S.a (S.offset t)
  have hp1 := profile₀_le_one (δ := S.offset t) S.pos
  refine ⟨⟨?_, ?_⟩, abs_le.1 (by rwa [place, abs_offset])⟩
  · exact (neg_nonpos.2 S.pos.le).trans (mul_nonneg (mul_nonneg hu.1 h0) hp)
  · calc u * S.tip * profile₀ S.a (S.offset t) ≤ 1 * S.tip * 1 := by
          gcongr; exact hu.2
      _ ≤ 1 + S.a := by linarith

/-- The end over the arc lies within the margin. -/
theorem tipParam_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    S.tipParam u ∈ Icc F.s (F.p + F.η) := by
  have h := S.place_mem (t := F.q) hu (by simpa using S.pos.le)
  have e : (S.place u F.q).1 = u * S.tip := by simp [place, offset, profile₀_zero S.pos]
  obtain ⟨⟨-, h2⟩, -⟩ := h
  rw [e] at h2
  have hps : 0 < F.p - F.s := sub_pos.2 F.lt
  have h0 : 0 ≤ u * S.tip := mul_nonneg hu.1 (zero_le_one.trans S.one_lt_tip.le)
  constructor <;> unfold tipParam FingerSite.arcParam <;> nlinarith [S.mul_lt]

/-- The final end over the arc is just after the second crossing. -/
theorem lt_tipParam_one : F.p < S.tipParam 1 := by
  have hps : 0 < F.p - F.s := sub_pos.2 F.lt
  unfold tipParam FingerSite.arcParam
  nlinarith [S.one_lt_tip]

/-- The margin of the arc stands still. -/
theorem le_abs_of_mem {t : ℝ} (h : t ∈ Icc (F.s - F.η) (F.p + F.η)) : S.a ≤ |t - F.q| := by
  rw [abs_sub_comm]
  exact S.lt_η.le.trans (S.q_far t h)

/-- The strand at the end of the arc stands still near the crossing. -/
theorem lt_abs_near_r {δ : ℝ} (h : |δ| ≤ S.a) :
    S.a < |F.r + ((F.σ : ℤ) : ℝ) * δ - F.q| := by
  have h1 := abs_sub_abs_le_abs_sub (F.r - F.q) (-(((F.σ : ℤ) : ℝ) * δ))
  rw [abs_neg, abs_mul, abs_units_real, one_mul, sub_neg_eq_add, abs_sub_comm F.r] at h1
  rw [show F.r + ((F.σ : ℤ) : ℝ) * δ - F.q = F.r - F.q + ((F.σ : ℤ) : ℝ) * δ by ring]
  linarith [S.q_far_r, S.lt_η]

/-- The double points of the moving stretch. -/
theorem curve_meet {u s t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hs : |s - F.q| < S.a) (hst : s ≠ t) :
    S.curve u s = S.curve u t ↔ S.a ≤ |t - F.q| ∧
      ((s = F.q ∧ t = S.tipParam u) ∨
        (u * S.tip * profile₀ S.a (S.offset s) = 1 ∧
          t = F.r + ((F.σ : ℤ) : ℝ) * S.offset s)) := by
  constructor
  · intro h
    rcases lt_or_ge |t - F.q| S.a with ht | ht
    · refine absurd ?_ hst
      have := congrArg Prod.snd
        (S.injOn (S.place_mem hu hs.le) (S.place_mem hu ht.le) h)
      rw [← S.param_offset s, ← S.param_offset t, show S.offset s = S.offset t from this]
    refine ⟨ht, ?_⟩
    rw [S.curve_of_le ht] at h
    rcases S.chart_meet t _ (S.place_mem hu hs.le) h.symm with ⟨h1, h2⟩ | ⟨-, h2⟩ | ⟨h1, h2⟩
    · have hsq : s = F.q := by
        have := S.param_offset s
        rw [show S.offset s = 0 from h1] at this
        simpa using this.symm
      subst hsq
      refine .inl ⟨rfl, ?_⟩
      simpa [place, tipParam, offset, profile₀_zero S.pos] using h2
    · refine absurd ?_ hst
      rw [h2]
      exact (S.param_offset s).symm
    · exact .inr ⟨h1, h2⟩
  · rintro ⟨ht, ⟨rfl, rfl⟩ | ⟨h1, rfl⟩⟩ <;> rw [S.curve_of_le ht]
    · rw [tipParam, ← F.chart_axis]
      simp [curve, place, offset, profile₀_zero S.pos]
    · rw [← F.chart_right]
      simp [curve, place, h1]

/-- Away from the moving stretch the curve is the given one nearby. -/
theorem deriv_curve_of_lt {u t : ℝ} (h : S.a < |t - F.q|) :
    deriv (S.curve u) t = deriv γ t := by
  refine Filter.EventuallyEq.deriv_eq ?_
  have hc : Continuous fun t : ℝ => |t - F.q| := by fun_prop
  exact ((hc.tendsto t).eventually (eventually_gt_nhds h)).mono fun x hx => S.curve_of_le hx.le

/-- The velocity of a moving point in the chart. -/
theorem deriv_curve (u t : ℝ) :
    deriv (S.curve u) t = fderiv ℝ F.chart (S.place u t)
      (u * S.tip * (deriv (profile₀ S.a) (S.offset t) * ((F.z : ℤ) : ℝ)), ((F.z : ℤ) : ℝ)) := by
  have hδ : HasDerivAt S.offset ((F.z : ℤ) : ℝ) t := by
    unfold offset
    simpa using ((hasDerivAt_id t).sub_const F.q).const_mul ((F.z : ℤ) : ℝ)
  have hp : HasDerivAt (fun t => profile₀ S.a (S.offset t))
      (deriv (profile₀ S.a) (S.offset t) * ((F.z : ℤ) : ℝ)) t :=
    (((contDiff_profile₀ S.a).differentiable (by simp)) _).hasDerivAt.comp t hδ
  have hpl : HasDerivAt (S.place u)
      (u * S.tip * (deriv (profile₀ S.a) (S.offset t) * ((F.z : ℤ) : ℝ)), ((F.z : ℤ) : ℝ)) t :=
    (hp.const_mul (u * S.tip)).prodMk hδ
  exact ((F.contDiff_chart.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hpl).deriv

/-- The curves are immersed. -/
theorem deriv_curve_ne_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    deriv (S.curve u) t ≠ 0 := by
  rcases lt_or_ge S.a |t - F.q| with h | h
  · rw [S.deriv_curve_of_lt h]
    exact F.deriv_ne_zero t
  intro h0
  rw [deriv_curve] at h0
  set L := fderiv ℝ F.chart (S.place u t)
  set A := u * S.tip * (deriv (profile₀ S.a) (S.offset t) * ((F.z : ℤ) : ℝ))
  have hd := FingerSite.det2_apply L (1, 0) (A, ((F.z : ℤ) : ℝ))
  rw [h0] at hd
  have hpos := S.det_pos _ (S.place_mem hu h)
  have hz : ((F.z : ℤ) : ℝ) ≠ 0 := fun e => by simpa [e] using units_mul_self_real F.z
  simp [planeDet] at hd
  simp [planeDet] at hpos
  linarith

/-- The sign of the area at the crossing over the arc after the slide. -/
theorem det_tip :
    0 < ((F.z : ℤ) : ℝ) * planeDet (deriv γ (S.tipParam 1)) (deriv (S.curve 1) F.q) := by
  have hu : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : deriv (profile₀ S.a) (S.offset F.q) = 0 := by
    rw [(hasDerivAt_profile₀ S.pos (by simpa [offset] using S.pos)).deriv]
    simp [offset]
  have hpl : S.place 1 F.q = (1 * S.tip, 0) := by
    simp [place, offset, profile₀_zero S.pos]
  have hax := (F.fderiv_chart_axis (1 * S.tip)).1
  have hpos := S.det_pos _ (S.place_mem hu (t := F.q) (by simpa using S.pos.le))
  rw [hpl, hax] at hpos
  rw [deriv_curve, h0, hpl, zero_mul, mul_zero,
    show ((0 : ℝ), ((F.z : ℤ) : ℝ)) = ((F.z : ℤ) : ℝ) • ((0 : ℝ), (1 : ℝ)) by simp, map_smul]
  have hz := units_mul_self_real F.z
  have e : ∀ (m : ℝ) X N, m * planeDet X (m • N) = m * m * planeDet X N := fun m X N => by
    simp [planeDet]; ring
  rw [e, hz, one_mul]
  have e' : ∀ (m : ℝ) X N, planeDet (m • X) N = m * planeDet X N := fun m X N => by
    simp [planeDet]; ring
  rw [e'] at hpos
  exact pos_of_mul_pos_right hpos (sub_pos.2 F.lt).le

/-- The parameter on the moving strand of a new crossing, the first for `w = 1`. -/
def cross (w : ℤˣ) : ℝ := F.q - ((w : ℤ) : ℝ) * (S.c * S.a)

/-- The parameter on the other strand of a new crossing. -/
def crossPartner (w : ℤˣ) : ℝ := F.r - ((F.σ * F.z * w : ℤˣ) : ℤ) * (S.c * S.a)

/-- The distance of a new crossing to the middle. -/
theorem abs_cross (w : ℤˣ) : |S.cross w - F.q| = S.c * S.a := by
  rw [cross, show F.q - ((w : ℤ) : ℝ) * (S.c * S.a) - F.q = -(((w : ℤ) : ℝ) * (S.c * S.a)) by
    ring, abs_neg, abs_mul, abs_units_real, one_mul, abs_of_pos (mul_pos S.c_pos S.pos)]

/-- The new crossings are on the moving stretch. -/
theorem abs_cross_lt (w : ℤˣ) : |S.cross w - F.q| < S.a := by
  rw [abs_cross]
  exact mul_lt_of_lt_one_left S.pos S.c_lt

/-- The partner of a new crossing. -/
theorem crossPartner_eq (w : ℤˣ) :
    S.crossPartner w = F.r + ((F.σ : ℤ) : ℝ) * S.offset (S.cross w) := by
  simp [crossPartner, offset, cross]
  ring

/-- The two new crossings are those where the finger reaches the second strand. -/
theorem tip_mul_profile_eq_one_iff (t : ℝ) :
    (1 : ℝ) * S.tip * profile₀ S.a (S.offset t) = 1 ↔ t = S.cross 1 ∨ t = S.cross (-1) := by
  rw [one_mul, tip, exp_mul_profile₀_eq_one_iff S.pos S.c_pos.le S.c_lt, S.abs_offset,
    abs_eq (mul_nonneg S.c_pos.le S.pos.le)]
  simp only [cross, Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg]
  constructor <;> rintro (h | h)
  exacts [.inr (by linarith), .inl (by linarith), .inr (by linarith), .inl (by linarith)]

/-- The signs of the areas at the new crossings. -/
theorem crossSign_cross (w : ℤˣ) : 0 < ((F.σ * w : ℤˣ) : ℤ) *
    planeDet (deriv (S.curve 1) (S.cross w)) (deriv γ (S.crossPartner w)) := by
  have hu : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h := S.abs_cross_lt w
  have h1 : (1 : ℝ) * S.tip * profile₀ S.a (S.offset (S.cross w)) = 1 :=
    (S.tip_mul_profile_eq_one_iff _).2 (by rcases Int.units_eq_one_or w with rfl | rfl <;> simp)
  have hpl : S.place 1 (S.cross w) = (1, S.offset (S.cross w)) := by
    simp only [place, h1]
  -- the velocity of the second strand
  have hr : fderiv ℝ F.chart (1, S.offset (S.cross w)) (0, 1) =
      ((F.σ : ℤ) : ℝ) • deriv γ (S.crossPartner w) := by
    set δ := S.offset (S.cross w)
    have hl : HasDerivAt (fun h : ℝ => ((1 : ℝ), h)) ((0 : ℝ), (1 : ℝ)) δ :=
      (hasDerivAt_const δ 1).prodMk (hasDerivAt_id δ)
    have a1 := ((F.contDiff_chart.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt δ hl
    simp only [Function.comp_def, F.chart_right] at a1
    refine a1.unique ?_
    have hin : HasDerivAt (fun h => F.r + ((F.σ : ℤ) : ℝ) * h) ((F.σ : ℤ) : ℝ) δ := by
      simpa using ((hasDerivAt_id δ).const_mul ((F.σ : ℤ) : ℝ)).const_add F.r
    rw [S.crossPartner_eq w]
    exact HasDerivAt.scomp δ (h := fun h => F.r + ((F.σ : ℤ) : ℝ) * h)
      (g₁ := γ) ((F.contDiff.differentiable (by simp) _).hasDerivAt) hin
  have hδ : |S.offset (S.cross w)| < S.a := by rwa [S.abs_offset]
  have hpos := S.det_pos _ (S.place_mem hu h.le)
  rw [hpl, hr] at hpos
  rw [deriv_curve, hpl, (hasDerivAt_profile₀ S.pos hδ).deriv]
  set L := fderiv ℝ F.chart (1, S.offset (S.cross w))
  set D := S.a ^ 2 * (1 - (S.offset (S.cross w) / S.a) ^ 2) ^ 2
  set P := profile₀ S.a (S.offset (S.cross w))
  have hσ := units_mul_self_real F.σ
  have hz := units_mul_self_real F.z
  have hw := units_mul_self_real w
  have hD : 0 < D := by
    have := one_sub_sq_pos S.pos hδ
    have := S.pos
    positivity
  have hoff : S.offset (S.cross w) = -(((F.z : ℤ) : ℝ) * ((w : ℤ) : ℝ)) * (S.c * S.a) := by
    simp [offset, cross]
    ring
  set A := (1 : ℝ) * S.tip * (-(2 * S.offset (S.cross w)) / D * P * ((F.z : ℤ) : ℝ)) with hA
  have hTP : S.tip * P = 1 := by simpa using h1
  have hA' : A * ((w : ℤ) : ℝ) = 2 * (S.c * S.a) / D := by
    rw [hA, hoff]
    calc _ = 2 * (S.c * S.a) / D * (S.tip * P) *
          (((F.z : ℤ) : ℝ) * ((F.z : ℤ) : ℝ)) * (((w : ℤ) : ℝ) * ((w : ℤ) : ℝ)) := by ring
      _ = _ := by rw [hTP, hz, hw]; ring
  have e := FingerSite.det2_apply L (A, ((F.z : ℤ) : ℝ)) (0, 1)
  rw [hr] at e
  have e2 : ∀ (m : ℝ) X N, planeDet X (m • N) = m * planeDet X N := fun m X N => by
    simp [planeDet]; ring
  simp only [e2] at e hpos
  have key : ((F.σ * w : ℤˣ) : ℤ) * planeDet (L (A, ((F.z : ℤ) : ℝ))) (deriv γ (S.crossPartner w)) =
      A * ((w : ℤ) : ℝ) * (((F.σ : ℤ) : ℝ) *
        planeDet (L (1, 0)) (deriv γ (S.crossPartner w))) := by
    rw [Units.val_mul, Int.cast_mul]
    simp only [mul_one, mul_zero, sub_zero] at e
    linear_combination ((w : ℤ) : ℝ) * e
  rw [key, hA']
  exact mul_pos (div_pos (mul_pos two_pos (mul_pos S.c_pos S.pos)) hD) hpos

/-- The curves are the line far out. -/
theorem curve_eq_line : ∃ R, ∀ u t, R ≤ |t| → S.curve u t = !₂[t, 0] := by
  obtain ⟨R, hR⟩ := F.eq_line
  refine ⟨max R (|F.q| + S.a), fun u t ht => ?_⟩
  rw [S.curve_of_le ?_, hR t ((le_max_left _ _).trans ht)]
  linarith [(le_max_right R _).trans ht, abs_sub_abs_le_abs_sub t F.q]

end FingerShape

end GaussWord
