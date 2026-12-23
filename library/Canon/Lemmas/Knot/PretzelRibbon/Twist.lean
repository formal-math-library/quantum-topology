/-
The twist and the depth of the symmetric position of `P(p, r, -p)`.
-/
import Canon.Lemmas.Knot.PretzelRibbon.PlaneCurve
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.IntermediateValue

/-!
# The twist and the depth along the plane curve

The twist fraction climbs smoothly from `0` to `1` while the inner strand of the plane curve passes
the heights between `-η` and `η`, `η = ε / 4`; near `t = 2π` it is a function of the height alone,
with positive derivative where it lies between `0` and `1`.  The depth vanishes on that stretch and
has absolute value `1` at the first passage through each crossing and `3` at the second, with signs
that alternate.

## Main results

* `Knot.PretzelRibbon.contDiff_turnFrac`, `Knot.PretzelRibbon.exists_hasDerivAt_turnFrac`.
* `Knot.PretzelRibbon.midAngle_spec`, `Knot.PretzelRibbon.eq_midAngle`.
* `Knot.PretzelRibbon.depth_crossAngle`, `Knot.PretzelRibbon.depth_eq_zero`.
-/

open Real Set
open scoped ContDiff Topology

noncomputable section

namespace Knot.PretzelRibbon

variable {k n : ℕ}

/-- The smooth transition has a positive derivative between its two constant pieces. -/
theorem exists_hasDerivAt_smoothTransition {w : ℝ} (h0 : 0 < w) (h1 : w < 1) :
    ∃ d, 0 < d ∧ HasDerivAt smoothTransition d w := by
  have h1' : 1 - w ≠ 0 := (sub_pos.2 h1).ne'
  have hf : HasDerivAt (fun x : ℝ => exp (-x⁻¹)) (exp (-w⁻¹) * (w⁻¹) ^ 2) w := by
    have := ((hasDerivAt_inv h0.ne').neg).exp
    refine this.congr_deriv ?_
    simp [inv_pow]
  have hg : HasDerivAt (fun x : ℝ => exp (-(1 - x)⁻¹))
      (-(exp (-(1 - w)⁻¹) * ((1 - w)⁻¹) ^ 2)) w := by
    have := ((((hasDerivAt_id w).const_sub 1).fun_inv h1').neg).exp
    refine this.congr_deriv ?_
    simp [inv_pow]
  set F := exp (-w⁻¹) with hF
  set G := exp (-(1 - w)⁻¹) with hG
  have hFp : 0 < F := exp_pos _
  have hGp : 0 < G := exp_pos _
  refine ⟨_, ?_, (hf.fun_div (hf.fun_add hg) (by positivity)).congr_of_eventuallyEq ?_⟩
  · refine div_pos ?_ (by positivity)
    have e1 : 0 < (w⁻¹) ^ 2 := by positivity
    have e2 : 0 < ((1 - w)⁻¹) ^ 2 := by have := sub_pos.2 h1; positivity
    nlinarith [mul_pos (mul_pos hFp hGp) e1, mul_pos (mul_pos hFp hGp) e2]
  · filter_upwards [Ioo_mem_nhds h0 h1] with x hx
    simp [smoothTransition, expNegInvGlue, not_le.2 hx.1, not_le.2 (sub_pos.2 hx.2)]

/-- The smooth transition is strictly increasing between its two constant pieces. -/
theorem strictMonoOn_smoothTransition : StrictMonoOn smoothTransition (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) smoothTransition.continuous.continuousOn
    fun w hw => ?_
  rw [interior_Icc] at hw
  obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_smoothTransition hw.1 hw.2
  rwa [hd'.deriv]

theorem smoothTransition_mem_Ioo_iff {w : ℝ} :
    smoothTransition w ∈ Ioo 0 1 ↔ w ∈ Ioo 0 1 := by
  constructor
  · rintro ⟨h0, h1⟩
    constructor
    · by_contra h
      exact h0.ne' (smoothTransition.zero_of_nonpos (not_lt.1 h))
    · by_contra h
      exact h1.ne (smoothTransition.one_of_one_le (not_lt.1 h))
  · rintro ⟨h0, h1⟩
    exact ⟨smoothTransition.pos_of_pos h0, smoothTransition.lt_one_of_lt_one h1⟩

/-! ### The twist fraction -/

/-- The half-width of the twisted stretch. -/
def eta (k : ℕ) : ℝ := eps k / 4

/-- The argument of the twist fraction. -/
def turnArg (k : ℕ) (t : ℝ) : ℝ := (z k t + eta k) / (2 * eta k)

/-- The twist fraction. -/
def turnFrac (k : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 2 * π - π / 4 then 0
  else if 2 * π + π / 4 ≤ t then 1 else smoothTransition (turnArg k t)

theorem eta_pos : 0 < eta k := by
  have := eps_pos (k := k)
  unfold eta
  positivity

theorem eta_lt_pi_div_four (hk : 0 < k) : eta k < π / 4 := by
  have := eps_lt_pi_div_four hk
  have := eps_pos (k := k)
  unfold eta
  linarith

theorem turnFrac_eq_zero (hk : 0 < k) {t : ℝ} (h : t ≤ 2 * π - eta k) : turnFrac k t = 0 := by
  have := eta_pos (k := k)
  unfold turnFrac
  split_ifs with h1 h2
  · rfl
  · linarith [pi_pos]
  · refine smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith))
    have hw : |t - 2 * π| ≤ π / 4 := abs_le.2 ⟨by linarith, by linarith⟩
    have hz : z k t ≤ 0 := by
      rw [← z_two_pi (k := k)]
      exact (strictMonoOn_z hk).monotoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (by linarith)
    have := abs_sub_le_abs_z hk hw
    rw [abs_of_nonpos (sub_nonpos.2 (by linarith)), abs_of_nonpos hz] at this
    linarith

theorem turnFrac_eq_one (hk : 0 < k) {t : ℝ} (h : 2 * π + eta k ≤ t) : turnFrac k t = 1 := by
  have := eta_pos (k := k)
  unfold turnFrac
  split_ifs with h1 h2
  · linarith [pi_pos]
  · rfl
  · refine smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 ?_)
    have hw : |t - 2 * π| ≤ π / 4 := abs_le.2 ⟨by linarith, by linarith⟩
    have hz : 0 ≤ z k t := by
      rw [← z_two_pi (k := k)]
      exact (strictMonoOn_z hk).monotoneOn ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
        ⟨by linarith, by linarith⟩ (by linarith)
    have := abs_sub_le_abs_z hk hw
    rw [abs_of_nonneg (sub_nonneg.2 (by linarith)), abs_of_nonneg hz] at this
    linarith

/-- Near `2π` the twist fraction is a function of the height. -/
theorem turnFrac_eq (hk : 0 < k) {t : ℝ} (h : |t - 2 * π| ≤ π / 4) :
    turnFrac k t = smoothTransition (turnArg k t) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have h3 := eta_pos (k := k)
  have he := eta_lt_pi_div_four hk
  have hI : t ∈ Icc (2 * π - π / 4) (2 * π + π / 4) := ⟨by linarith, by linarith⟩
  have hc : 2 * π ∈ Icc (2 * π - π / 4) (2 * π + π / 4) :=
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have habs := abs_sub_le_abs_z hk h
  rcases lt_or_ge (2 * π - π / 4) t with ht | ht
  · rcases lt_or_ge t (2 * π + π / 4) with ht' | ht'
    · rw [turnFrac, if_neg ht.not_ge, if_neg ht'.not_ge]
    · rw [turnFrac_eq_one hk (by linarith), smoothTransition.one_of_one_le]
      have hz := (strictMonoOn_z hk).monotoneOn hc hI (by linarith)
      rw [z_two_pi] at hz
      rw [abs_of_nonneg (show 0 ≤ t - 2 * π by linarith), abs_of_nonneg hz] at habs
      rw [turnArg, one_le_div (by linarith)]
      linarith
  · rw [turnFrac_eq_zero hk (by linarith), smoothTransition.zero_of_nonpos]
    have hz := (strictMonoOn_z hk).monotoneOn hI hc (by linarith)
    rw [z_two_pi] at hz
    rw [abs_of_nonpos (show t - 2 * π ≤ 0 by linarith), abs_of_nonpos hz] at habs
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

theorem contDiff_rho : ContDiff ℝ ∞ (rho k) := by
  unfold rho
  fun_prop

theorem contDiff_z : ContDiff ℝ ∞ (z k) := contDiff_rho.mul contDiff_sin

/-- Near a parameter off the open stretch the twist fraction is constant. -/
theorem eventually_turnFrac_eq (hk : 0 < k) {t : ℝ} (h : eta k ≤ |t - 2 * π|) :
    ∀ᶠ u in 𝓝 t, turnFrac k u = turnFrac k t := by
  have hη := eta_lt_pi_div_four hk
  have hp := eta_pos (k := k)
  rcases h.lt_or_eq with h | h
  · rcases lt_abs.1 h with h | h
    · filter_upwards [eventually_gt_nhds (show 2 * π + eta k < t by linarith)] with u hu
      rw [turnFrac_eq_one hk hu.le, turnFrac_eq_one hk (by linarith)]
    · filter_upwards [eventually_lt_nhds (show t < 2 * π - eta k by linarith)] with u hu
      rw [turnFrac_eq_zero hk hu.le, turnFrac_eq_zero hk (by linarith)]
  have hwin : ∀ᶠ u in 𝓝 t, |u - 2 * π| ≤ π / 4 :=
    ((continuous_id.sub continuous_const).abs.tendsto t).eventually
      (eventually_le_nhds (by show |t - 2 * π| < π / 4; rw [← h]; exact hη))
  have hc : 2 * π ∈ Icc (2 * π - π / 4) (2 * π + π / 4) :=
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  rcases abs_eq hp.le |>.1 h.symm with h' | h'
  · have ht := strictMonoOn_z_sub_id hk hc ⟨by linarith, by linarith⟩ (show 2 * π < t by linarith)
    simp only [z_two_pi] at ht
    filter_upwards [hwin, contDiff_z.continuous.continuousAt.eventually
      (eventually_gt_nhds (show eta k < z k t by linarith))] with u hu hzu
    rw [turnFrac_eq_one hk (show 2 * π + eta k ≤ t by linarith), turnFrac_eq hk hu,
      turnArg, smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))]
  · have ht := strictMonoOn_z_sub_id hk ⟨by linarith, by linarith⟩ hc (show t < 2 * π by linarith)
    simp only [z_two_pi] at ht
    filter_upwards [hwin, contDiff_z.continuous.continuousAt.eventually
      (eventually_lt_nhds (show z k t < -eta k by linarith))] with u hu hzu
    rw [turnFrac_eq_zero hk (show t ≤ 2 * π - eta k by linarith), turnFrac_eq hk hu,
      turnArg, smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]

/-- The twist fraction is smooth. -/
theorem contDiff_turnFrac (hk : 0 < k) : ContDiff ℝ ∞ (turnFrac k) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have he := eta_lt_pi_div_four hk
  have h3 := eta_pos (k := k)
  rcases lt_or_ge t (2 * π - eta k) with h | h
  · exact contDiffAt_const.congr_of_eventuallyEq
      ((eventually_lt_nhds h).mono fun s hs => turnFrac_eq_zero hk hs.le)
  rcases lt_or_ge (2 * π + eta k) t with h' | h'
  · exact contDiffAt_const.congr_of_eventuallyEq
      ((eventually_gt_nhds h').mono fun s hs => turnFrac_eq_one hk hs.le)
  have hsm : ContDiff ℝ ∞ fun s => smoothTransition (turnArg k s) :=
    smoothTransition.contDiff.comp ((contDiff_z.add contDiff_const).div_const _)
  refine hsm.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show 2 * π - π / 4 < t by linarith)
    (show t < 2 * π + π / 4 by linarith)] with s hs
  exact turnFrac_eq hk (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)

/-- Where the twist fraction lies strictly between `0` and `1` it is on the stretch. -/
theorem abs_lt_of_turnFrac_mem (hk : 0 < k) {t : ℝ} (h : turnFrac k t ∈ Ioo 0 1) :
    |t - 2 * π| < eta k := by
  refine abs_lt.2 ⟨?_, ?_⟩
  · by_contra hn
    exact h.1.ne' (turnFrac_eq_zero hk (by linarith))
  · by_contra hn
    exact h.2.ne (turnFrac_eq_one hk (by linarith))

/-- Where the twist fraction lies strictly between `0` and `1` its derivative is positive. -/
theorem exists_hasDerivAt_turnFrac (hk : 0 < k) {t : ℝ} (h : turnFrac k t ∈ Ioo 0 1) :
    ∃ d, 0 < d ∧ HasDerivAt (turnFrac k) d t := by
  have ht := abs_lt.1 (abs_lt_of_turnFrac_mem hk h)
  have he := eta_lt_pi_div_four hk
  have hw : |t - 2 * π| ≤ π / 4 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [turnFrac_eq hk hw, smoothTransition_mem_Ioo_iff] at h
  obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_smoothTransition h.1 h.2
  have harg : HasDerivAt (turnArg k) (dz k t / (2 * eta k)) t :=
    ((hasDerivAt_z t).add_const _).div_const _
  refine ⟨d * (dz k t / (2 * eta k)), mul_pos hd (div_pos
    (one_pos.trans (one_lt_dz hk (seven_tenths_le_cos_two_pi hw))) (by linarith [eta_pos (k := k)])),
    (hd'.comp t harg).congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds (show 2 * π - π / 4 < t by linarith)
    (show t < 2 * π + π / 4 by linarith)] with s hs
  exact turnFrac_eq hk (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)

/-- A value strictly between `0` and `1` is taken once. -/
theorem turnFrac_inj (hk : 0 < k) {t t' : ℝ} (h : turnFrac k t ∈ Ioo 0 1)
    (he : turnFrac k t = turnFrac k t') : t = t' := by
  have h' : turnFrac k t' ∈ Ioo 0 1 := he ▸ h
  have hη := eta_lt_pi_div_four hk
  have ht := abs_lt.1 (abs_lt_of_turnFrac_mem hk h)
  have ht' := abs_lt.1 (abs_lt_of_turnFrac_mem hk h')
  rw [turnFrac_eq hk (abs_le.2 ⟨by linarith, by linarith⟩)] at h he
  rw [turnFrac_eq hk (abs_le.2 ⟨by linarith, by linarith⟩)] at h' he
  have harg := strictMonoOn_smoothTransition.injOn
    (Ioo_subset_Icc_self (smoothTransition_mem_Ioo_iff.1 h))
    (Ioo_subset_Icc_self (smoothTransition_mem_Ioo_iff.1 h')) he
  refine (strictMonoOn_z hk).injOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ?_
  rw [turnArg, turnArg, div_left_inj' (by linarith [eta_pos (k := k)])] at harg
  linarith

/-- The twist fraction is monotone on the stretch. -/
theorem monotoneOn_turnFrac (hk : 0 < k) :
    MonotoneOn (turnFrac k) (Icc (2 * π - eta k) (2 * π + eta k)) := by
  intro a ha b hb hab
  have hη := eta_lt_pi_div_four hk
  have hp := eta_pos (k := k)
  rw [turnFrac_eq hk (abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩),
    turnFrac_eq hk (abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩)]
  refine smoothTransition.monotone ?_
  unfold turnArg
  gcongr
  exact (strictMonoOn_z hk).monotoneOn ⟨by linarith [ha.1], by linarith [ha.2]⟩
    ⟨by linarith [hb.1], by linarith [hb.2]⟩ hab

open Classical in
/-- The parameter of the `i`-th crossing of the twisted stretch, of `n` crossings. -/
def midAngle (k n i : ℕ) : ℝ :=
  if h : ∃ t, turnFrac k t = (2 * i + 1) / (2 * n) then h.choose else 2 * π

/-- At the `i`-th crossing of the stretch the twist fraction is `(2 i + 1) / (2 n)`. -/
theorem midAngle_spec (hk : 0 < k) {i : ℕ} (hi : i < n) :
    turnFrac k (midAngle k n i) = (2 * i + 1) / (2 * n) := by
  have hn : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  have hnp : (0 : ℝ) < n := by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  have hp := eta_pos (k := k)
  have h : ∃ t, turnFrac k t = (2 * i + 1) / (2 * n) := by
    have hv : (2 * (i : ℝ) + 1) / (2 * n) ∈
        Icc (turnFrac k (2 * π - eta k)) (turnFrac k (2 * π + eta k)) := by
      rw [turnFrac_eq_zero hk le_rfl, turnFrac_eq_one hk le_rfl]
      exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith)
      (contDiff_turnFrac hk).continuous.continuousOn hv
    exact ⟨t, ht⟩
  rw [midAngle, dif_pos h]
  exact h.choose_spec

theorem midAngle_frac_mem {i : ℕ} (hi : i < n) : ((2 * i + 1) / (2 * n) : ℝ) ∈ Ioo 0 1 := by
  have hn : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  constructor
  · have : (0 : ℝ) < n := by linarith
    positivity
  · rw [div_lt_one (by linarith)]
    linarith

theorem abs_midAngle_sub_lt (hk : 0 < k) {i : ℕ} (hi : i < n) :
    |midAngle k n i - 2 * π| < eta k :=
  abs_lt_of_turnFrac_mem hk ((midAngle_spec hk hi).symm ▸ midAngle_frac_mem hi)

theorem eq_midAngle (hk : 0 < k) {i : ℕ} (hi : i < n) {t : ℝ}
    (h : turnFrac k t = (2 * i + 1) / (2 * n)) : t = midAngle k n i :=
  turnFrac_inj hk (h ▸ midAngle_frac_mem hi) (h.trans (midAngle_spec hk hi).symm)

/-- The crossings of the stretch come in their order. -/
theorem midAngle_lt (hk : 0 < k) {i i' : ℕ} (hi' : i' < n) (h : i < i') :
    midAngle k n i < midAngle k n i' := by
  by_contra hle
  have h1 := abs_lt.1 (abs_midAngle_sub_lt hk (h.trans hi'))
  have h2 := abs_lt.1 (abs_midAngle_sub_lt hk hi')
  have hm := monotoneOn_turnFrac hk ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (not_lt.1 hle)
  rw [midAngle_spec hk (h.trans hi'), midAngle_spec hk hi'] at hm
  have : (0 : ℝ) < n := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le i') hi'
  rw [div_le_div_iff_of_pos_right (by positivity)] at hm
  have : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
  linarith

/-! ### The depth -/

/-- The weight of the depth: `1` before the stretch, `0` on it and `3` after it. -/
def weight (k : ℕ) (t : ℝ) : ℝ :=
  smoothTransition ((-(t - 2 * π) - eta k) / eta k) +
    3 * smoothTransition ((t - 2 * π - eta k) / eta k)

/-- The depth along the curve, with the sign `s` of the crossings. -/
def depth (k : ℕ) (s t : ℝ) : ℝ := s * sin (k * t / 2) * weight k t

theorem contDiff_depth (s : ℝ) : ContDiff ℝ ∞ (depth k s) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => sin ((k : ℝ) * t / 2) := by fun_prop
  refine (contDiff_const.mul h1).mul ((smoothTransition.contDiff.comp (by fun_prop)).add
    (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))))

/-- The depth vanishes on the twisted stretch. -/
theorem depth_eq_zero {s t : ℝ} (h : |t - 2 * π| ≤ eta k) : depth k s t = 0 := by
  have hp := eta_pos (k := k)
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have e1 : smoothTransition ((-(t - 2 * π) - eta k) / eta k) = 0 :=
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le)
  have e2 : smoothTransition ((t - 2 * π - eta k) / eta k) = 0 :=
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le)
  rw [depth, weight, e1, e2]
  ring

theorem two_mul_eta_lt_pi_div (hk : 0 < k) : 2 * eta k < π / k := by
  have h := eps_mul_le (k := k)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [lt_div_iff₀ hk', eta]
  nlinarith [two_le_pi]

theorem crossAngle_bounds (hk : 0 < k) {j : ℕ} (hj : j < k) :
    π / k ≤ crossAngle k j ∧ crossAngle k j ≤ 2 * π - π / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hpi := pi_pos
  simp only [crossAngle, Int.cast_natCast]
  constructor
  · gcongr
    nlinarith
  · rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hk']
    nlinarith

theorem sin_crossAngle (hk : 0 < k) (j : ℕ) : sin (k * crossAngle k j / 2) = (-1) ^ j := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h : (k : ℝ) * crossAngle k j / 2 = π / 2 + (j : ℕ) * π := by
    rw [crossAngle]
    push_cast
    field_simp
    ring
  rw [h, sin_add_nat_mul_pi, sin_pi_div_two, mul_one]

theorem cos_crossAngle (hk : 0 < k) (j : ℕ) : cos (k * crossAngle k j / 2) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h : (k : ℝ) * crossAngle k j / 2 = π / 2 + (j : ℕ) * π := by
    rw [crossAngle]
    push_cast
    field_simp
    ring
  rw [h, cos_add_nat_mul_pi, cos_pi_div_two, mul_zero]

/-- The depths at the two passages through a crossing. -/
theorem depth_crossAngle (hk : Odd k) (s : ℝ) {j : ℕ} (hj : j < k) :
    depth k s (crossAngle k j) = s * (-1) ^ j ∧
      depth k s (crossAngle k j + 2 * π) = -3 * (s * (-1) ^ j) := by
  have hk0 := hk.pos
  have hp := eta_pos (k := k)
  obtain ⟨h1, h2⟩ := crossAngle_bounds hk0 hj
  have h3 := two_mul_eta_lt_pi_div hk0
  have hsin := sin_crossAngle hk0 j
  constructor
  · have e1 : smoothTransition ((-(crossAngle k j - 2 * π) - eta k) / eta k) = 1 :=
      smoothTransition.one_of_one_le ((one_le_div hp).2 (by linarith))
    have e2 : smoothTransition ((crossAngle k j - 2 * π - eta k) / eta k) = 0 :=
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le)
    rw [depth, weight, e1, e2, hsin]
    ring
  · have e1 : smoothTransition ((-(crossAngle k j + 2 * π - 2 * π) - eta k) / eta k) = 0 :=
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le)
    have e2 : smoothTransition ((crossAngle k j + 2 * π - 2 * π - eta k) / eta k) = 1 :=
      smoothTransition.one_of_one_le ((one_le_div hp).2 (by linarith))
    have hs : sin (k * (crossAngle k j + 2 * π) / 2) = -(-1) ^ j := by
      rw [show (k : ℝ) * (crossAngle k j + 2 * π) / 2 = k * crossAngle k j / 2 + (k : ℕ) * π by
        ring, sin_add_nat_mul_pi, hsin, hk.neg_one_pow]
      ring
    rw [depth, weight, e1, e2, hs]
    ring

end Knot.PretzelRibbon

end
