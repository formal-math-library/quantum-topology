/-
The translates of a trajectory at which a clock shows a given value.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Clock
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The time shown by a clock

Along a trajectory the function of a clock goes from one to zero or from zero to one, or it has the
same value at both ends.  If the window is long, the clock shows each value near the size of the
window at exactly one translate of the trajectory in the first two cases, and at none in the others.
The derivative along the translates is minus one or one.  So each trajectory is counted once.

## Main definition

* `FurtherProofs.InstantonKnot.IsTransition r u v f`: the function `f` goes from `u` to `v`.

## Main results

* `FurtherProofs.InstantonKnot.eventually_forall_exists_clock_eq`: functions with different ends.
* `FurtherProofs.InstantonKnot.eventually_forall_clock_ne`: functions with equal ends.
* `FurtherProofs.InstantonKnot.hasDerivAt_integral_mul`: the derivative of a mean.
* `FurtherProofs.InstantonKnot.hasDerivAt_clock`: the derivative of a clock.
-/

open scoped Topology
open Set Filter MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {ρ x : ℝ}

private theorem integrable_window : Integrable (window ρ) :=
  contDiff_window.continuous.integrable_of_hasCompactSupport hasCompactSupport_window

private theorem window_le_one (t : ℝ) : window ρ t ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-- The part of the window before the time `x`. -/
private def before (ρ x : ℝ) : ℝ := ∫ t in Iic x, window ρ t

private theorem before_sub_before (x y : ℝ) :
    before ρ y - before ρ x = ∫ t in x..y, window ρ t :=
  intervalIntegral.integral_Iic_sub_Iic integrable_window.integrableOn
    integrable_window.integrableOn

private theorem monotone_before : Monotone (before ρ) := fun x y h => sub_nonneg.1 <| by
  rw [before_sub_before]
  exact intervalIntegral.integral_nonneg h fun t _ => window_nonneg t

private theorem before_eq (hx : |x| ≤ ρ - 1) : before ρ x = before ρ 0 + x := by
  have h1 : ∫ t in (0 : ℝ)..x, window ρ t = ∫ t in (0 : ℝ)..x, 1 :=
    intervalIntegral.integral_congr fun t ht => window_eq_one ?_
  · rw [← sub_eq_iff_eq_add', before_sub_before, h1]
    simp
  · rcases le_total 0 x with h | h
    · rw [uIcc_of_le h] at ht
      exact (abs_of_nonneg ht.1).trans_le ((ht.2.trans (le_abs_self x)).trans hx)
    · rw [uIcc_of_ge h] at ht
      exact (abs_of_nonpos ht.2).trans_le (((neg_le_neg ht.1).trans (neg_le_abs x)).trans hx)

private theorem before_neg : before ρ (-ρ) = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => window_eq_zero ?_
  exact (le_neg.1 ht).trans (neg_le_abs t)

private theorem before_le (hx : -ρ ≤ x) : before ρ x ≤ ρ + x := by
  have h1 := before_sub_before (ρ := ρ) (-ρ) x
  rw [before_neg, sub_zero] at h1
  rw [h1]
  refine (intervalIntegral.integral_mono_on hx integrable_window.intervalIntegrable
    intervalIntegrable_const fun t _ => window_le_one t).trans_eq ?_
  simp [add_comm]

/-- The function `f` of the time is bounded by `r`.  It is `u` at first and `v` in the end, and the
time between is at most `2 r`. -/
structure IsTransition (r u v : ℝ) (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  abs_le (t : ℝ) : |f t| ≤ r
  exists_eq : ∃ s, (∀ t ≤ s - r, f t = u) ∧ ∀ t ≥ s + r, f t = v

variable {r u v : ℝ} {f : ℝ → ℝ} {a b : ℝ}

private theorem abs_window_mul_le (hf : ∀ t, |f t| ≤ r) (σ t : ℝ) :
    |window ρ (t - σ) * f t| ≤ r := by
  rw [abs_mul, abs_of_nonneg (window_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (window_le_one _)).trans (hf t)

private theorem abs_integral_le (hf : ∀ t, |f t| ≤ r) (hab : a ≤ b) :
    |∫ t in Ioc a b, f t| ≤ r * (b - a) := by
  have h := norm_setIntegral_le_of_norm_le_const (f := f) (C := r) (s := Ioc a b)
    (μ := volume) measure_Ioc_lt_top fun t _ => hf t
  rwa [Real.volume_real_Ioc_of_le hab] at h

private theorem clock_eq (hf : Continuous f) (h1 : ∀ t ≤ a, f t = 1)
    (h0 : ∀ t, b < t → f t = 0) (σ : ℝ) :
    clock ρ σ f = before ρ (a - σ) + ∫ t in Ioc a b, window ρ (t - σ) * f t := by
  have hw : Continuous fun t => window ρ (t - σ) :=
    contDiff_window.continuous.comp (continuous_id.sub continuous_const)
  have hi : Integrable fun t => window ρ (t - σ) * f t :=
    (hw.mul hf).integrable_of_hasCompactSupport ((hasCompactSupport_window.comp_homeomorph
      (Homeomorph.subRight σ)).mul_right)
  rw [clock, ← integral_add_compl measurableSet_Iic hi (s := Iic a), compl_Iic,
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      (f := fun t => window ρ (t - σ) * f t) fun t ht => ?_]
  · congr 1
    rw [before, ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
      ← integral_sub_right_eq_self ((Iic (a - σ)).indicator (window ρ)) σ]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : t ≤ a
    · simp [ht, h1 t ht]
    · simp [ht]
  · rw [h0 t (not_le.1 fun h => ht.2 ⟨ht.1, h⟩), mul_zero]

/-- A clock shows a value near `ρ` at exactly one time if its function goes from one to zero. -/
private theorem eventually_exists_clock_eq (r : ℝ) : ∀ᶠ ρ in atTop, ∀ f, IsTransition r 1 0 f →
    ∀ x, |x - ρ| ≤ 3 → ∃ σ, clock ρ σ f = x ∧ HasDerivAt (fun σ => clock ρ σ f) (-1) σ ∧
      ∀ σ', clock ρ σ' f = x → σ' = σ := by
  filter_upwards [eventually_gt_atTop (2 * r + 5 + r * (2 * r)),
    eventually_gt_atTop (r * (2 * r) + 4)] with ρ h2 h3 f ⟨hf, hfr, s, hs, hs'⟩ x hx
  have hr : 0 ≤ r := (abs_nonneg _).trans (hfr 0)
  obtain ⟨a, rfl⟩ : ∃ a, s = a + r := ⟨s - r, by ring⟩
  rw [add_sub_cancel_right] at hs
  have hb : ∀ t, a + 2 * r < t → f t = 0 := fun t ht => hs' t (by linarith)
  have hw {g : ℝ → ℝ} (hg : ∀ t, |g t| ≤ r) : |∫ t in Ioc a (a + 2 * r), g t| ≤ r * (2 * r) := by
    simpa using abs_integral_le hg (show a ≤ a + 2 * r by linarith)
  have hx' := abs_le.1 hx
  -- where the window is one over the change of `f`
  have h4 (σ : ℝ) (h : σ ∈ Ioo (a + 2 * r - ρ + 1) (a + ρ - 1)) :
      clock ρ σ f = before ρ 0 + (a - σ) + ∫ t in Ioc a (a + 2 * r), f t := by
    rw [clock_eq hf hs hb, before_eq (abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [window_eq_one (abs_le.2 ⟨by linarith [ht.1, h.2], by linarith [ht.2, h.1]⟩), one_mul]
  have h5 : ρ - 1 ≤ before ρ 0 := by
    have h5 := before_eq (ρ := ρ) (x := 1 - ρ) (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
    have h6 : 0 ≤ before ρ (1 - ρ) :=
      setIntegral_nonneg measurableSet_Iic fun t _ => window_nonneg t
    linarith
  have h6 : before ρ 0 ≤ ρ := by simpa using before_le (ρ := ρ) (x := 0) (by nlinarith)
  have hc := abs_le.1 (hw hfr)
  set c₀ := ∫ t in Ioc a (a + 2 * r), f t
  have h7 : before ρ 0 + a + c₀ - x ∈ Ioo (a + 2 * r - ρ + 1) (a + ρ - 1) :=
    ⟨by linarith, by linarith⟩
  refine ⟨before ρ 0 + a + c₀ - x, by rw [h4 _ h7]; ring, ?_, fun σ hσ => ?_⟩
  · have h8 : HasDerivAt (fun σ => before ρ 0 + (a - σ) + c₀) (-1) (before ρ 0 + a + c₀ - x) :=
      (((hasDerivAt_id _).const_sub a).const_add _).add_const _
    exact h8.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds h7.1 h7.2) h4)
  · have h8 := abs_le.1 (hw (abs_window_mul_le (ρ := ρ) hfr σ))
    have h9 := clock_eq (ρ := ρ) hf hs hb σ
    rcases le_or_gt σ (a + 2 * r - ρ + 1) with h | h
    · have h10 := monotone_before (ρ := ρ) (show ρ - 1 - 2 * r ≤ a - σ by linarith)
      rw [before_eq (abs_le.2 ⟨by nlinarith, by linarith⟩)] at h10
      linarith
    rcases le_or_gt (a + ρ - 1) σ with h' | h'
    · have h10 := monotone_before (ρ := ρ) (show a - σ ≤ 1 - ρ by linarith)
      have h11 := before_le (ρ := ρ) (x := 1 - ρ) (by linarith)
      linarith
    · linarith [h4 σ ⟨h, h'⟩]

private theorem integral_window_mem (hρ : 1 ≤ ρ) : |(∫ t, window ρ t) - 2 * ρ| ≤ 2 := by
  have h1 : ∫ t, window ρ t = before ρ ρ := (setIntegral_eq_integral_of_forall_compl_eq_zero
    fun t ht => window_eq_zero ((not_le.1 ht).le.trans (le_abs_self t))).symm
  have h2 := before_le (ρ := ρ) (x := ρ) (by linarith)
  rw [abs_le]
  constructor <;> linarith [le_integral_window hρ]

/-- The clock of the complementary function. -/
private theorem clock_one_sub (hf : Continuous f) (R : ℝ) :
    clock ρ R (fun t => 1 - f t) = (∫ t, window ρ t) - clock ρ R f := by
  have hw : Continuous fun t => window ρ (t - R) :=
    contDiff_window.continuous.comp (continuous_id.sub continuous_const)
  have hs : HasCompactSupport fun t => window ρ (t - R) :=
    hasCompactSupport_window.comp_homeomorph (Homeomorph.subRight R)
  rw [clock, clock, ← integral_sub_right_eq_self (window ρ) R]
  refine Eq.trans ?_ (integral_sub (hw.integrable_of_hasCompactSupport hs)
    ((hw.mul hf).integrable_of_hasCompactSupport hs.mul_right))
  simp only [mul_sub, mul_one]

private theorem clock_add (ρ R s : ℝ) : clock ρ R (fun t => f (t + s)) = clock ρ (R + s) f := by
  refine Eq.trans ?_ (integral_add_right_eq_self (fun t => window ρ (t - (R + s)) * f t) s)
  simp only [add_sub_add_right_eq_sub, clock]

private theorem IsTransition.one_sub (h : IsTransition r u v f) :
    IsTransition (r + 1) (1 - u) (1 - v) fun t => 1 - f t where
  continuous := continuous_const.sub h.continuous
  abs_le t := (abs_sub _ _).trans (by rw [abs_one]; linarith [h.abs_le t])
  exists_eq := h.exists_eq.imp fun s hs => ⟨fun t ht => by rw [hs.1 t (by linarith)],
    fun t ht => by rw [hs.2 t (by linarith)]⟩

/-- **A clock shows a value near `ρ` at exactly one translate** of a function which goes from one to
zero or from zero to one, for all long windows. -/
theorem eventually_forall_exists_clock_eq (r : ℝ) {u v : ℝ} (huv : u = 1 ∧ v = 0 ∨ u = 0 ∧ v = 1) :
    ∀ᶠ ρ in atTop, ∀ f, IsTransition r u v f → ∀ x ∈ Icc (ρ - 1) (ρ + 1), ∀ R, ∃ s,
      clock ρ R (fun t => f (t + s)) = x ∧
      HasDerivAt (fun s => clock ρ R fun t => f (t + s)) (v - u) s ∧
      ∀ s', clock ρ R (fun t => f (t + s')) = x → s' = s := by
  simp only [clock_add]
  suffices h : ∀ᶠ ρ in atTop, ∀ f, IsTransition r u v f → ∀ x ∈ Icc (ρ - 1) (ρ + 1), ∃ σ,
      clock ρ σ f = x ∧ HasDerivAt (fun σ => clock ρ σ f) (v - u) σ ∧
        ∀ σ', clock ρ σ' f = x → σ' = σ by
    filter_upwards [h] with ρ h f hf x hx R
    obtain ⟨σ, hσ, hd, h3⟩ := h f hf x hx
    refine ⟨σ - R, by rwa [add_sub_cancel], ?_, fun s hs => eq_sub_of_add_eq' (h3 _ hs)⟩
    exact (add_sub_cancel R σ ▸ hd).comp_const_add R (σ - R)
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := huv
  · filter_upwards [eventually_exists_clock_eq r] with ρ h f hf x hx
    rw [zero_sub]
    exact h f hf x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  · filter_upwards [eventually_exists_clock_eq (r + 1), eventually_ge_atTop 1] with ρ h hρ f hf x hx
    have h1 := abs_le.1 (integral_window_mem hρ)
    obtain ⟨σ, hσ, hd, h3⟩ := h _ (by simpa using hf.one_sub) ((∫ t, window ρ t) - x)
      (abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    simp only [clock_one_sub hf.continuous, sub_right_inj] at hσ hd h3
    refine ⟨σ, hσ, ?_, h3⟩
    simpa using hd.const_sub (∫ t, window ρ t)

/-- The clocks of a function which is zero at both ends are bounded. -/
private theorem IsTransition.abs_clock_le (h : IsTransition r 0 0 f) (σ : ℝ) :
    |clock ρ σ f| ≤ r * (2 * r) := by
  obtain ⟨hf, hr, s, h1, h2⟩ := h
  have h3 : clock ρ σ f = ∫ t in Ioc (s - r) (s + r), window ρ (t - σ) * f t := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
    obtain h | h := not_and_or.1 ht
    · rw [h1 t (not_lt.1 h), mul_zero]
    · rw [h2 t (not_le.1 h).le, mul_zero]
  rw [h3]
  have h0 : 0 ≤ r := (abs_nonneg _).trans (hr 0)
  refine (abs_integral_le (abs_window_mul_le hr σ) (by linarith)).trans_eq ?_
  ring

/-- **A clock never shows a value near `ρ`** for a function which is one at both ends or zero at
both ends, for all long windows. -/
theorem eventually_forall_clock_ne (r : ℝ) {u : ℝ} (hu : u = 0 ∨ u = 1) : ∀ᶠ ρ in atTop, ∀ f,
    IsTransition r u u f → ∀ x ∈ Icc (ρ - 1) (ρ + 1), ∀ R, clock ρ R f ≠ x := by
  obtain rfl | rfl := hu
  · filter_upwards [eventually_gt_atTop (r * (2 * r) + 1)] with ρ hρ f hf x hx R hs
    linarith [(abs_le.1 (hf.abs_clock_le (ρ := ρ) R)).2, hx.1]
  · filter_upwards [eventually_gt_atTop ((r + 1) * (2 * (r + 1)) + 3), eventually_ge_atTop 1]
      with ρ hρ h1 f hf x hx R hs
    have h2 := (abs_le.1 (IsTransition.abs_clock_le (ρ := ρ) (by simpa using hf.one_sub) R)).2
    rw [clock_one_sub hf.continuous, hs] at h2
    linarith [le_integral_window h1, hx.2]

/-- **The derivative of a mean** with the weight `w` of functions which depend on a parameter. -/
theorem hasDerivAt_integral_mul {w : ℝ → ℝ} (hw : Continuous w) (hc : HasCompactSupport w)
    {F F' : ℝ → ℝ → ℝ} (hF : ∀ s t, HasDerivAt (fun s => F s t) (F' s t) s)
    (hF0 : ∀ s, Continuous (F s)) (hF' : Continuous (Function.uncurry F')) :
    HasDerivAt (fun s => ∫ t, w t * F s t) (∫ t, w t * F' 0 t) 0 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hc.isCompact).exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1 ×ˢ tsupport w) hF'.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (s := Icc (-1) 1)
    (F := fun s t => w t * F s t) (F' := fun s t => w t * F' s t) (bound := fun t => ‖w t‖ * C)
    (Icc_mem_nhds neg_one_lt_zero one_pos) (.of_forall fun s => ?_) ?_ ?_ ?_ ?_ ?_).2
  · exact (hw.mul (hF0 s)).aestronglyMeasurable
  · exact (hw.mul (hF0 0)).integrable_of_hasCompactSupport hc.mul_right
  · exact (hw.mul (hF'.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · refine ae_of_all _ fun t s hs => ?_
    by_cases ht : t ∈ tsupport w
    · exact (norm_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (hC (s, t) ⟨hs, ht⟩) (norm_nonneg _))
    · simp [image_eq_zero_of_notMem_tsupport ht]
  · exact (hw.norm.mul continuous_const).integrable_of_hasCompactSupport hc.norm.mul_right
  · exact ae_of_all _ fun t s _ => (hF s t).const_mul _

/-- **The derivative of a clock** along functions which depend on a parameter. -/
theorem hasDerivAt_clock {F F' : ℝ → ℝ → ℝ} (hF : ∀ s t, HasDerivAt (fun s => F s t) (F' s t) s)
    (hF0 : ∀ s, Continuous (F s)) (hF' : Continuous (Function.uncurry F')) (ρ R : ℝ) :
    HasDerivAt (fun s => clock ρ R (F s)) (clock ρ R (F' 0)) 0 :=
  hasDerivAt_integral_mul (contDiff_window.continuous.comp (continuous_id.sub continuous_const))
    (hasCompactSupport_window.comp_homeomorph (Homeomorph.subRight R)) hF hF0 hF'

end FurtherProofs.InstantonKnot
