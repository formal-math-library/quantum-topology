/-
The limit of the density of one chord at a resolved double point.
-/
import Canon.Lemmas.Jacobi.Universality.ChordModel
import Canon.Lemmas.Jacobi.Universality.ChordBounds
import Mathlib.Data.Real.Sign

/-!
# The chord at a double point

On the pushed curves the chord from the window of the branch through `a j` to the other branch
through `b j` gives in the limit half the sign of the crossing; the chords from the window to the
rest of the curve give nothing.

## Main results

* `Jacobi.Universality.exists_chord_limit`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Manifold Filter Set
open Jacobi.Convergence (tripleDet)
open Vassiliev.Pushoff (bump)
open scoped Topology ContDiff Interval

noncomputable section

namespace Jacobi.Universality

variable {k : ℕ}

/-- The height of the push-off. -/
def pushHeight (a : Fin k → ℝ) (μ r : ℝ) (σ : Fin k → Bool) (t : ℝ) : ℝ :=
  ∑ l, (if σ l then 1 else -1) * (μ * r) * bump r (a l) t

theorem pushCurve_eq (κ : ℝ → Space) (e : Space) (a : Fin k → ℝ) (μ r : ℝ) (σ : Fin k → Bool) :
    pushCurve κ e a μ r σ = fun t => κ t + pushHeight a μ r σ t • e :=
  rfl

theorem contDiff_pushHeight (a : Fin k → ℝ) (μ r : ℝ) (σ : Fin k → Bool) :
    ContDiff ℝ ∞ (pushHeight a μ r σ) :=
  ContDiff.sum fun l _ => contDiff_const.mul (Vassiliev.Pushoff.contDiff_bump r (a l))

theorem abs_pushHeight_le (a : Fin k → ℝ) {μ r : ℝ} (hμ : 0 ≤ μ) (hr : 0 ≤ r) (σ : Fin k → Bool)
    (t : ℝ) : |pushHeight a μ r σ t| ≤ k * (μ * r) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => μ * r)
    fun l _ => ?_).trans_eq (by simp))
  rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hμ hr),
    show |(if σ l then (1 : ℝ) else -1)| = 1 by split_ifs <;> simp, one_mul]
  refine mul_le_of_le_one_right (mul_nonneg hμ hr) (abs_le.2 ⟨?_, ?_⟩)
  · exact le_trans (by norm_num) (Real.smoothTransition.nonneg _)
  · exact Real.smoothTransition.le_one _

theorem circleDist_le_abs_turns (x c : ℝ) (m : ℤ) :
    circleDist x c ≤ |x - c - m * (2 * Real.pi)| := by
  rw [← circleDist_add_turns x c (-m)]
  refine (circleDist_le_abs _ _).trans_eq ?_
  congr 1
  push_cast
  ring

theorem hasDerivAt_pushHeight (a : Fin k → ℝ) (μ r : ℝ) (σ : Fin k → Bool) (t : ℝ) :
    HasDerivAt (pushHeight a μ r σ)
      (∑ l, (if σ l then 1 else -1) * (μ * r) * deriv (bump r (a l)) t) t :=
  HasDerivAt.fun_sum fun l _ =>
    (Vassiliev.Pushoff.differentiable_bump r (a l) t).hasDerivAt.const_mul _

theorem deriv_pushCurve {κ : ℝ → Space} (hκ : ContDiff ℝ ∞ κ) (e : Space) (a : Fin k → ℝ)
    (μ r : ℝ) (σ : Fin k → Bool) (t : ℝ) :
    deriv (pushCurve κ e a μ r σ) t = deriv κ t +
      (∑ l, (if σ l then 1 else -1) * (μ * r) * deriv (bump r (a l)) t) • e :=
  ((hκ.differentiable (by simp) t).hasDerivAt.add
    ((hasDerivAt_pushHeight a μ r σ t).smul_const e)).deriv

/-- Four radii from all centres the curve is not pushed. -/
theorem pushCurve_far {κ : ℝ → Space} (hκ : ContDiff ℝ ∞ κ) (e : Space) {a : Fin k → ℝ}
    {μ r : ℝ} (hr : 0 < r) (σ : Fin k → Bool) {t : ℝ} (h : ∀ l, 4 * r ≤ circleDist t (a l)) :
    pushCurve κ e a μ r σ t = κ t ∧ deriv (pushCurve κ e a μ r σ) t = deriv κ t := by
  have h1 : ∀ l, bump r (a l) t = 0 := fun l => Vassiliev.Pushoff.bump_eq_zero hr fun m =>
    le_trans (by linarith [h l]) (circleDist_le_abs_turns t (a l) m)
  have h2 : ∀ l, deriv (bump r (a l)) t = 0 := fun l => Vassiliev.Pushoff.deriv_bump_eq_zero hr
    fun m => (h l).trans (circleDist_le_abs_turns t (a l) m)
  rw [deriv_pushCurve hκ]
  simp [pushCurve, h1, h2]

/-- Four radii from all centres but one the curve is pushed by that one. -/
theorem pushCurve_near {κ : ℝ → Space} (hκ : ContDiff ℝ ∞ κ) (e : Space) {a : Fin k → ℝ}
    {μ r : ℝ} (hr : 0 < r) (σ : Fin k → Bool) (j : Fin k) {t : ℝ}
    (h : ∀ l, l ≠ j → 4 * r ≤ circleDist t (a l)) :
    pushCurve κ e a μ r σ t =
        κ t + ((if σ j then 1 else -1) * (μ * r) * bump r (a j) t) • e ∧
      deriv (pushCurve κ e a μ r σ) t =
        deriv κ t + ((if σ j then 1 else -1) * (μ * r) * deriv (bump r (a j)) t) • e := by
  have h1 : ∀ l, l ≠ j → bump r (a l) t = 0 := fun l hl => Vassiliev.Pushoff.bump_eq_zero hr
    fun m => le_trans (by linarith [h l hl]) (circleDist_le_abs_turns t (a l) m)
  have h2 : ∀ l, l ≠ j → deriv (bump r (a l)) t = 0 := fun l hl =>
    Vassiliev.Pushoff.deriv_bump_eq_zero hr
      fun m => (h l hl).trans (circleDist_le_abs_turns t (a l) m)
  rw [deriv_pushCurve hκ, pushCurve,
    Finset.sum_eq_single j (fun l _ hl => by rw [h1 l hl, mul_zero]) (by simp),
    Finset.sum_eq_single j (fun l _ hl => by rw [h2 l hl, mul_zero]) (by simp)]
  exact ⟨rfl, rfl⟩

/-- The profile of a bump at the scale of its radius. -/
def profile (μ x : ℝ) : ℝ :=
  μ * Real.smoothTransition (1 - x ^ 2 / 2)

theorem hasDerivAt_profile (μ x : ℝ) : HasDerivAt (profile μ)
    (μ * (deriv Real.smoothTransition (1 - x ^ 2 / 2) * (-x))) x := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 2) (-x) x := by
    refine (((hasDerivAt_pow 2 x).div_const 2).const_sub 1).congr_deriv ?_
    simp
  exact ((((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt.comp
    x h1).const_mul μ)

theorem tendsto_sin_mul_div (c : ℝ) :
    Tendsto (fun r : ℝ => Real.sin (c * r) / r) (𝓝[>] 0) (𝓝 c) := by
  have h : HasDerivAt (fun r : ℝ => Real.sin (c * r)) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).sin
  refine (h.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun r hr => ne_of_gt hr)).congr
    fun r => ?_
  simp [smul_eq_mul]
  ring

/-- Scaled by its radius a bump tends to the profile, with its derivative. -/
theorem tendsto_bump_scaled (c μ x : ℝ) :
    Tendsto (fun r => μ * bump r c (c + r * x)) (𝓝[>] 0) (𝓝 (profile μ x)) ∧
      Tendsto (fun r => μ * r * deriv (bump r c) (c + r * x)) (𝓝[>] 0)
        (𝓝 (deriv (profile μ) x)) := by
  have hq : Tendsto (fun r : ℝ => 1 - (1 - Real.cos (r * x)) / r ^ 2) (𝓝[>] 0)
      (𝓝 (1 - x ^ 2 / 2)) := by
    have h := (((tendsto_sin_mul_div (x / 2)).pow 2).const_mul (2 : ℝ)).const_sub 1
    rw [show (2 : ℝ) * (x / 2) ^ 2 = x ^ 2 / 2 by ring] at h
    refine h.congr fun r => ?_
    rw [show r * x = 2 * (x / 2 * r) by ring, Real.cos_two_mul, Real.cos_sq']
    ring
  constructor
  · have h := ((Real.smoothTransition.continuous.tendsto _).comp hq).const_mul μ
    refine h.congr fun r => ?_
    simp [bump]
  · rw [(hasDerivAt_profile μ x).deriv]
    have hst : Continuous (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
    refine ((((hst.tendsto _).comp hq).mul (tendsto_sin_mul_div x).neg).const_mul μ).congr'
      (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) => ?_)
    have h1 : HasDerivAt (fun t : ℝ => 1 - (1 - Real.cos (t - c)) / r ^ 2)
        (-(Real.sin (r * x)) / r ^ 2) (c + r * x) := by
      have h0 := (((((hasDerivAt_id' (c + r * x)).sub_const c).cos).const_sub 1).div_const
        (r ^ 2)).const_sub 1
      refine h0.congr_deriv ?_
      rw [add_sub_cancel_left]
      ring
    have h2 : HasDerivAt (bump r c) (deriv Real.smoothTransition
        (1 - (1 - Real.cos (r * x)) / r ^ 2) * (-(Real.sin (r * x)) / r ^ 2)) (c + r * x) := by
      have h3 := (((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
        (1 - (1 - Real.cos (c + r * x - c)) / r ^ 2)).hasDerivAt).comp (c + r * x) h1
      rw [add_sub_cancel_left] at h3
      exact h3
    simp only [Function.comp_apply, h2.deriv, mul_comm x r]
    field_simp

/-- An integral over a window times an arc, in the coordinates of the radius. -/
theorem setIntegral_rect_eq {F : ℝ → ℝ → ℝ}
    (h1 : ∀ v, Function.Periodic (fun u => F u v) (2 * Real.pi))
    (h2 : ∀ u, Function.Periodic (F u) (2 * Real.pi)) {a b r η0 : ℝ} (hr : 0 < r)
    (hr3 : 3 * r < Real.pi) (hη : 0 ≤ η0) (hη' : η0 < Real.pi)
    (hint : IntegrableOn (fun z : ℝ × ℝ => F z.1 z.2)
      ((Ico 0 (2 * Real.pi) ∩ window r a) ×ˢ
        (Ico 0 (2 * Real.pi) ∩ {v | circleDist v b ≤ η0}))) :
    ∫ z in (Ico 0 (2 * Real.pi) ∩ window r a) ×ˢ
        (Ico 0 (2 * Real.pi) ∩ {v | circleDist v b ≤ η0}), F z.1 z.2 =
      ∫ x in (-3 : ℝ)..3, ∫ y : ℝ, (Ioc (-(η0 / r)) (η0 / r)).indicator
        (fun y => r ^ 2 * F (a + r * x) (b + r * y)) y := by
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [setIntegral_prod _ hint]
  simp only [setIntegral_period_inter (h2 _) hη hη']
  rw [window, setIntegral_period_inter (fun u => by simp only [fun v => h1 v u]) (by positivity)
    hr3]
  have e1 : a - 3 * r = a + r * (-3) := by ring
  have e2 : a + 3 * r = a + r * 3 := by ring
  rw [e1, e2, ← intervalIntegral.smul_integral_comp_add_mul, smul_eq_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have e3 : b - η0 = b + r * (-(η0 / r)) := by field_simp; ring
  have e4 : b + η0 = b + r * (η0 / r) := by field_simp
  simp only [e3, e4]
  rw [← intervalIntegral.smul_integral_comp_add_mul, smul_eq_mul, ← mul_assoc, ← sq,
    ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (by linarith [div_nonneg hη hr.le]),
    integral_indicator measurableSet_Ioc]

theorem circleDist_add_le (c z : ℝ) : circleDist (c + z) c ≤ |z| := by
  simpa using circleDist_le_abs (c + z) c

theorem periodic_chordDensity {γ : ℝ → Space} (hper : Function.Periodic γ (2 * Real.pi)) :
    (∀ u, Function.Periodic (chordDensity γ u) (2 * Real.pi)) ∧
      ∀ v, Function.Periodic (fun u => chordDensity γ u v) (2 * Real.pi) := by
  have h2 : ∀ u, Function.Periodic (chordDensity γ u) (2 * Real.pi) := fun u v => by
    simpa using chordDensity_add_turns hper u v 1
  refine ⟨h2, fun v u => ?_⟩
  simp only [fun w => chordDensity_comm γ w v]
  exact h2 v u

theorem measure_rect_lt_top {s t : Set ℝ} (hs : s ⊆ Ico 0 (2 * Real.pi))
    (ht : t ⊆ Ico 0 (2 * Real.pi)) : volume (s ×ˢ t) < ⊤ :=
  lt_of_le_of_lt (measure_mono (prod_mono (hs.trans Ico_subset_Icc_self)
      (ht.trans Ico_subset_Icc_self)))
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top

/-- A bounded density is integrable on a part of the square of the period. -/
theorem integrableOn_chordDensity {γ : ℝ → Space} (hγ : ContDiff ℝ ∞ γ) {s t : Set ℝ}
    (hsm : MeasurableSet s) (htm : MeasurableSet t) (hs : s ⊆ Ico 0 (2 * Real.pi))
    (ht : t ⊆ Ico 0 (2 * Real.pi)) {K : ℝ}
    (h : ∀ u ∈ s, ∀ v ∈ t, |chordDensity γ u v| ≤ K) :
    IntegrableOn (fun z : ℝ × ℝ => chordDensity γ z.1 z.2) (s ×ˢ t) :=
  Measure.integrableOn_of_bounded (M := K) (measure_rect_lt_top hs ht).ne
    (measurable_chordDensity hγ).aestronglyMeasurable
    ((ae_restrict_iff' (hsm.prod htm)).2 (ae_of_all _ fun z hz => h z.1 hz.1 z.2 hz.2))

theorem measurableSet_window (r a : ℝ) : MeasurableSet (Ico 0 (2 * Real.pi) ∩ window r a) :=
  measurableSet_Ico.inter (isClosed_window r a).measurableSet

theorem measurableSet_arc (b η0 : ℝ) :
    MeasurableSet (Ico 0 (2 * Real.pi) ∩ {v | circleDist v b ≤ η0}) :=
  measurableSet_Ico.inter
    (isClosed_le (continuous_circleDist b) continuous_const).measurableSet

/-- The density in the coordinates of the radius, with the determinant written out. -/
theorem sq_mul_chordDensity {γ : ℝ → Space} {r : ℝ} (hr : 0 < r) (u v : ℝ) :
    r ^ 2 * chordDensity γ u v = tripleDet (r⁻¹ • (γ v - γ u)) (deriv γ v) (deriv γ u) /
      (4 * Real.pi * ‖r⁻¹ • (γ v - γ u)‖ ^ 3) := by
  rcases eq_or_ne (γ v - γ u) 0 with h0 | h0
  · simp [chordDensity_eq, h0]
  have hn : ‖γ v - γ u‖ ≠ 0 := norm_ne_zero_iff.2 h0
  rw [chordDensity_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
  simp only [tripleDet, PiLp.smul_apply, smul_eq_mul]
  field_simp

variable {κ : ℝ → Space} {e : Space} {a b : Fin k → ℝ} {μ η C η0 : ℝ} {j : Fin k}
  {σ : Fin k → Bool}

/-- The chord from the window to the other branch is at least the scale. -/
theorem abs_chordDensity_le_arc {r : ℝ}
    (h : CurveBounds (pushCurve κ e a μ r σ) (centres a b) r η C)
    (hr : 6 * r ≤ η0) (hsep : ∀ l, 4 * η0 ≤ circleDist (a l) (b j))
    (hsepb : ∀ l, l ≠ j → 4 * η0 ≤ circleDist (b l) (b j)) {u v : ℝ} (hu : u ∈ window r (a j))
    (hv : circleDist v (b j) ≤ η0) :
    |chordDensity (pushCurve κ e a μ r σ) u v| ≤ C ^ 4 / (r + circleDist v (b j)) ^ 2 := by
  have hr0 := h.r_pos
  have hC : 0 < C := zero_lt_one.trans_le h.one_le
  have hscale : r + circleDist v (b j) ≤ scaleAt (centres a b) r v := by
    have hfold : circleDist v (b j) ≤ (centres a b).fold min Real.pi (circleDist v) := by
      refine (Finset.le_fold_min (c := circleDist v (b j))).2 ⟨circleDist_le_pi _ _, fun p hp => ?_⟩
      simp only [centres, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · have := circleDist_triangle (a l) v (b j)
        rw [circleDist_comm (a l) v] at this
        linarith [hsep l]
      · rcases eq_or_ne l j with rfl | hl
        · exact le_rfl
        have := circleDist_triangle (b l) v (b j)
        rw [circleDist_comm (b l) v] at this
        linarith [hsepb l hl]
    unfold scaleAt
    linarith
  have hlong : (r + circleDist v (b j)) / C ≤
      ‖pushCurve κ e a μ r σ v - pushCurve κ e a μ r σ u‖ := by
    rw [div_le_iff₀' hC, norm_sub_rev]
    refine le_trans (le_min ?_ ?_) (h.long u v)
    · have h1 := circleDist_triangle (a j) u (b j)
      have h2 := circleDist_triangle u v (b j)
      have h3 : circleDist (a j) u ≤ 3 * r := by rw [circleDist_comm]; exact hu
      linarith [hsep j]
    · linarith [r_le_scaleAt (centres a b) r u]
  refine (abs_chordDensity_le_far h.speed (div_pos (add_pos_of_pos_of_nonneg hr0
    (circleDist_nonneg _ _)) hC) hlong).trans_eq ?_
  field_simp

/-- Where the other branch is, the density tends to the one of the model. -/
theorem tendsto_sq_mul_chordDensity (hκ : ContDiff ℝ ∞ κ) (hμ : μ ≠ 0)
    (hab : κ (a j) = κ (b j)) (hτ : tripleDet (deriv κ (a j)) (deriv κ (b j)) e ≠ 0)
    (hsep : ∀ l, 0 < circleDist (a l) (b j))
    (hsepa : ∀ l, l ≠ j → 0 < circleDist (a l) (a j)) (x y : ℝ) :
    Tendsto (fun r => r ^ 2 * chordDensity (pushCurve κ e a μ r σ) (a j + r * x) (b j + r * y))
      (𝓝[>] 0) (𝓝 (modelDensity (deriv κ (a j)) (deriv κ (b j))
        ((if σ j then (1 : ℝ) else -1) • e) (profile μ) x y)) := by
  set A := deriv κ (a j)
  set B := deriv κ (b j)
  set s : ℝ := if σ j then 1 else -1 with hs_def
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ (∀ l, 4 * r ≤ circleDist (b j + r * y) (a l)) ∧
      ∀ l, l ≠ j → 4 * r ≤ circleDist (a j + r * x) (a l) := by
    have hlim : ∀ z : ℝ, Tendsto (fun r : ℝ => 4 * r + |r * z|) (𝓝[>] 0) (𝓝 0) := fun z =>
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    refine eventually_mem_nhdsWithin.and ((eventually_all.2 fun l => ?_).and
      (eventually_all.2 fun l => ?_))
    · filter_upwards [(hlim y).eventually (gt_mem_nhds (hsep l))] with r hr
      have h1 := circleDist_triangle (a l) (b j + r * y) (b j)
      rw [circleDist_comm (a l) (b j + r * y)] at h1
      linarith [circleDist_add_le (b j) (r * y)]
    · rcases eq_or_ne l j with rfl | hl
      · exact Eventually.of_forall fun r h => absurd rfl h
      filter_upwards [(hlim x).eventually (gt_mem_nhds (hsepa l hl))] with r hr _
      have h1 := circleDist_triangle (a l) (a j + r * x) (a j)
      rw [circleDist_comm (a l) (a j + r * x)] at h1
      linarith [circleDist_add_le (a j) (r * x)]
  have hd : Differentiable ℝ κ := hκ.differentiable (by simp)
  have hdc : Continuous (deriv κ) := hκ.continuous_deriv (by simp)
  obtain ⟨hb1, hb2⟩ := tendsto_bump_scaled (a j) μ x
  have hlin : ∀ c z : ℝ, Tendsto (fun r : ℝ => c + r * z) (𝓝[>] 0) (𝓝 c) := fun c z =>
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have hline : ∀ c z : ℝ, HasDerivAt (fun r : ℝ => κ (c + r * z)) (z • deriv κ c) 0 := fun c z => by
    have h1 : HasDerivAt (fun r : ℝ => c + r * z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const z).const_add c
    have h2 : HasDerivAt κ (deriv κ c) (c + (0 : ℝ) * z) := by simpa using (hd c).hasDerivAt
    exact h2.scomp (0 : ℝ) h1
  have hG : Tendsto (fun r => r⁻¹ • (pushCurve κ e a μ r σ (b j + r * y) -
      pushCurve κ e a μ r σ (a j + r * x))) (𝓝[>] 0)
      (𝓝 (y • B - x • A - profile μ x • s • e)) := by
    have h := ((hline (b j) y).sub (hline (a j) x)).tendsto_slope_zero.mono_left
      (nhdsWithin_mono 0 fun r (hr : (0 : ℝ) < r) => ne_of_gt hr)
    refine (h.sub ((hb1.smul_const (s • e)))).congr' ?_
    filter_upwards [hev] with r ⟨hr, hy, hx⟩
    rw [(pushCurve_far hκ e hr σ hy).1, (pushCurve_near hκ e hr σ j hx).1]
    simp only [Pi.sub_apply, zero_add, zero_mul, add_zero, hab, sub_self, sub_zero, ← hs_def,
      sub_add_eq_sub_sub, smul_sub, smul_smul]
    congr 2
    field_simp
  have hB : Tendsto (fun r => deriv (pushCurve κ e a μ r σ) (b j + r * y)) (𝓝[>] 0) (𝓝 B) := by
    refine ((hdc.tendsto _).comp (hlin (b j) y)).congr' ?_
    filter_upwards [hev] with r ⟨hr, hy, _⟩
    exact ((pushCurve_far hκ e hr σ hy).2).symm
  have hA : Tendsto (fun r => deriv (pushCurve κ e a μ r σ) (a j + r * x)) (𝓝[>] 0)
      (𝓝 (A + deriv (profile μ) x • s • e)) := by
    refine (((hdc.tendsto _).comp (hlin (a j) x)).add (hb2.smul_const (s • e))).congr' ?_
    filter_upwards [hev] with r ⟨hr, _, hx⟩
    rw [(pushCurve_near hκ e hr σ j hx).2, Function.comp_apply, smul_smul, ← hs_def]
    congr 2
    ring
  have hG0 : y • B - x • A - profile μ x • s • e ≠ 0 := by
    intro h0
    have hs : s ≠ 0 := by rw [hs_def]; split_ifs <;> norm_num
    have hp : ∀ i : Fin 3, y * B i - x * A i - profile μ x * (s * e i) = 0 := fun i => by
      simpa [smul_eq_mul] using congrArg (fun w : Space => w i) h0
    have hxz : x * tripleDet A B e = 0 := by
      have h1 := hp 0
      have h2 := hp 1
      have h3 := hp 2
      simp only [tripleDet]
      linear_combination -(B 1 * e 2 - B 2 * e 1) * h1 + (B 0 * e 2 - B 2 * e 0) * h2 -
        (B 0 * e 1 - B 1 * e 0) * h3
    have hpz : profile μ x * s * tripleDet A B e = 0 := by
      have h1 := hp 0
      have h2 := hp 1
      have h3 := hp 2
      simp only [tripleDet]
      linear_combination -(A 1 * B 2 - A 2 * B 1) * h1 + (A 0 * B 2 - A 2 * B 0) * h2 -
        (A 0 * B 1 - A 1 * B 0) * h3
    have hx0 : x = 0 := (mul_eq_zero.1 hxz).resolve_right hτ
    rw [hx0] at hpz
    have : profile μ 0 ≠ 0 := by simpa [profile, Real.smoothTransition.one] using hμ
    exact mul_ne_zero (mul_ne_zero this hs) hτ hpz
  have hdet : Continuous fun p : Space × Space × Space => tripleDet p.1 p.2.1 p.2.2 := by
    simp only [tripleDet]
    fun_prop
  have hmodel : modelDensity A B (s • e) (profile μ) x y =
      tripleDet (y • B - x • A - profile μ x • s • e) B (A + deriv (profile μ) x • s • e) /
        (4 * Real.pi * ‖y • B - x • A - profile μ x • s • e‖ ^ 3) :=
    Convergence.solidAngleForm_eq _ _ _
  rw [hmodel]
  refine (((hdet.tendsto _).comp (hG.prodMk_nhds (hB.prodMk_nhds hA))).div
    ((hG.norm.pow 3).const_mul (4 * Real.pi))
    (mul_ne_zero (by positivity) (pow_ne_zero 3 (norm_ne_zero_iff.2 hG0)))).congr' ?_
  filter_upwards [hev] with r ⟨hr, _⟩
  exact (sq_mul_chordDensity hr _ _).symm

/-- Half the sign, written as a ratio. -/
theorem sign_div_two {τ : ℝ} (hτ : τ ≠ 0) (s : Bool) :
    (if s then 1 else -1) * τ / (2 * |(if s then 1 else -1) * τ|) =
      (if s then 1 else -1) * Real.sign τ / 2 := by
  rcases lt_or_gt_of_ne hτ with h | h
  · rw [Real.sign_of_neg h]
    cases s <;> simp [abs_of_neg h] <;> field_simp
  · rw [Real.sign_of_pos h]
    cases s <;> simp [abs_of_pos h] <;> field_simp

theorem tendsto_ball_arc (hη0 : 0 < η0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ 6 * r ≤ η0 ∧ 3 * r < Real.pi := by
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (show (0 : ℝ) < η0 / 6 by linarith)),
    eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0 : ℝ) < Real.pi / 3 by positivity))]
    with r h1 h2 h3
  exact ⟨h1, by linarith, by linarith⟩

/-- The scaled density is dominated by the inverse square of the scale. -/
theorem abs_scaled_le {r : ℝ} (h : CurveBounds (pushCurve κ e a μ r σ) (centres a b) r η C)
    (hr : 6 * r ≤ η0) (hηπ : η0 < Real.pi) (hsep : ∀ l, 4 * η0 ≤ circleDist (a l) (b j))
    (hsepb : ∀ l, l ≠ j → 4 * η0 ≤ circleDist (b l) (b j)) {x : ℝ} (hx : |x| ≤ 3) (y : ℝ) :
    |(Ioc (-(η0 / r)) (η0 / r)).indicator (fun y => r ^ 2 *
        chordDensity (pushCurve κ e a μ r σ) (a j + r * x) (b j + r * y)) y| ≤
      C ^ 4 * (1 + y ^ 2)⁻¹ := by
  have hr0 := h.r_pos
  have hC := h.one_le
  by_cases hy : y ∈ Ioc (-(η0 / r)) (η0 / r)
  · rw [indicator_of_mem hy, abs_mul, abs_of_pos (pow_pos hr0 2)]
    have hy' : |r * y| ≤ η0 := by
      rw [abs_mul, abs_of_pos hr0, ← le_div_iff₀' hr0]
      exact abs_le.2 ⟨hy.1.le, hy.2⟩
    have hd : circleDist (b j + r * y) (b j) = r * |y| := by
      rw [circleDist_eq_abs] <;> simp only [add_sub_cancel_left]
      · rw [abs_mul, abs_of_pos hr0]
      · linarith
    have hu : a j + r * x ∈ window r (a j) := by
      refine (circleDist_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hr0]
      nlinarith
    refine (mul_le_mul_of_nonneg_left (abs_chordDensity_le_arc h hr hsep hsepb hu
      ((circleDist_add_le _ _).trans hy')) (by positivity)).trans ?_
    rw [hd, show r + r * |y| = r * (1 + |y|) by ring, mul_pow, ← mul_div_assoc,
      mul_div_mul_left _ _ (pow_ne_zero 2 hr0.ne'), div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by positivity)
    nlinarith [abs_nonneg y, sq_abs y]
  · rw [indicator_of_notMem hy, abs_zero]
    positivity

/-- The integrals over the window and the arc of the other branch tend to half the sign, those of
the absolute value stay bounded. -/
theorem tendsto_integral_arc (hκ : ContDiff ℝ ∞ κ) (hμ : 0 < μ) (hab : κ (a j) = κ (b j))
    (hτ : tripleDet (deriv κ (a j)) (deriv κ (b j)) e ≠ 0) (hη0 : 0 < η0) (hηπ : η0 < Real.pi)
    (hsep : ∀ l, 4 * η0 ≤ circleDist (a l) (b j))
    (hsepb : ∀ l, l ≠ j → 4 * η0 ≤ circleDist (b l) (b j))
    (hsepa : ∀ l, l ≠ j → 4 * η0 ≤ circleDist (a l) (a j))
    (hbounds : ∀ᶠ r in 𝓝[>] 0, CurveBounds (pushCurve κ e a μ r σ) (centres a b) r η C) :
    Tendsto (fun r => ∫ z in (Ico 0 (2 * Real.pi) ∩ window r (a j)) ×ˢ
        (Ico 0 (2 * Real.pi) ∩ {v | circleDist v (b j) ≤ η0}),
        chordDensity (pushCurve κ e a μ r σ) z.1 z.2) (𝓝[>] 0)
        (𝓝 ((if σ j then 1 else -1) *
          Real.sign (tripleDet (deriv κ (a j)) (deriv κ (b j)) e) / 2)) ∧
      ∀ᶠ r in 𝓝[>] 0, ∫ z in (Ico 0 (2 * Real.pi) ∩ window r (a j)) ×ˢ
        (Ico 0 (2 * Real.pi) ∩ {v | circleDist v (b j) ≤ η0}),
        |chordDensity (pushCurve κ e a μ r σ) z.1 z.2| ≤ 6 * (C ^ 4 * Real.pi) := by
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), CurveBounds (pushCurve κ e a μ r σ) (centres a b) r η C ∧
      0 < r ∧ 6 * r ≤ η0 ∧ 3 * r < Real.pi := hbounds.and (tendsto_ball_arc hη0)
  set Φ : ℝ → ℝ → ℝ → ℝ := fun r x => (Ioc (-(η0 / r)) (η0 / r)).indicator fun y =>
    r ^ 2 * chordDensity (pushCurve κ e a μ r σ) (a j + r * x) (b j + r * y) with hΦ
  have hint : ∀ {r}, CurveBounds (pushCurve κ e a μ r σ) (centres a b) r η C → 6 * r ≤ η0 →
      IntegrableOn (fun z : ℝ × ℝ => chordDensity (pushCurve κ e a μ r σ) z.1 z.2)
        ((Ico 0 (2 * Real.pi) ∩ window r (a j)) ×ˢ
          (Ico 0 (2 * Real.pi) ∩ {v | circleDist v (b j) ≤ η0})) := fun {r} h hr =>
    integrableOn_chordDensity h.smooth (measurableSet_window r _) (measurableSet_arc _ _)
      inter_subset_left inter_subset_left (K := C ^ 4 / r ^ 2) fun u hu v hv =>
      (abs_chordDensity_le_arc h hr hsep hsepb hu.2 hv.2).trans (div_le_div_of_nonneg_left
        (by have := h.one_le; positivity) (pow_pos h.r_pos 2)
        (pow_le_pow_left₀ h.r_pos.le (by linarith [circleDist_nonneg v (b j)]) 2))
  have hbd : Integrable fun y : ℝ => C ^ 4 * (1 + y ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.const_mul _
  have hIcc : ∀ x : ℝ, x ∈ Ι (-3 : ℝ) 3 → |x| ≤ 3 := fun x hx => by
    rw [uIoc_of_le (by norm_num)] at hx
    exact abs_le.2 ⟨hx.1.le, hx.2⟩
  refine ⟨?_, ?_⟩
  · have hτ' := sign_div_two hτ (σ j)
    have hsign : tripleDet (deriv κ (a j)) (deriv κ (b j))
        ((if σ j then (1 : ℝ) else -1) • e) =
        (if σ j then 1 else -1) * tripleDet (deriv κ (a j)) (deriv κ (b j)) e := by
      simp only [tripleDet, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [← hτ', ← hsign]
    have hp : ∀ x, HasDerivAt (profile μ) _ x := hasDerivAt_profile μ
    have hc : deriv (profile μ) = fun x => μ *
        (deriv Real.smoothTransition (1 - x ^ 2 / 2) * (-x)) := funext fun x => (hp x).deriv
    have hzero : profile μ (-3) = 0 ∧ profile μ 3 = 0 := by
      constructor <;>
        simp [profile,
          Real.smoothTransition.zero_of_nonpos (show (1 : ℝ) - 3 ^ 2 / 2 ≤ 0 by norm_num)]
    rw [← integral_modelDensity (β := profile μ)
      (by rw [hsign]; exact mul_ne_zero (by split_ifs <;> norm_num) hτ)
      (fun x => (hp x).differentiableAt)
      (by
        have hst : Continuous (deriv Real.smoothTransition) :=
          (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
        rw [hc]
        fun_prop)
      (fun x => mul_nonneg hμ.le (Real.smoothTransition.nonneg _)) hzero
      (by simp [profile, Real.smoothTransition.one, hμ.ne'])]
    refine Tendsto.congr' (f₁ := fun r => ∫ x in (-3 : ℝ)..3, ∫ y : ℝ, Φ r x y) ?_ ?_
    · filter_upwards [hev] with r ⟨h, hr, hr6, hr3⟩
      exact (setIntegral_rect_eq (periodic_chordDensity h.periodic).2
        (periodic_chordDensity h.periodic).1 hr hr3 hη0.le hηπ (hint h hr6)).symm
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => C ^ 4 * Real.pi) ?_ ?_ intervalIntegrable_const
      (ae_of_all _ fun x hx => ?_)
    · filter_upwards [hev] with r ⟨h, _⟩
      have hm : Measurable (Function.uncurry (Φ r)) := by
        have h1 : Measurable fun z : ℝ × ℝ => r ^ 2 *
            chordDensity (pushCurve κ e a μ r σ) (a j + r * z.1) (b j + r * z.2) :=
          ((measurable_chordDensity h.smooth).comp
            (f := fun z : ℝ × ℝ => (a j + r * z.1, b j + r * z.2)) (by fun_prop)).const_mul _
        exact h1.indicator (measurable_snd (measurableSet_Ioc (a := -(η0 / r)) (b := η0 / r)))
      exact (hm.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
    · filter_upwards [hev] with r ⟨h, _, hr6, _⟩
      refine ae_of_all _ fun x hx => ?_
      refine (norm_integral_le_of_norm_le hbd (ae_of_all _ fun y => ?_)).trans_eq ?_
      · exact abs_scaled_le h hr6 hηπ hsep hsepb (hIcc x hx) y
      · rw [integral_const_mul, integral_univ_inv_one_add_sq]
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hbd (ae_of_all _ fun y => ?_)
    · filter_upwards [hev] with r ⟨h, _⟩
      refine (Measurable.indicator ?_ measurableSet_Ioc).aestronglyMeasurable
      exact ((measurable_chordDensity h.smooth).comp
        (f := fun y : ℝ => (a j + r * x, b j + r * y)) (by fun_prop)).const_mul _
    · filter_upwards [hev] with r ⟨h, _, hr6, _⟩
      exact ae_of_all _ fun y => abs_scaled_le h hr6 hηπ hsep hsepb (hIcc x hx) y
    refine (tendsto_sq_mul_chordDensity (σ := σ) hκ hμ.ne' hab hτ (fun l => by linarith [hsep l])
      (fun l hl => by linarith [hsepa l hl]) x y).congr' ?_
    have hbig : ∀ᶠ r in 𝓝[>] (0 : ℝ), |y| < η0 / r := by
      have : Tendsto (fun r : ℝ => η0 / r) (𝓝[>] 0) atTop := by
        simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hη0
      exact this.eventually (eventually_gt_atTop _)
    filter_upwards [hbig] with r hr
    have hy : y ∈ Ioc (-(η0 / r)) (η0 / r) := ⟨(abs_lt.1 hr).1, (abs_lt.1 hr).2.le⟩
    simp only [hΦ, indicator_of_mem hy]
  · filter_upwards [hev] with r ⟨h, hr, hr6, hr3⟩
    rw [setIntegral_rect_eq (F := fun u v => |chordDensity (pushCurve κ e a μ r σ) u v|)
      (fun v u => congrArg abs ((periodic_chordDensity h.periodic).2 v u))
      (fun u v => congrArg abs ((periodic_chordDensity h.periodic).1 u v)) hr hr3 hη0.le hηπ
      (hint h hr6).abs]
    refine (Real.le_norm_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C ^ 4 * Real.pi) fun x hx => ?_).trans_eq ?_)
    · refine (norm_integral_le_of_norm_le hbd (ae_of_all _ fun y => ?_)).trans_eq ?_
      · refine le_of_eq_of_le ?_ (abs_scaled_le h hr6 hηπ hsep hsepb (hIcc x hx) y)
        rw [Real.norm_eq_abs]
        by_cases hy : y ∈ Ioc (-(η0 / r)) (η0 / r)
        · simp only [indicator_of_mem hy, abs_mul, abs_abs]
        · simp only [indicator_of_notMem hy]
      · rw [integral_const_mul, integral_univ_inv_one_add_sq]
    · norm_num
      ring

/-- A constant integrated over the part of the period within `ρ` of `c`. -/
theorem setIntegral_const_period_inter {c ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < Real.pi) (K : ℝ) :
    ∫ _ in Ico 0 (2 * Real.pi) ∩ {v | circleDist v c ≤ ρ}, K = 2 * ρ * K := by
  rw [setIntegral_period_inter (fun _ => rfl) hρ0 hρ, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Away from the other branch the density is bounded by the inverse root of the radius, and by
the inverse radius within the root of the radius. -/
theorem exists_bound_far (hκ : ContDiff ℝ ∞ κ) (hper : Function.Periodic κ (2 * Real.pi))
    (hμ : 0 < μ)
    (honly : ∀ v, κ v = κ (a j) → circleDist v (a j) = 0 ∨ circleDist v (b j) = 0)
    (hη0 : 0 < η0)
    (hbounds : ∀ᶠ r in 𝓝[>] 0, CurveBounds (pushCurve κ e a μ r σ) (centres a b) r η C) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ r in 𝓝[>] 0, ∀ u ∈ window r (a j), ∀ v ∈ Ico 0 (2 * Real.pi),
      η0 < circleDist v (b j) → |chordDensity (pushCurve κ e a μ r σ) u v| ≤
        K * (1 + 1 / √r) +
          {v | circleDist v (a j) ≤ √r}.indicator (fun _ => K * (1 + 1 / r)) v := by
  obtain ⟨r₁, h₁⟩ := hbounds.exists
  have hη : 0 < η := h₁.eta_pos
  have hC : 1 ≤ C := h₁.one_le
  obtain ⟨c, hc, hcK⟩ : ∃ c, 0 < c ∧ ∀ v ∈ Icc 0 (2 * Real.pi) ∩
      ({v | η / 2 ≤ circleDist v (a j)} ∩ {v | η0 ≤ circleDist v (b j)}),
      c ≤ ‖κ v - κ (a j)‖ := by
    have hK : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ∩
        ({v | η / 2 ≤ circleDist v (a j)} ∩ {v | η0 ≤ circleDist v (b j)})) :=
      isCompact_Icc.inter_right ((isClosed_le continuous_const (continuous_circleDist _)).inter
        (isClosed_le continuous_const (continuous_circleDist _)))
    refine hK.exists_forall_le' ((hκ.continuous.sub continuous_const).norm.continuousOn)
      fun v ⟨_, hva, hvb⟩ => norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    simp only [mem_ofPred_eq] at hva hvb
    rcases honly v h with h' | h' <;> linarith
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, ‖deriv (deriv κ) x‖ ≤ M := by
    have hd : Function.Periodic (deriv κ) (2 * Real.pi) := fun x => by
      rw [← deriv_comp_add_const, funext hper]
    have hdd : Function.Periodic (deriv (deriv κ)) (2 * Real.pi) := fun x => by
      rw [← deriv_comp_add_const, funext hd]
    have hcont : Continuous (deriv (deriv κ)) :=
      (contDiff_infty_iff_deriv.1 hκ).2.continuous_deriv (by simp)
    obtain ⟨M, hM⟩ := (hdd.isBounded_of_continuous (by positivity) hcont).exists_norm_le
    exact ⟨M, fun x => hM _ (mem_range_self x)⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set K2 := 4 * C ^ 5 * M * (1 + M) with hK2
  set K1 := C ^ 2 / (c / 2) ^ 2 with hK1
  have hK2' : 0 ≤ K2 := by positivity
  have hK1' : 0 ≤ K1 := by positivity
  refine ⟨K1 + 2 * K2, by positivity, ?_⟩
  have hsmall : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ r in 𝓝[>] (0 : ℝ), r < δ := fun hδ =>
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)
  have hclose : ∀ᶠ r in 𝓝[>] (0 : ℝ), 2 * (k * (μ * r)) * ‖e‖ + C * (3 * r) < c / 2 := by
    refine (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto'
      (f := fun r : ℝ => 2 * (k * (μ * r)) * ‖e‖ + C * (3 * r)) (by fun_prop) 0 0 (by simp)))
      |>.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hbounds, eventually_mem_nhdsWithin, hclose,
    hsmall (δ := η / 6) (by positivity), hsmall (δ := 1 / 36) (by norm_num)]
    with r h (hr : 0 < r) hrc hrη hr36 u hu v hv hvb
  have hu' : circleDist u (a j) ≤ 3 * r := hu
  have hs : 0 < √r := Real.sqrt_pos.2 hr
  have hind : 0 ≤ {v | circleDist v (a j) ≤ √r}.indicator
      (fun _ => (K1 + 2 * K2) * (1 + 1 / r)) v :=
    indicator_nonneg (fun _ _ => by positivity) v
  rcases le_or_gt (η / 2) (circleDist v (a j)) with hva | hva
  · have hdist : c / 2 ≤ ‖pushCurve κ e a μ r σ v - pushCurve κ e a μ r σ u‖ := by
      have hv' := hcK v ⟨Ico_subset_Icc_self hv, hva, hvb.le⟩
      have h1 : ∀ t, ‖pushCurve κ e a μ r σ t - κ t‖ ≤ k * (μ * r) * ‖e‖ := fun t => by
        rw [pushCurve_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_pushHeight_le a hμ.le hr.le σ t) (norm_nonneg _)
      have h2 := (h.norm_sub_le u (a j)).trans
        (mul_le_mul_of_nonneg_left hu' (zero_le_one.trans hC))
      have h3 : ‖κ v - κ (a j)‖ ≤ ‖pushCurve κ e a μ r σ v - κ v‖ +
          ‖pushCurve κ e a μ r σ v - pushCurve κ e a μ r σ u‖ +
          ‖pushCurve κ e a μ r σ u - pushCurve κ e a μ r σ (a j)‖ +
          ‖pushCurve κ e a μ r σ (a j) - κ (a j)‖ := by
        calc ‖κ v - κ (a j)‖
            = ‖(κ v - pushCurve κ e a μ r σ v) +
              (pushCurve κ e a μ r σ v - pushCurve κ e a μ r σ u) +
              (pushCurve κ e a μ r σ u - pushCurve κ e a μ r σ (a j)) +
              (pushCurve κ e a μ r σ (a j) - κ (a j))‖ := by congr 1; abel
          _ ≤ _ := by rw [norm_sub_rev _ (κ v)]; exact norm_add₄_le
      linarith [h1 v, h1 (a j)]
    refine (abs_chordDensity_le_far h.speed (by positivity) hdist).trans ?_
    have : (K1 + 2 * K2) * 1 ≤ (K1 + 2 * K2) * (1 + 1 / √r) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    linarith
  obtain ⟨m, hm⟩ := exists_eq_circleDist v u
  set v' := v + (-m : ℤ) * (2 * Real.pi) with hv'
  have hd : circleDist v u = |v' - u| := by
    rw [hm, hv']
    congr 1
    push_cast
    ring
  have hle : circleDist v u ≤ η := by
    have := circleDist_triangle v (a j) u
    rw [circleDist_comm (a j) u] at this
    linarith
  have hγv : pushCurve κ e a μ r σ v' = pushCurve κ e a μ r σ v :=
    periodic_apply_add_turns h.periodic v _
  have hshort : |v' - u| ≤
      C * ‖pushCurve κ e a μ r σ v' - pushCurve κ e a μ r σ u‖ := by
    rw [← hd, hγv]
    exact h.short v u hle
  have hcurv : ∀ t, ‖deriv (deriv (pushCurve κ e a μ r σ)) t‖ ≤ C / r := fun t => by
    rw [le_div_iff₀ hr]
    exact (mul_le_mul_of_nonneg_left (r_le_scaleAt _ r t) (norm_nonneg _)).trans (h.curvature t)
  obtain ⟨hA, hB⟩ := abs_chordDensity_le_short (u := u) (v := v') hκ (contDiff_pushHeight a μ r σ)
    (pushCurve_eq κ e a μ r σ) hM hC hr h.speed hcurv hshort
  rw [chordDensity_add_turns h.periodic, ← hK2] at hA
  rw [chordDensity_add_turns h.periodic, ← hK2] at hB
  rcases le_or_gt (circleDist v (a j)) √r with hnear | hfar
  · rw [indicator_of_mem (show v ∈ {v | circleDist v (a j) ≤ √r} from hnear)]
    refine hA.trans (le_add_of_nonneg_of_le (by positivity) ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hsr : 6 * √r ≤ 1 := by
      have : √r ≤ 1 / 6 := (Real.sqrt_le_left (by norm_num)).2 (by linarith)
      linarith
    have hdpos : √r / 2 ≤ |v' - u| := by
      rw [← hd]
      have h1 := circleDist_triangle v u (a j)
      nlinarith [Real.mul_self_sqrt hr.le]
    have hne : u ≠ v' := fun h' => by
      rw [h', sub_self, abs_zero] at hdpos
      linarith
    refine (hB hne).trans (le_add_of_le_of_nonneg ?_ hind)
    calc K2 * (1 + 1 / |v' - u|) ≤ K2 * (1 + 1 / (√r / 2)) := by gcongr
      _ ≤ _ := by
        rw [one_div_div]
        have : 0 ≤ 1 / √r := by positivity
        rw [show (2 : ℝ) / √r = 2 * (1 / √r) by ring]
        nlinarith [mul_nonneg hK1' this]

/-- The chord at a double point: near the other branch half the sign, elsewhere nothing. -/
theorem exists_chord_limit (hκ : ContDiff ℝ ∞ κ) (hper : Function.Periodic κ (2 * Real.pi))
    (e : Space) (a b : Fin k → ℝ) (hμ : 0 < μ) (j : Fin k) (hab : κ (a j) = κ (b j))
    (hτ : spaceVolume ![deriv κ (a j), deriv κ (b j), e] ≠ 0)
    (honly : ∀ v, κ v = κ (a j) → circleDist v (a j) = 0 ∨ circleDist v (b j) = 0)
    (hne_ab : ∀ l, circleDist (a l) (b j) ≠ 0)
    (hne : ∀ l, l ≠ j → circleDist (a l) (a j) ≠ 0 ∧ circleDist (b l) (b j) ≠ 0)
    {r0 : ℝ} (hr0 : 0 < r0)
    (hbounds : ∀ r ∈ Ioo 0 r0, ∀ σ, CurveBounds (pushCurve κ e a μ r σ) (centres a b) r η C) :
    ∃ η1 > 0, ∀ η0 ∈ Ioc 0 η1, ∀ σ : Fin k → Bool,
      Tendsto (fun r => ∫ z in (Ico 0 (2 * Real.pi) ∩ window r (a j)) ×ˢ
          (Ico 0 (2 * Real.pi) ∩ {v | circleDist v (b j) ≤ η0}),
          chordDensity (pushCurve κ e a μ r σ) z.1 z.2) (𝓝[>] 0)
        (𝓝 ((if σ j then 1 else -1) *
          Real.sign (spaceVolume ![deriv κ (a j), deriv κ (b j), e]) / 2)) ∧
      Tendsto (fun r => ∫ z in (Ico 0 (2 * Real.pi) ∩ window r (a j)) ×ˢ
          (Ico 0 (2 * Real.pi) \ {v | circleDist v (b j) ≤ η0}),
          |chordDensity (pushCurve κ e a μ r σ) z.1 z.2|) (𝓝[>] 0) (𝓝 0) ∧
      (∀ᶠ r in 𝓝[>] 0, IntegrableOn
          (fun z : ℝ × ℝ => chordDensity (pushCurve κ e a μ r σ) z.1 z.2)
          ((Ico 0 (2 * Real.pi) ∩ window r (a j)) ×ˢ Ico 0 (2 * Real.pi))) ∧
      ∃ M, ∀ᶠ r in 𝓝[>] 0, ∫ z in (Ico 0 (2 * Real.pi) ∩ window r (a j)) ×ˢ
          (Ico 0 (2 * Real.pi) ∩ {v | circleDist v (b j) ≤ η0}),
          |chordDensity (pushCurve κ e a μ r σ) z.1 z.2| ≤ M := by
  rw [Convergence.spaceVolume_eq_tripleDet] at hτ ⊢
  obtain ⟨η1, hη1, hη1π, hsepab, hsep'⟩ : ∃ η1 : ℝ, 0 < η1 ∧ η1 < Real.pi ∧
      (∀ l, 4 * η1 ≤ circleDist (a l) (b j)) ∧ ∀ l, l ≠ j →
        4 * η1 ≤ circleDist (a l) (a j) ∧ 4 * η1 ≤ circleDist (b l) (b j) := by
    have hev : ∀ {x : ℝ}, 0 < x → ∀ᶠ δ in 𝓝[>] (0 : ℝ), 4 * δ ≤ x := fun {x} hx => by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (show (0 : ℝ) < x / 4 by linarith))] with δ hδ
      linarith
    have hpos : ∀ {u v : ℝ}, circleDist u v ≠ 0 → 0 < circleDist u v := fun h =>
      (circleDist_nonneg _ _).lt_of_ne' h
    refine (eventually_mem_nhdsWithin.and ((eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds Real.pi_pos)).and ((eventually_all.2 fun l => hev (hpos (hne_ab l))).and
      (eventually_all.2 fun l => ?_)))).exists
    rcases eq_or_ne l j with rfl | hl
    · exact Eventually.of_forall fun δ h => absurd rfl h
    filter_upwards [hev (hpos (hne l hl).1), hev (hpos (hne l hl).2)] with δ h1 h2 _
    exact ⟨h1, h2⟩
  refine ⟨η1, hη1, fun η0 hη0 σ => ?_⟩
  have hsep : ∀ l, 4 * η0 ≤ circleDist (a l) (b j) := fun l => by linarith [hsepab l, hη0.2]
  have hsepb : ∀ l, l ≠ j → 4 * η0 ≤ circleDist (b l) (b j) := fun l hl => by
    linarith [(hsep' l hl).2, hη0.2]
  have hsepa : ∀ l, l ≠ j → 4 * η0 ≤ circleDist (a l) (a j) := fun l hl => by
    linarith [(hsep' l hl).1, hη0.2]
  have hb : ∀ᶠ r in 𝓝[>] 0, CurveBounds (pushCurve κ e a μ r σ) (centres a b) r η C :=
    eventually_of_mem (Ioo_mem_nhdsGT hr0) fun r hr => hbounds r hr σ
  obtain ⟨hlim, hM⟩ := tendsto_integral_arc hκ hμ hab hτ hη0.1 (by linarith [hη0.2]) hsep hsepb
    hsepa hb
  obtain ⟨K, hK0, hK⟩ := exists_bound_far hκ hper hμ honly hη0.1 hb
  have hevK : ∀ᶠ r in 𝓝[>] (0 : ℝ), CurveBounds (pushCurve κ e a μ r σ) (centres a b) r η C ∧
      6 * r ≤ η0 ∧ √r < Real.pi ∧ 3 * r < Real.pi ∧ 0 < r ∧
      ∀ u ∈ window r (a j), ∀ v ∈ Ico 0 (2 * Real.pi),
        η0 < circleDist v (b j) → |chordDensity (pushCurve κ e a μ r σ) u v| ≤
          K * (1 + 1 / √r) +
            {v | circleDist v (a j) ≤ √r}.indicator (fun _ => K * (1 + 1 / r)) v := by
    filter_upwards [hb, tendsto_ball_arc hη0.1, hK, (tendsto_nhdsWithin_of_tendsto_nhds
      (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero)).eventually (gt_mem_nhds Real.pi_pos)]
      with r h1 ⟨h2, h3, h4⟩ h5 h6
    exact ⟨h1, h3, h6, h4, h2, h5⟩
  have hind : ∀ {r : ℝ}, 0 < r → ∀ v,
      {v | circleDist v (a j) ≤ √r}.indicator (fun _ => K * (1 + 1 / r)) v ≤ K * (1 + 1 / r) :=
    fun {r} hr v => indicator_le_self' (fun _ _ => by positivity) v
  refine ⟨hlim, ?_, ?_, _, hM⟩
  · set F : Set ℝ := Ico 0 (2 * Real.pi) \ {v | circleDist v (b j) ≤ η0} with hF
    have hFm : MeasurableSet F := measurableSet_Ico.diff
      (isClosed_le (continuous_circleDist _) continuous_const).measurableSet
    refine squeeze_zero' (g := fun r => 12 * Real.pi * K * (r + √r) + 12 * K * (r * √r + √r))
      (Eventually.of_forall fun r => integral_nonneg fun z => abs_nonneg _) ?_
      (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 0 (by simp)))
    filter_upwards [hevK] with r ⟨h, hr6, hsπ, hr3, hr, hKr⟩
    set S : Set ℝ := {v | circleDist v (a j) ≤ √r} with hS
    set g : ℝ → ℝ := fun v => K * (1 + 1 / √r) + S.indicator (fun _ => K * (1 + 1 / r)) v with hg
    have hg0 : ∀ v, 0 ≤ g v := fun v =>
      add_nonneg (by positivity) (indicator_nonneg (fun _ _ => by positivity) v)
    have hSm : MeasurableSet S :=
      (isClosed_le (continuous_circleDist _) continuous_const).measurableSet
    have hcint : ∀ c : ℝ, IntegrableOn (fun _ => c) (Ico 0 (2 * Real.pi)) := fun c =>
      integrableOn_const measure_Ico_lt_top.ne
    have hgint : IntegrableOn g (Ico 0 (2 * Real.pi)) :=
      (hcint _).add ((hcint _).indicator hSm)
    have hgm : Measurable g := measurable_const.add (measurable_const.indicator hSm)
    set W := Ico 0 (2 * Real.pi) ∩ window r (a j) with hW
    have hWm : MeasurableSet W := measurableSet_window r _
    have hbound : ∀ z ∈ W ×ˢ F, |chordDensity (pushCurve κ e a μ r σ) z.1 z.2| ≤ g z.2 :=
      fun z hz => hKr z.1 hz.1.2 z.2 hz.2.1 (not_le.1 hz.2.2)
    have hg' : ∀ v, g v ≤ K * (1 + 1 / √r) + K * (1 + 1 / r) := fun v =>
      by have := hind hr v; simp only [hg]; linarith
    calc ∫ z in W ×ˢ F, |chordDensity (pushCurve κ e a μ r σ) z.1 z.2|
        ≤ ∫ z in W ×ˢ F, g z.2 := setIntegral_mono_on
          (integrableOn_chordDensity h.smooth hWm hFm inter_subset_left sdiff_subset
            fun u hu v hv =>
            (hbound (u, v) ⟨hu, hv⟩).trans (hg' v)).abs
          (Measure.integrableOn_of_bounded (M := K * (1 + 1 / √r) + K * (1 + 1 / r))
            (measure_rect_lt_top inter_subset_left sdiff_subset).ne
            (hgm.comp measurable_snd).aestronglyMeasurable
            (ae_of_all _ fun z => by
              rw [Real.norm_of_nonneg (hg0 _)]
              exact hg' _))
          (hWm.prod hFm) hbound
      _ = (∫ _ in W, (1 : ℝ)) * ∫ v in F, g v := by
          rw [Measure.volume_eq_prod]
          simpa using setIntegral_prod_mul (μ := volume) (ν := volume) (fun _ : ℝ => (1 : ℝ)) g W F
      _ ≤ (∫ _ in W, (1 : ℝ)) * ∫ v in Ico 0 (2 * Real.pi), g v := by
          refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun _ => zero_le_one)
          exact setIntegral_mono_set hgint (ae_of_all _ hg0) sdiff_subset.eventuallyLE
      _ = 6 * r * (2 * Real.pi * (K * (1 + 1 / √r)) + 2 * √r * (K * (1 + 1 / r))) := by
          congr 1
          · rw [hW, window, setIntegral_const_period_inter (by positivity) hr3]
            ring
          · rw [hg, integral_add (hcint _) ((hcint _).indicator hSm), setIntegral_indicator hSm,
              setIntegral_const_period_inter (Real.sqrt_nonneg r) hsπ]
            simp [Real.volume_real_Ico_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)]
      _ = 12 * Real.pi * K * (r + √r) + 12 * K * (r * √r + √r) := by
          have hs : 0 < √r := Real.sqrt_pos.2 hr
          have hsq : √r ^ 2 = r := Real.sq_sqrt hr.le
          generalize √r = s at hs hsq ⊢
          subst hsq
          field_simp
          ring
  · filter_upwards [hevK] with r ⟨h, hr6, _, _, hr, hKr⟩
    refine integrableOn_chordDensity h.smooth (measurableSet_window r _) measurableSet_Ico
      inter_subset_left subset_rfl (K := C ^ 4 / r ^ 2 + (K * (1 + 1 / √r) + K * (1 + 1 / r)))
      fun u hu v hv => ?_
    have h1 : 0 ≤ C ^ 4 / r ^ 2 := by positivity
    have h2 : 0 ≤ K * (1 + 1 / √r) + K * (1 + 1 / r) := by positivity
    rcases le_or_gt (circleDist v (b j)) η0 with hvb | hvb
    · refine (abs_chordDensity_le_arc h hr6 hsep hsepb hu.2 hvb).trans
        (le_add_of_le_of_nonneg ?_ h2)
      refine div_le_div_of_nonneg_left (by have := h.one_le; positivity) (pow_pos hr 2)
        (pow_le_pow_left₀ hr.le (by linarith [circleDist_nonneg v (b j)]) 2)
    · exact (hKr u hu.2 v hv hvb).trans
        (le_add_of_nonneg_of_le h1 (add_le_add_right (hind hr v) _))

end Jacobi.Universality
