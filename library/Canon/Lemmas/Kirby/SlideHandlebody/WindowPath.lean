/-
The path of a band sum and of its finger through the window of a slide.
-/
import Canon.Lemmas.Analysis.Staircase
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The path through the window of a slide

A band sum with rounded caps runs, in the coordinates `(x, y)` of its band, from the side `x = -1`
at height `-9/16` to the side `x = 1`, round the far component and back at height `9/16`.  With
`480 t` as parameter the caps occupy `[224, 240]` and `[464, 480]`.  `windowTime` is the time on the
far component, constant up to `233` and from `471` on, and `windowX` the coordinate `x`.  Reflected
by a decreasing `r` the time gives `windowHeight`, the height of the finger that replaces the way
round the far component.

## Main definitions

* `Kirby.SlideHandlebody.ramp`, `Kirby.SlideHandlebody.shiftShare`.
* `Kirby.SlideHandlebody.windowX`, `Kirby.SlideHandlebody.windowTime`,
  `Kirby.SlideHandlebody.windowHeight`.

## Main results

* `Kirby.SlideHandlebody.windowHeight_injOn`: the finger has no double point.
* `Kirby.SlideHandlebody.windowTime_injOn`: nor has the path in the coordinates `(x, time)`.
-/

open Set Filter Real
open scoped ContDiff Topology

noncomputable section

namespace Kirby.SlideHandlebody

/-- Zero up to `0` and the identity from `1/16` on, with positive slope in between. -/
def ramp (v : ℝ) : ℝ := v * smoothTransition (16 * v)

/-- The ramp is smooth. -/
theorem contDiff_ramp : ContDiff ℝ ∞ ramp :=
  contDiff_id.mul (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))

/-- Up to `0` the ramp vanishes. -/
theorem ramp_of_nonpos {v : ℝ} (h : v ≤ 0) : ramp v = 0 := by
  rw [ramp, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- From `1/16` on the ramp is the identity. -/
theorem ramp_of_ge {v : ℝ} (h : 1 / 16 ≤ v) : ramp v = v := by
  rw [ramp, smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The ramp is nonnegative. -/
theorem ramp_nonneg (v : ℝ) : 0 ≤ ramp v := by
  rcases le_total v 0 with h | h
  · rw [ramp_of_nonpos h]
  · exact mul_nonneg h (smoothTransition.nonneg _)

/-- The ramp stays below the identity and `0`. -/
theorem ramp_le_max (v : ℝ) : ramp v ≤ max v 0 := by
  rcases le_total v 0 with h | h
  · rw [ramp_of_nonpos h]; exact le_max_right _ _
  · exact (mul_le_of_le_one_right h (smoothTransition.le_one _)).trans (le_max_left _ _)

/-- Up to `0` the slope of the ramp is `0`, from `1/16` on it is one, in between positive. -/
theorem deriv_ramp (v : ℝ) :
    0 ≤ deriv ramp v ∧ (v ≤ 0 → deriv ramp v = 0) ∧ (0 < v → 0 < deriv ramp v) ∧
      (1 / 16 ≤ v → deriv ramp v = 1) := by
  have hd : HasDerivAt ramp
      (smoothTransition (16 * v) + v * (deriv smoothTransition (16 * v) * 16)) v := by
    have h := ((smoothTransition.contDiff (n := 1)).differentiable (by simp)
      (16 * v)).hasDerivAt.comp v ((hasDerivAt_id' v).const_mul (16 : ℝ))
    exact ((hasDerivAt_id' v).fun_mul h).congr_deriv (by simp)
  have hm : 0 ≤ deriv smoothTransition (16 * v) := smoothTransition.monotone.deriv_nonneg
  rw [hd.deriv]
  have hflat : (16 * v ≤ 0 ∨ 1 ≤ 16 * v) → deriv smoothTransition (16 * v) = 0 := by
    rintro (h | h)
    · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x => by
        rw [smoothTransition.zero_of_nonpos h]; exact smoothTransition.nonneg x)
    · exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun x => by
        rw [smoothTransition.one_of_one_le h]; exact smoothTransition.le_one x)
  refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases le_total v 0 with h | h
    · rw [hflat (.inl (by linarith)), smoothTransition.zero_of_nonpos (by linarith)]; simp
    · have := smoothTransition.nonneg (16 * v)
      positivity
  · rw [hflat (.inl (by linarith)), smoothTransition.zero_of_nonpos (by linarith)]; simp
  · have := smoothTransition.pos_of_pos (show (0 : ℝ) < 16 * v by linarith)
    nlinarith [mul_nonneg h.le hm]
  · rw [hflat (.inr (by linarith)), smoothTransition.one_of_one_le (by linarith)]; simp

/-- The ramp in an affine parameter. -/
theorem hasDerivAt_ramp_affine (m c t : ℝ) :
    HasDerivAt (fun t => ramp (m * t + c)) (deriv ramp (m * t + c) * m) t := by
  have h := ((hasDerivAt_id' t).const_mul m).add_const c
  simpa [Function.comp_def] using
    ((contDiff_ramp.differentiable (by simp)) (m * t + c)).hasDerivAt.comp t h

/-- The share of the side `x = 1` in a rounded cap, in the parameter of the cap. -/
def shiftShare (ε u : ℝ) : ℝ := smoothTransition ((u - (7 / 256 - ε)) / (1 / 128 + 2 * ε))

variable {ε : ℝ}

/-- The share is smooth. -/
theorem contDiff_shiftShare (ε : ℝ) : ContDiff ℝ ∞ (shiftShare ε) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The share lies in `[0, 1]`. -/
theorem shiftShare_mem (ε u : ℝ) : shiftShare ε u ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- Before the change the share is `0`. -/
theorem shiftShare_of_le (hε : 0 ≤ ε) {u : ℝ} (h : u ≤ 7 / 256 - ε) : shiftShare ε u = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- After the change the share is `1`. -/
theorem shiftShare_of_ge (hε : 0 ≤ ε) {u : ℝ} (h : 9 / 256 + ε ≤ u) : shiftShare ε u = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- The share is monotone. -/
theorem monotone_shiftShare (hε : 0 ≤ ε) : Monotone (shiftShare ε) := fun _ _ h =>
  smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))

/-- During the change the share has positive slope. -/
theorem deriv_shiftShare_pos (hε : 0 ≤ ε) {u : ℝ} (h : u ∈ Ioo (7 / 256 - ε) (9 / 256 + ε)) :
    0 < deriv (shiftShare ε) u := by
  have hw : (0 : ℝ) < 1 / 128 + 2 * ε := by linarith
  have hd : HasDerivAt (shiftShare ε)
      (deriv smoothTransition ((u - (7 / 256 - ε)) / (1 / 128 + 2 * ε)) *
        (1 / (1 / 128 + 2 * ε))) u := by
    have := ((smoothTransition.contDiff (n := 1)).differentiable (by simp)
      ((u - (7 / 256 - ε)) / (1 / 128 + 2 * ε))).hasDerivAt.comp u
        (((hasDerivAt_id' u).sub_const (7 / 256 - ε)).div_const (1 / 128 + 2 * ε))
    unfold shiftShare
    simpa [Function.comp_def] using this
  rw [hd.deriv]
  exact mul_pos (deriv_smoothTransition_pos (div_pos (by linarith [h.1]) hw)
    ((div_lt_one hw).2 (by linarith [h.2]))) (by positivity)

/-- Outside the change the slope of the share is `0`. -/
theorem deriv_shiftShare_eq_zero (hε : 0 ≤ ε) {u : ℝ}
    (h : u ≤ 7 / 256 - ε ∨ 9 / 256 + ε ≤ u) : deriv (shiftShare ε) u = 0 := by
  rcases h with h | h
  · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x => ?_)
    exact (shiftShare_of_le hε h).le.trans (shiftShare_mem ε x).1
  · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun x => ?_)
    exact (shiftShare_mem ε x).2.trans (shiftShare_of_ge hε h).ge

/-- For small `ε` the share is nearly `0` at `7/256` and nearly `1` at `9/256`. -/
theorem exists_shiftShare_bounds {δ b : ℝ} (hδ : 0 < δ) (hb : 0 < b) :
    ∃ ε > 0, ε ≤ b ∧ shiftShare ε (7 / 256) < δ ∧ 1 - δ < shiftShare ε (9 / 256) := by
  have hc : ∀ u : ℝ, Tendsto (fun ε => shiftShare ε u) (𝓝 0) (𝓝 (shiftShare 0 u)) := fun u => by
    refine (smoothTransition.continuous.continuousAt.comp ?_ : ContinuousAt (fun ε : ℝ =>
      smoothTransition ((u - (7 / 256 - ε)) / (1 / 128 + 2 * ε))) 0).tendsto
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have h0 := (hc (7 / 256)).eventually_lt_const
    (show shiftShare 0 (7 / 256) < δ by rw [shiftShare_of_le le_rfl (by norm_num)]; exact hδ)
  have h1 := (hc (9 / 256)).eventually_const_lt
    (show 1 - δ < shiftShare 0 (9 / 256) by rw [shiftShare_of_ge le_rfl (by norm_num)]; linarith)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (h0.and h1)
  refine ⟨min (ρ / 2) b, lt_min (half_pos hρ) hb, min_le_right _ _, hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hρ) hb)]
  linarith [min_le_left (ρ / 2) b]

/-- The coordinate `x` along the band sum. -/
def windowX (ε t : ℝ) : ℝ :=
  -1 + 2 * shiftShare ε (15 / 8 * t - 7 / 8) - 2 * shiftShare ε (15 / 8 * t - 29 / 16)

/-- The time on the far component along the band sum. -/
def windowTime (t : ℝ) : ℝ :=
  15 / 8 * t - 3 / 4 + (ramp (30 * t - 233 / 16) - (30 * t - 233 / 16)) / 16 -
    (ramp (-30 * t + 471 / 16) - (-30 * t + 471 / 16)) / 16

/-- The height of the finger, `r` reflecting the time on the far component. -/
def windowHeight (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 - 16 * r (windowTime t) - ramp (-30 * t + 231 / 16) + ramp (30 * t - 473 / 16)

/-- The coordinate `x` is smooth. -/
theorem contDiff_windowX (ε : ℝ) : ContDiff ℝ ∞ (windowX ε) := by
  have h := fun c => (contDiff_shiftShare ε).comp
    ((contDiff_const (c := (15 / 8 : ℝ))).mul contDiff_id |>.sub (contDiff_const (c := c)))
  exact (contDiff_const.add (contDiff_const.mul (h _))).sub (contDiff_const.mul (h _))

/-- The time is smooth. -/
theorem contDiff_windowTime : ContDiff ℝ ∞ windowTime := by
  have h := fun m c => contDiff_ramp.comp
    ((contDiff_const (c := (m : ℝ))).mul contDiff_id |>.add (contDiff_const (c := (c : ℝ))))
  unfold windowTime
  refine (ContDiff.add (by fun_prop) (((?_ : ContDiff ℝ ∞ fun t => ramp (30 * t - 233 / 16)).sub
    (by fun_prop)).div_const _)).sub (((h _ _).sub (by fun_prop)).div_const _)
  simpa [sub_eq_add_neg, Function.comp_def] using h 30 (-(233 / 16))

/-- The height of the finger is smooth. -/
theorem contDiff_windowHeight {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (windowHeight r) := by
  unfold windowHeight
  exact ((contDiff_const.sub (contDiff_const.mul (hr.comp contDiff_windowTime))).sub
    (contDiff_ramp.comp (by fun_prop))).add (contDiff_ramp.comp (by fun_prop))

/-- `-1` before the first change and after the second. -/
theorem windowX_of_outside (hε : 0 ≤ ε) {t : ℝ}
    (h : 480 * t ≤ 231 - 256 * ε ∨ 473 + 256 * ε ≤ 480 * t) : windowX ε t = -1 := by
  rcases h with h | h
  · rw [windowX, shiftShare_of_le hε (by linarith), shiftShare_of_le hε (by linarith)]; ring
  · rw [windowX, shiftShare_of_ge hε (by linarith), shiftShare_of_ge hε (by linarith)]; ring

/-- `1` between the two changes. -/
theorem windowX_of_middle (hε : 0 ≤ ε) {t : ℝ} (h : 233 + 256 * ε ≤ 480 * t)
    (h' : 480 * t ≤ 471 - 256 * ε) : windowX ε t = 1 := by
  rw [windowX, shiftShare_of_ge hε (by linarith), shiftShare_of_le hε (by linarith)]; ring

/-- The first half of the path. -/
theorem windowX_of_left (hε : 0 ≤ ε) {t : ℝ} (h : 480 * t ≤ 471 - 256 * ε) :
    windowX ε t = -1 + 2 * shiftShare ε (15 / 8 * t - 7 / 8) := by
  rw [windowX, shiftShare_of_le hε (u := 15 / 8 * t - 29 / 16) (by linarith)]; ring

/-- The second half of the path. -/
theorem windowX_of_right (hε : 0 ≤ ε) {t : ℝ} (h : 233 + 256 * ε ≤ 480 * t) :
    windowX ε t = 1 - 2 * shiftShare ε (15 / 8 * t - 29 / 16) := by
  rw [windowX, shiftShare_of_ge hε (u := 15 / 8 * t - 7 / 8) (by linarith)]; ring

/-- The path stays between the sides. -/
theorem abs_windowX_le (hε : 0 ≤ ε) (t : ℝ) : |windowX ε t| ≤ 1 := by
  have h := shiftShare_mem ε (15 / 8 * t - 7 / 8)
  have h' := shiftShare_mem ε (15 / 8 * t - 29 / 16)
  have hle : shiftShare ε (15 / 8 * t - 29 / 16) ≤ shiftShare ε (15 / 8 * t - 7 / 8) :=
    monotone_shiftShare hε (by linarith)
  rw [windowX, abs_le]
  constructor <;> linarith [h.1, h.2, h'.1, h'.2]

/-- The slope of `x`. -/
theorem hasDerivAt_windowX (ε t : ℝ) : HasDerivAt (windowX ε)
    (15 / 4 * (deriv (shiftShare ε) (15 / 8 * t - 7 / 8) -
      deriv (shiftShare ε) (15 / 8 * t - 29 / 16))) t := by
  have h : ∀ c, HasDerivAt (fun t => shiftShare ε (15 / 8 * t - c))
      (deriv (shiftShare ε) (15 / 8 * t - c) * (15 / 8)) t := fun c => by
    simpa [Function.comp_def] using ((contDiff_shiftShare ε).differentiable (by simp)
      (15 / 8 * t - c)).hasDerivAt.comp t
        (((hasDerivAt_id' t).const_mul (15 / 8 : ℝ)).sub_const c)
  exact ((((h _).const_mul 2).const_add (-1)).sub ((h _).const_mul 2)).congr_deriv (by ring)

/-- The first change is upwards and the second downwards. -/
theorem deriv_windowX_ne_zero (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 256) {t : ℝ}
    (h : 480 * t ∈ Ioo (231 - 256 * ε) (233 + 256 * ε) ∨
      480 * t ∈ Ioo (471 - 256 * ε) (473 + 256 * ε)) :
    deriv (windowX ε) t ≠ 0 := by
  rw [(hasDerivAt_windowX ε t).deriv]
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [deriv_shiftShare_eq_zero hε (u := 15 / 8 * t - 29 / 16) (.inl (by linarith)), sub_zero]
    exact (mul_pos (by norm_num) (deriv_shiftShare_pos hε ⟨by linarith, by linarith⟩)).ne'
  · rw [deriv_shiftShare_eq_zero hε (u := 15 / 8 * t - 7 / 8) (.inr (by linarith)), zero_sub,
      mul_neg, neg_ne_zero]
    exact (mul_pos (by norm_num) (deriv_shiftShare_pos hε ⟨by linarith, by linarith⟩)).ne'

/-- Up to `233` the time stands at `41/256`. -/
theorem windowTime_of_le {t : ℝ} (h : 480 * t ≤ 233) : windowTime t = 41 / 256 := by
  rw [windowTime, ramp_of_nonpos (by linarith), ramp_of_ge (by linarith)]; ring

/-- From `471` on the time stands at `279/256`. -/
theorem windowTime_of_ge {t : ℝ} (h : 471 ≤ 480 * t) : windowTime t = 279 / 256 := by
  rw [windowTime, ramp_of_ge (by linarith), ramp_of_nonpos (by linarith)]; ring

/-- Between the caps the time is that of the far component. -/
theorem windowTime_of_middle {t : ℝ} (h : 234 ≤ 480 * t) (h' : 480 * t ≤ 470) :
    windowTime t = 15 / 8 * t - 3 / 4 := by
  rw [windowTime, ramp_of_ge (by linarith), ramp_of_ge (by linarith)]; ring

/-- The slope of the time. -/
theorem hasDerivAt_windowTime (t : ℝ) : HasDerivAt windowTime
    (15 / 8 * (deriv ramp (30 * t - 233 / 16) + deriv ramp (-30 * t + 471 / 16) - 1)) t := by
  have h₁ := hasDerivAt_ramp_affine 30 (-(233 / 16)) t
  simp only [← sub_eq_add_neg] at h₁
  have h₂ := hasDerivAt_ramp_affine (-30) (471 / 16) t
  exact (((((hasDerivAt_id' t).const_mul (15 / 8 : ℝ)).sub_const (3 / 4)).add
    ((h₁.sub (((hasDerivAt_id' t).const_mul (30 : ℝ)).sub_const (233 / 16))).div_const 16)).sub
    ((h₂.sub (((hasDerivAt_id' t).const_mul (-30 : ℝ)).add_const (471 / 16))).div_const
      16)).congr_deriv (by ring)

/-- The time does not fall, and rises between `233` and `471`. -/
theorem deriv_windowTime (t : ℝ) :
    0 ≤ deriv windowTime t ∧ (480 * t ∈ Ioo (233 : ℝ) 471 → 0 < deriv windowTime t) := by
  rw [(hasDerivAt_windowTime t).deriv]
  obtain ⟨a0, -, a1, a2⟩ := deriv_ramp (30 * t - 233 / 16)
  obtain ⟨b0, -, b1, b2⟩ := deriv_ramp (-30 * t + 471 / 16)
  rcases le_total (480 * t) 352 with h | h
  · rw [b2 (by linarith)]
    exact ⟨by linarith, fun ht => by linarith [a1 (by linarith [ht.1])]⟩
  · rw [a2 (by linarith)]
    exact ⟨by linarith, fun ht => by linarith [b1 (by linarith [ht.2])]⟩

/-- The time is monotone. -/
theorem monotone_windowTime : Monotone windowTime :=
  monotone_of_deriv_nonneg (contDiff_windowTime.differentiable (by simp))
    fun t => (deriv_windowTime t).1

/-- The time runs from `41/256` to `279/256`. -/
theorem windowTime_mem (t : ℝ) : windowTime t ∈ Icc (41 / 256 : ℝ) (279 / 256) := by
  constructor
  · rw [← windowTime_of_le (t := min t (233 / 480))
      (by linarith [min_le_right t (233 / 480 : ℝ)])]
    exact monotone_windowTime (min_le_left _ _)
  · rw [← windowTime_of_ge (t := max t (471 / 480))
      (by linarith [le_max_right t (471 / 480 : ℝ)])]
    exact monotone_windowTime (le_max_left _ _)

/-- While the path leaves the left side the time is within `ε` of `41/256`. -/
theorem windowTime_le_add (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 256) {t : ℝ}
    (h : 480 * t ≤ 233 + 256 * ε) : windowTime t ≤ 41 / 256 + ε := by
  rw [windowTime, ramp_of_ge (v := -30 * t + 471 / 16) (by linarith)]
  rcases le_total (30 * t - 233 / 16) 0 with h' | h'
  · rw [ramp_of_nonpos h']; linarith
  · have := ramp_le_max (30 * t - 233 / 16)
    rw [max_eq_left h'] at this
    linarith

/-- While the path returns to the left side the time is within `ε` of `279/256`. -/
theorem sub_le_windowTime (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 256) {t : ℝ}
    (h : 471 - 256 * ε ≤ 480 * t) : 279 / 256 - ε ≤ windowTime t := by
  rw [windowTime, ramp_of_ge (v := 30 * t - 233 / 16) (by linarith)]
  rcases le_total (-30 * t + 471 / 16) 0 with h' | h'
  · rw [ramp_of_nonpos h']; linarith
  · have := ramp_le_max (-30 * t + 471 / 16)
    rw [max_eq_left h'] at this
    linarith

/-- Where the path is off the side `x = 1` the time is within `ε` of one of its ends. -/
theorem windowTime_near_ends (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 256) {t : ℝ} (h : windowX ε t ≠ 1) :
    (480 * t < 233 + 256 * ε ∧ windowTime t ≤ 41 / 256 + ε) ∨
    (471 - 256 * ε < 480 * t ∧ 279 / 256 - ε ≤ windowTime t) := by
  rcases lt_or_ge (480 * t) (233 + 256 * ε) with h1 | h1
  · exact .inl ⟨h1, windowTime_le_add hε hε' h1.le⟩
  rcases lt_or_ge (471 - 256 * ε) (480 * t) with h2 | h2
  · exact .inr ⟨h2, sub_le_windowTime hε hε' h2.le⟩
  · exact absurd (windowX_of_middle hε h1 h2) h

/-- **The path in `(x, time)`.** In the open window between `230` and `474` it has no double
point. -/
theorem windowTime_injOn (hε : 0 < ε) (hε' : ε ≤ 1 / 256) :
    InjOn (fun t => (windowX ε t, windowTime t))
      {t | 480 * t ∈ Ioo (231 - 256 * ε) (473 + 256 * ε)} := by
  intro s hs t ht e
  simp only [Prod.mk.injEq] at e
  by_contra hne
  wlog hlt : s < t generalizing s t
  · exact this ht hs ⟨e.1.symm, e.2.symm⟩ (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt)
      (Ne.symm hne))
  have hT : StrictMonoOn windowTime (Icc (233 / 480 : ℝ) (471 / 480)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_windowTime.continuous.continuousOn
      fun x hx => by
        rw [interior_Icc] at hx
        exact (deriv_windowTime x).2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rcases le_or_gt (480 * t) 233 with h1 | h1
  · have hm : StrictMonoOn (windowX ε) (Icc s t) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_windowX ε).continuous.continuousOn
        fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hasDerivAt_windowX ε x).deriv]
      have h0 : deriv (shiftShare ε) (15 / 8 * x - 29 / 16) = 0 :=
          deriv_shiftShare_eq_zero hε.le (.inl (by linarith [hx.2]))
      rw [h0, sub_zero]
      exact mul_pos (by norm_num) (deriv_shiftShare_pos hε.le
        ⟨by linarith [hs.1, hx.1], by linarith [hx.2]⟩)
    exact (hm (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt).ne e.1
  rcases le_or_gt 471 (480 * s) with h2 | h2
  · have hm : StrictAntiOn (windowX ε) (Icc s t) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (contDiff_windowX ε).continuous.continuousOn
        fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hasDerivAt_windowX ε x).deriv]
      have h0 : deriv (shiftShare ε) (15 / 8 * x - 7 / 8) = 0 :=
          deriv_shiftShare_eq_zero hε.le (.inr (by linarith [hx.1]))
      rw [h0, zero_sub, mul_neg, neg_lt_zero]
      exact mul_pos (by norm_num) (deriv_shiftShare_pos hε.le
        ⟨by linarith [hx.1], by linarith [ht.2, hx.2]⟩)
    exact (hm (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt).ne' e.1
  -- the time rises strictly somewhere between the two parameters
  have hst : max s (233 / 480) < min t (471 / 480) :=
    max_lt (lt_min hlt (by linarith)) (lt_min (by linarith) (by norm_num))
  have := hT ⟨le_max_right _ _, (hst.trans_le (min_le_right _ _)).le⟩
    ⟨(le_max_right _ _).trans hst.le, min_le_right _ _⟩ hst
  linarith [monotone_windowTime (le_max_left s (233 / 480)),
    monotone_windowTime (min_le_left t (471 / 480)), e.2]

section Height

variable {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr' : ∀ T, deriv r T < 0)
include hr hr'

omit hr' in
/-- The slope of the height of the finger. -/
theorem hasDerivAt_windowHeight (t : ℝ) : HasDerivAt (windowHeight r)
    (-16 * (deriv r (windowTime t) * deriv windowTime t) +
      30 * deriv ramp (-30 * t + 231 / 16) + 30 * deriv ramp (30 * t - 473 / 16)) t := by
  have h₁ := hasDerivAt_ramp_affine (-30) (231 / 16) t
  have h₂ := hasDerivAt_ramp_affine 30 (-(473 / 16)) t
  simp only [← sub_eq_add_neg] at h₂
  have h₀ := ((hr.differentiable (by simp)) (windowTime t)).hasDerivAt.comp t
    (contDiff_windowTime.differentiable (by simp) t).hasDerivAt
  exact ((((h₀.const_mul (16 : ℝ)).const_sub 2).sub h₁).add h₂).congr_deriv (by ring)

/-- The finger does not fall; it rises off the two levels, and with slope `30` near the ends. -/
theorem deriv_windowHeight (t : ℝ) :
    0 ≤ deriv (windowHeight r) t ∧
      (480 * t ∉ Icc (231 : ℝ) 233 → 480 * t ∉ Icc (471 : ℝ) 473 →
        0 < deriv (windowHeight r) t) ∧
      (480 * t ≤ 230 ∨ 474 ≤ 480 * t → deriv (windowHeight r) t = 30) := by
  rw [(hasDerivAt_windowHeight hr t).deriv]
  obtain ⟨a0, az, a1, a2⟩ := deriv_ramp (-30 * t + 231 / 16)
  obtain ⟨b0, bz, b1, b2⟩ := deriv_ramp (30 * t - 473 / 16)
  obtain ⟨c0, c1⟩ := deriv_windowTime t
  have hp : 0 ≤ -16 * (deriv r (windowTime t) * deriv windowTime t) := by
    nlinarith [mul_nonneg (neg_nonneg.2 (hr' (windowTime t)).le) c0]
  refine ⟨by linarith, fun h1 h2 => ?_, fun h => ?_⟩
  · simp only [mem_Icc, not_and_or, not_le] at h1 h2
    rcases h1 with h1 | h1
    · linarith [a1 (by linarith)]
    rcases h2 with h2 | h2
    · have := c1 ⟨h1, h2⟩
      nlinarith [mul_pos (neg_pos.2 (hr' (windowTime t))) this]
    · linarith [b1 (by linarith)]
  · have hT : deriv windowTime t = 0 := by
      rcases h with h | h
      · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x => ?_)
        exact (windowTime_of_le (by linarith)).le.trans (windowTime_mem x).1
      · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun x => ?_)
        exact (windowTime_mem x).2.trans (windowTime_of_ge (by linarith)).ge
    rcases h with h | h
    · rw [hT, a2 (by linarith), bz (by linarith)]; ring
    · rw [hT, az (by linarith), b2 (by linarith)]; ring

/-- **The finger has no double point.** -/
theorem windowHeight_injOn (hε : 0 < ε) (hε' : ε ≤ 1 / 256) :
    Function.Injective fun t => (windowX ε t, windowHeight r t) := by
  intro s t e
  simp only [Prod.mk.injEq] at e
  by_contra hne
  wlog hlt : s < t generalizing s t
  · exact this ⟨e.1.symm, e.2.symm⟩ (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hc := (contDiff_windowHeight hr).continuous
  have hmono : Monotone (windowHeight r) := monotone_of_deriv_nonneg
    ((contDiff_windowHeight hr).differentiable (by simp)) fun x => (deriv_windowHeight hr hr' x).1
  have hflat : ∀ x ∈ Ioo s t, 480 * x ∈ Icc (231 : ℝ) 233 ∨ 480 * x ∈ Icc (471 : ℝ) 473 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hconst : ∀ y ∈ Icc s t, windowHeight r y = windowHeight r s := fun y hy =>
      le_antisymm ((hmono hy.2).trans e.2.ge) (hmono hy.1)
    have : deriv (windowHeight r) x = 0 := by
      have : windowHeight r =ᶠ[𝓝 x] fun _ => windowHeight r s := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hconst y (Ioo_subset_Icc_self hy)
      rw [this.deriv_eq, deriv_const]
    exact ((deriv_windowHeight hr hr' x).2.1 hcon.1 hcon.2).ne' this
  rcases le_or_gt (480 * ((s + t) / 2)) 352 with h | h
  · have hall : ∀ x ∈ Ioo s t, 480 * x ∈ Icc (231 : ℝ) 233 := fun x hx => by
      refine (hflat x hx).resolve_right fun h2 => ?_
      rcases hflat ((s + t) / 2) ⟨by linarith, by linarith⟩ with h3 | h3
      · rcases hflat (352 / 480) ⟨by linarith [hx.1, h3.2, hx.2], by linarith [h2.1, hx.2]⟩ with
          h4 | h4 <;> linarith [h4.1, h4.2]
      · linarith [h3.1]
    have hm : StrictMonoOn (windowX ε) (Icc s t) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_windowX ε).continuous.continuousOn
        fun x hx => ?_
      rw [interior_Icc] at hx
      obtain ⟨x0, x1⟩ := hall x hx
      rw [(hasDerivAt_windowX ε x).deriv]
      have h0 : deriv (shiftShare ε) (15 / 8 * x - 29 / 16) = 0 :=
          deriv_shiftShare_eq_zero hε.le (.inl (by linarith [hx.2]))
      rw [h0, sub_zero]
      exact mul_pos (by norm_num)
        (deriv_shiftShare_pos hε.le ⟨by linarith, by linarith⟩)
    exact (hm (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt).ne e.1
  · have hall : ∀ x ∈ Ioo s t, 480 * x ∈ Icc (471 : ℝ) 473 := fun x hx => by
      refine (hflat x hx).resolve_left fun h2 => ?_
      rcases hflat ((s + t) / 2) ⟨by linarith, by linarith⟩ with h3 | h3
      · linarith [h3.2]
      · rcases hflat (352 / 480) ⟨by linarith [h2.2, hx.1], by linarith [h3.1, hx.2]⟩ with
          h4 | h4 <;> linarith [h4.1, h4.2]
    have hm : StrictAntiOn (windowX ε) (Icc s t) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (contDiff_windowX ε).continuous.continuousOn
        fun x hx => ?_
      rw [interior_Icc] at hx
      obtain ⟨x0, x1⟩ := hall x hx
      rw [(hasDerivAt_windowX ε x).deriv]
      have h0 : deriv (shiftShare ε) (15 / 8 * x - 7 / 8) = 0 :=
          deriv_shiftShare_eq_zero hε.le (.inr (by linarith [hx.1]))
      rw [h0, zero_sub, mul_neg, neg_lt_zero]
      exact mul_pos (by norm_num) (deriv_shiftShare_pos hε.le ⟨by linarith, by linarith⟩)
    exact (hm (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt).ne' e.1

end Height

end Kirby.SlideHandlebody

end
