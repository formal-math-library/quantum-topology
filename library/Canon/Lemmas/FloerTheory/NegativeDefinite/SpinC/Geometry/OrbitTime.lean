/-
A time along the orbits of a handle which both ends see alike.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Times along the orbits

Along an orbit between two ends let `s` and `s'` be coordinates with `u s s' = 1`, where `u` is
zero on the orbits that stay at a zero.  With `a (a + 1) = u` the function
`log ((1 + (1 + a) s) / (1 + a s))` is a time from the first end: the times from the two ends add
up to `log ((1 + a) / a)`, which is long near `u = 0`.

## Main definitions

* `FloerTheory.NegativeDefinite.SpinC.orbitTime`, `orbitLength`: the time and the whole time.
* `FloerTheory.NegativeDefinite.SpinC.orbitCoord`: the coordinate at a time.
* `FloerTheory.NegativeDefinite.SpinC.orbitSpeed`: the multiple of `s ∂ₛ` of unit speed.
-/

open Set Filter Topology Real

noncomputable section

namespace FloerTheory.NegativeDefinite.SpinC

/-- The root `a ≥ 0` of `a (a + 1) = u`. -/
def orbitRoot (u : ℝ) : ℝ := (sqrt (1 + 4 * u) - 1) / 2

/-- The time of the point with coordinate `s` of an orbit. -/
def orbitTime (u s : ℝ) : ℝ := log ((1 + (1 + orbitRoot u) * s) / (1 + orbitRoot u * s))

/-- The whole time of an orbit. -/
def orbitLength (u : ℝ) : ℝ := log ((1 + orbitRoot u) / orbitRoot u)

/-- The coordinate of the point at a time. -/
def orbitCoord (u t : ℝ) : ℝ := (exp t - 1) / (1 + orbitRoot u - orbitRoot u * exp t)

/-- The multiple of `∂ₛ` in which the time grows at unit speed. -/
def orbitSpeed (u s : ℝ) : ℝ := (1 + (1 + orbitRoot u) * s) * (1 + orbitRoot u * s)

theorem orbitRoot_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ orbitRoot u := by
  have : 1 ≤ sqrt (1 + 4 * u) := one_le_sqrt.2 (by linarith)
  unfold orbitRoot
  linarith

theorem orbitRoot_mul {u : ℝ} (hu : 0 ≤ u) : orbitRoot u * (1 + orbitRoot u) = u := by
  have := mul_self_sqrt (show (0 : ℝ) ≤ 1 + 4 * u by linarith)
  unfold orbitRoot
  nlinarith

theorem orbitRoot_pos {u : ℝ} (hu : 0 < u) : 0 < orbitRoot u :=
  (orbitRoot_nonneg hu.le).lt_of_ne fun h => hu.ne' (by rw [← orbitRoot_mul hu.le, ← h, zero_mul])

@[simp] theorem orbitRoot_zero : orbitRoot 0 = 0 := by simp [orbitRoot]

theorem continuous_orbitRoot : Continuous orbitRoot := by
  unfold orbitRoot
  fun_prop

/-- The factors of the time are positive. -/
theorem orbit_factors_pos {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) :
    0 < 1 + (1 + orbitRoot u) * s ∧ 0 < 1 + orbitRoot u * s := by
  have := orbitRoot_nonneg hu
  constructor <;> positivity

@[simp] theorem orbitTime_zero (u : ℝ) : orbitTime u 0 = 0 := by simp [orbitTime]

theorem orbitTime_nonneg {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) : 0 ≤ orbitTime u s := by
  refine log_nonneg ?_
  rw [one_le_div (orbit_factors_pos hu hs).2]
  nlinarith

theorem orbitSpeed_pos {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) : 0 < orbitSpeed u s :=
  mul_pos (orbit_factors_pos hu hs).1 (orbit_factors_pos hu hs).2

theorem orbitLength_pos {u : ℝ} (hu : 0 < u) : 0 < orbitLength u := by
  refine log_pos ?_
  rw [one_lt_div (orbitRoot_pos hu)]
  linarith

/-- **The times from the two ends add up.** -/
theorem orbitTime_add {u s s' : ℝ} (hu : 0 < u) (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (h : u * s * s' = 1) : orbitTime u s + orbitTime u s' = orbitLength u := by
  have ha := orbitRoot_pos hu
  obtain ⟨h1, h2⟩ := orbit_factors_pos hu.le hs
  obtain ⟨h3, h4⟩ := orbit_factors_pos hu.le hs'
  rw [orbitTime, orbitTime, ← log_mul (by positivity) (by positivity), orbitLength]
  congr 1
  rw [← orbitRoot_mul hu.le] at h
  field_simp
  linear_combination h

/-- The two speeds are the same multiple of `s ∂ₛ = -s' ∂ₛ'`. -/
theorem orbitSpeed_mul {u s s' : ℝ} (hu : 0 < u) (h : u * s * s' = 1) :
    orbitSpeed u s * s' = orbitSpeed u s' * s := by
  rw [← orbitRoot_mul hu.le] at h
  unfold orbitSpeed
  linear_combination (s - s') * h

theorem orbitTime_lt_orbitLength {u s : ℝ} (hu : 0 < u) (hs : 0 ≤ s) :
    orbitTime u s < orbitLength u := by
  have ha := orbitRoot_pos hu
  refine log_lt_log (div_pos (orbit_factors_pos hu.le hs).1 (orbit_factors_pos hu.le hs).2) ?_
  rw [div_lt_div_iff₀ (orbit_factors_pos hu.le hs).2 ha]
  nlinarith

/-- A time not yet the whole one has a coordinate. -/
theorem orbitCoord_spec {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) (h : 0 < u → t < orbitLength u) :
    0 < 1 + orbitRoot u - orbitRoot u * exp t ∧ 0 ≤ orbitCoord u t ∧
      orbitTime u (orbitCoord u t) = t := by
  set a := orbitRoot u with ha
  have ha0 := orbitRoot_nonneg hu
  have he : 1 ≤ exp t := one_le_exp ht
  have hd : 0 < 1 + a - a * exp t := by
    rcases hu.lt_or_eq with hu' | hu'
    · have := exp_lt_exp.2 (h hu')
      rw [orbitLength, exp_log (div_pos (by linarith) (orbitRoot_pos hu')), ← ha,
        lt_div_iff₀ (orbitRoot_pos hu')] at this
      linarith
    · rw [ha, ← hu', orbitRoot_zero]
      norm_num
  refine ⟨hd, div_nonneg (by linarith) hd.le, ?_⟩
  rw [orbitTime, orbitCoord, ← ha]
  have key : (1 + (1 + a) * ((exp t - 1) / (1 + a - a * exp t))) /
      (1 + a * ((exp t - 1) / (1 + a - a * exp t))) = exp t := by
    rw [div_eq_iff (by positivity)]
    field_simp
    ring
  rw [key, log_exp]

theorem orbitCoord_orbitTime {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) :
    orbitCoord u (orbitTime u s) = s := by
  obtain ⟨h1, h2⟩ := orbit_factors_pos hu hs
  rw [orbitCoord, orbitTime, exp_log (div_pos h1 h2)]
  have : 1 + orbitRoot u - orbitRoot u * ((1 + (1 + orbitRoot u) * s) / (1 + orbitRoot u * s)) =
      1 / (1 + orbitRoot u * s) := by
    field_simp
    ring
  rw [this]
  field_simp
  ring

theorem continuousOn_orbitTime :
    ContinuousOn (fun q : ℝ × ℝ => orbitTime q.1 q.2) (Ici 0 ×ˢ Ici 0) := by
  have hc := continuous_orbitRoot
  refine ContinuousOn.log ((Continuous.continuousOn (by fun_prop)).div
    (Continuous.continuousOn (by fun_prop)) fun q hq => (orbit_factors_pos hq.1 hq.2).2.ne')
    fun q hq => (div_pos (orbit_factors_pos hq.1 hq.2).1 (orbit_factors_pos hq.1 hq.2).2).ne'

theorem continuousAt_orbitLength {u : ℝ} (hu : 0 < u) : ContinuousAt orbitLength u :=
  ((continuousAt_const.add continuous_orbitRoot.continuousAt).div
    continuous_orbitRoot.continuousAt (orbitRoot_pos hu).ne').log
    (div_pos (show 0 < 1 + orbitRoot u by linarith [orbitRoot_pos hu]) (orbitRoot_pos hu)).ne'

/-- The coordinate is continuous where it is one. -/
theorem continuousAt_orbitCoord {u t : ℝ}
    (hd : 1 + orbitRoot u - orbitRoot u * exp t ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ => orbitCoord q.1 q.2) (u, t) := by
  have hc := continuous_orbitRoot
  exact (Continuous.continuousAt (by fun_prop)).div (Continuous.continuousAt (by fun_prop)) hd

/-- The time is continuous in non-negative variables. -/
theorem continuousAt_orbitTime_comp {Z : Type*} [TopologicalSpace Z] {f g : Z → ℝ} {z : Z}
    (hf : ContinuousAt f z) (hg : ContinuousAt g z) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    ContinuousAt (fun x => orbitTime (f x) (g x)) z :=
  ContinuousWithinAt.tendsto (continuousOn_orbitTime (f z, g z) ⟨hf0 z, hg0 z⟩) |>.comp
    (f := fun x => (f x, g x))
    (tendsto_nhdsWithin_iff.2 ⟨hf.prodMk hg, Eventually.of_forall fun x => ⟨hf0 x, hg0 x⟩⟩)

/-- The whole time is continuous in a positive variable. -/
theorem continuousAt_orbitLength_comp {Z : Type*} [TopologicalSpace Z] {f : Z → ℝ} {z : Z}
    (hf : ContinuousAt f z) (h : 0 < f z) : ContinuousAt (fun x => orbitLength (f x)) z :=
  ContinuousAt.comp (g := orbitLength) (f := f) (continuousAt_orbitLength h) hf

/-- The coordinate is continuous in variables where it is one. -/
theorem continuousAt_orbitCoord_comp {Z : Type*} [TopologicalSpace Z] {f g : Z → ℝ} {z : Z}
    (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (hd : 1 + orbitRoot (f z) - orbitRoot (f z) * exp (g z) ≠ 0) :
    ContinuousAt (fun x => orbitCoord (f x) (g x)) z :=
  ContinuousAt.comp (g := fun q : ℝ × ℝ => orbitCoord q.1 q.2) (f := fun x => (f x, g x))
    (continuousAt_orbitCoord hd) (hf.prodMk hg)

/-- Orbits near the zero are long. -/
theorem eventually_lt_orbitLength (n : ℝ) : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < u → n < orbitLength u := by
  have h : ∀ᶠ u in 𝓝 (0 : ℝ), orbitRoot u < exp (-n) :=
    (continuous_orbitRoot.tendsto' 0 0 orbitRoot_zero).eventually (eventually_lt_nhds (exp_pos _))
  filter_upwards [h] with u hu hpos
  have ha := orbitRoot_pos hpos
  rw [orbitLength, lt_log_iff_exp_lt (div_pos (by linarith) ha), lt_div_iff₀ ha]
  have := mul_lt_mul_of_pos_left hu (exp_pos n)
  rw [← exp_add, add_neg_cancel, exp_zero] at this
  linarith

end FloerTheory.NegativeDefinite.SpinC

end
