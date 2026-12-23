/-
A monotone height profile with parabolic ends.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# A height profile for the edges of a Morse link

An edge of a Morse link runs from a minimum of the height at the level `L` to a maximum at the
level `H`.  To parametrise it over the unit interval so that the parameter is a smooth chart of
the link at both critical points, the height has to be `L + (c v) ^ 2` near `v = 0` and
`H - (c (1 - v)) ^ 2` near `v = 1`, with one constant `c` for all edges.  `Kontsevich.Plat.rise`
is such a profile: it is smooth in `c`, `L`, `H` and `v` together and, when `c ^ 2 ≤ H - L`, it
has positive derivative inside the unit interval.

## Main definitions

* `Kontsevich.Plat.step`: a smooth monotone step from `0` on `v ≤ 1 / 3` to `1` on `2 / 3 ≤ v`.
* `Kontsevich.Plat.rise c L H`: the profile.
-/

open scoped ContDiff

open Set

noncomputable section

namespace Kontsevich

namespace Plat

/-- A smooth monotone step: `0` for `v ≤ 1 / 3` and `1` for `2 / 3 ≤ v`. -/
def step (v : ℝ) : ℝ := Real.smoothTransition (3 * v - 1)

/-- The step vanishes up to `1 / 3`. -/
theorem step_of_le {v : ℝ} (hv : v ≤ 1 / 3) : step v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The step is `1` from `2 / 3` on. -/
theorem step_of_ge {v : ℝ} (hv : 2 / 3 ≤ v) : step v = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The step is nonnegative. -/
theorem step_nonneg (v : ℝ) : 0 ≤ step v := Real.smoothTransition.nonneg _

/-- The step is at most `1`. -/
theorem step_le_one (v : ℝ) : step v ≤ 1 := Real.smoothTransition.le_one _

/-- The step is smooth. -/
theorem contDiff_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The step is monotone. -/
theorem monotone_step : Monotone step := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

/-- The derivative of the step is nonnegative. -/
theorem deriv_step_nonneg (v : ℝ) : 0 ≤ deriv step v := monotone_step.deriv_nonneg

/-- The step is differentiable. -/
theorem differentiable_step : Differentiable ℝ step := contDiff_step.differentiable (by simp)

/-- The height profile of an ascending edge from the level `L` to the level `H`: it is
`L + (c v) ^ 2` for `v ≤ 1 / 3` and `H - (c (1 - v)) ^ 2` for `2 / 3 ≤ v`. -/
def rise (c L H v : ℝ) : ℝ :=
  (1 - step v) * (L + (c * v) ^ 2) + step v * (H - (c * (1 - v)) ^ 2)

/-- Up to `1 / 3` the profile is the parabola `L + (c v) ^ 2` that leaves the lower level. -/
theorem rise_of_le (c L H : ℝ) {v : ℝ} (hv : v ≤ 1 / 3) : rise c L H v = L + (c * v) ^ 2 := by
  simp [rise, step_of_le hv]

/-- From `2 / 3` on the profile is the parabola `H - (c (1 - v)) ^ 2` that arrives at the
upper level. -/
theorem rise_of_ge (c L H : ℝ) {v : ℝ} (hv : 2 / 3 ≤ v) :
    rise c L H v = H - (c * (1 - v)) ^ 2 := by
  simp [rise, step_of_ge hv]

/-- The profile starts at the lower level. -/
@[simp]
theorem rise_zero (c L H : ℝ) : rise c L H 0 = L := by
  rw [rise_of_le c L H (by norm_num)]; ring

/-- The profile ends at the upper level. -/
@[simp]
theorem rise_one (c L H : ℝ) : rise c L H 1 = H := by
  rw [rise_of_ge c L H (by norm_num)]; ring

/-- The profile is smooth in the constant, the two levels and the parameter together. -/
theorem contDiff_rise :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => rise p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have h0 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => p.1 := contDiff_fst
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => p.2.1 := contDiff_snd.fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1 := contDiff_snd.snd.fst
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.2 := contDiff_snd.snd.snd
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => step p.2.2.2 := contDiff_step.comp h3
  unfold rise
  exact ((contDiff_const.sub hs).mul (h1.add ((h0.mul h3).pow 2))).add
    (hs.mul (h2.sub ((h0.mul (contDiff_const.sub h3)).pow 2)))

/-- The derivative of the profile. -/
theorem hasDerivAt_rise (c L H v : ℝ) :
    HasDerivAt (rise c L H)
      (deriv step v * ((H - (c * (1 - v)) ^ 2) - (L + (c * v) ^ 2)) +
        2 * c ^ 2 * ((1 - step v) * v + step v * (1 - v))) v := by
  have hs : HasDerivAt step (deriv step v) v := (differentiable_step v).hasDerivAt
  have h1 : HasDerivAt (fun v : ℝ => L + (c * v) ^ 2) (2 * c ^ 2 * v) v := by
    have h : HasDerivAt (fun v : ℝ => c * v) c v := by
      simpa using HasDerivAt.const_mul c (hasDerivAt_id v)
    have h2 : HasDerivAt (fun v : ℝ => (c * v) ^ 2) (2 * (c * v) * c) v := by
      simpa using HasDerivAt.fun_pow h 2
    exact (HasDerivAt.const_add L h2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun v : ℝ => H - (c * (1 - v)) ^ 2) (2 * c ^ 2 * (1 - v)) v := by
    have h : HasDerivAt (fun v : ℝ => c * (1 - v)) (-c) v := by
      simpa using HasDerivAt.const_mul c (HasDerivAt.const_sub 1 (hasDerivAt_id v))
    have h2 : HasDerivAt (fun v : ℝ => (c * (1 - v)) ^ 2) (2 * (c * (1 - v)) * (-c)) v := by
      simpa using HasDerivAt.fun_pow h 2
    exact (HasDerivAt.const_sub H h2).congr_deriv (by ring)
  have h := HasDerivAt.add (HasDerivAt.mul (HasDerivAt.const_sub 1 hs) h1) (HasDerivAt.mul hs h2)
  exact h.congr_deriv (by ring)

/-- Inside the unit interval the profile has positive derivative, when the two levels are at
least `c ^ 2` apart. -/
theorem deriv_rise_pos {c L H v : ℝ} (hc : 0 < c) (hLH : c ^ 2 ≤ H - L) (h0 : 0 < v)
    (h1 : v < 1) : 0 < deriv (rise c L H) v := by
  rw [(hasDerivAt_rise c L H v).deriv]
  have hc2 : 0 < c ^ 2 := by positivity
  have hA : 0 ≤ deriv step v * ((H - (c * (1 - v)) ^ 2) - (L + (c * v) ^ 2)) := by
    refine mul_nonneg (deriv_step_nonneg v) ?_
    have hv : (1 - v) ^ 2 + v ^ 2 ≤ 1 := by nlinarith
    have : (c * (1 - v)) ^ 2 + (c * v) ^ 2 ≤ c ^ 2 := by
      have := mul_le_mul_of_nonneg_left hv hc2.le
      nlinarith
    linarith
  have hB : 0 < (1 - step v) * v + step v * (1 - v) := by
    have hs0 := step_nonneg v
    have hs1 := step_le_one v
    rcases lt_or_ge (step v) (1 / 2) with h | h
    · have : 0 < (1 - step v) * v := mul_pos (by linarith) h0
      have : 0 ≤ step v * (1 - v) := mul_nonneg hs0 (by linarith)
      linarith
    · have : 0 ≤ (1 - step v) * v := mul_nonneg (by linarith) h0.le
      have : 0 < step v * (1 - v) := mul_pos (by linarith) (by linarith)
      linarith
  have : 0 < 2 * c ^ 2 * ((1 - step v) * v + step v * (1 - v)) := by positivity
  linarith

/-- The profile is differentiable in the parameter. -/
theorem differentiable_rise (c L H : ℝ) : Differentiable ℝ (rise c L H) := fun v =>
  (hasDerivAt_rise c L H v).differentiableAt

/-- The profile is continuous in the parameter. -/
theorem continuous_rise (c L H : ℝ) : Continuous (rise c L H) :=
  (differentiable_rise c L H).continuous

/-- The profile is strictly increasing on the unit interval. -/
theorem strictMonoOn_rise {c L H : ℝ} (hc : 0 < c) (hLH : c ^ 2 ≤ H - L) :
    StrictMonoOn (rise c L H) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuous_rise c L H).continuousOn ?_
  intro v hv
  rw [interior_Icc] at hv
  exact deriv_rise_pos hc hLH hv.1 hv.2

/-- Inside the unit interval the profile lies strictly between the two levels. -/
theorem rise_mem_Ioo {c L H v : ℝ} (hc : 0 < c) (hLH : c ^ 2 ≤ H - L) (h0 : 0 < v)
    (h1 : v < 1) : rise c L H v ∈ Ioo L H := by
  have hm := strictMonoOn_rise hc hLH
  constructor
  · have := hm (left_mem_Icc.2 zero_le_one) ⟨h0.le, h1.le⟩ h0
    simpa using this
  · have := hm ⟨h0.le, h1.le⟩ (right_mem_Icc.2 zero_le_one) h1
    simpa using this

/-- The profile takes a value at most once in the open unit interval. -/
theorem rise_injOn {c L H : ℝ} (hc : 0 < c) (hLH : c ^ 2 ≤ H - L) :
    InjOn (rise c L H) (Icc 0 1) :=
  (strictMonoOn_rise hc hLH).injOn

end Plat

end Kontsevich

end
