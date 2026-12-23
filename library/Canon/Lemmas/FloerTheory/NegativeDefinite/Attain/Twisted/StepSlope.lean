/-
The periodised step of a twist and the growth of its slope with the number of turns.
-/
import Canon.Lemmas.Analysis.SmoothReparametrisation
import Mathlib.Algebra.Order.Round

/-!
# The step of a twist

The periodised step `Real.periodicStep 0 (2 W) id` climbs by one within `W` of every integer.
The slope of the smooth transition `T` at `s` is `T (1 - T) (1 / s ^ 2 + 1 / (1 - s) ^ 2)`, so
`N` times the step is as steep as one likes, for large `|N|`, wherever its value stays at a given
distance from the integers.

## Main results

* `FloerTheory.NegativeDefinite.periodicStep_id_eq`: the step near an integer.
* `FloerTheory.NegativeDefinite.exists_step_slope`: many turns are steep away from whole values.
-/

open scoped ContDiff Topology
open Set Filter Real

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- The slope of the smooth transition. -/
theorem hasDerivAt_smoothTransition {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    HasDerivAt smoothTransition
      (smoothTransition s * (1 - smoothTransition s) * ((s ^ 2)⁻¹ + ((1 - s) ^ 2)⁻¹)) s := by
  have h1' : 0 < 1 - s := sub_pos.2 h1
  have hA := expNegInvGlue.pos_of_pos h0
  have hB := expNegInvGlue.pos_of_pos h1'
  have hne : expNegInvGlue s + expNegInvGlue (1 - s) ≠ 0 := (add_pos hA hB).ne'
  have hf := expNegInvGlue_hasDerivAt_of_pos h0
  have hg := (expNegInvGlue_hasDerivAt_of_pos h1').comp s ((hasDerivAt_id' s).const_sub 1)
  refine (hf.fun_div (hf.add hg) hne).congr_deriv ?_
  simp only [smoothTransition, Function.comp_apply, Pi.add_apply]
  field_simp
  ring

variable {W : ℝ}

/-- Within one period less the width of an integer the step is one formula. -/
theorem periodicStep_id_eq (hW : 0 < W) (hW2 : W < 1 / 2) (m : ℤ) {u : ℝ}
    (hu : |u - m| ≤ 1 - W) :
    periodicStep 0 (2 * W) id u = m + smoothStep (-W) W (u - m) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  rw [periodicStep_eq (by linarith) (by linarith) strictMonoOn_id (k := m)
    ⟨by linarith, by linarith⟩]
  simp only [id, zero_sub, zero_add, mul_div_cancel_left₀ W (two_ne_zero (α := ℝ))]
  congr 1
  rcases le_or_gt (u - m) (-(2 * W)) with h | h
  · rw [min_eq_right (by linarith), max_eq_left h, smoothStep_of_le (by linarith) (by linarith),
      smoothStep_of_le (by linarith) (by linarith)]
  rcases le_or_gt (u - m) (2 * W) with h' | h'
  · rw [min_eq_right h', max_eq_right h.le]
  · rw [min_eq_left h'.le, max_eq_right (by linarith), smoothStep_of_ge (by linarith) (by linarith),
      smoothStep_of_ge (by linarith) (by linarith)]

/-- Near every point one formula serves. -/
theorem periodicStep_id_eventuallyEq (hW : 0 < W) (hW2 : W < 1 / 2) (u : ℝ) :
    periodicStep 0 (2 * W) id =ᶠ[𝓝 u] fun z => round u + smoothStep (-W) W (z - round u) := by
  filter_upwards [Metric.ball_mem_nhds u (show (0 : ℝ) < 1 / 2 - W by linarith)] with z hz
  refine periodicStep_id_eq hW hW2 _ ?_
  rw [Metric.mem_ball, Real.dist_eq] at hz
  calc |z - round u| ≤ |z - u| + |u - round u| := abs_sub_le _ _ _
    _ ≤ 1 - W := by linarith [abs_sub_round u]

/-- The step is smooth. -/
theorem contDiff_periodicStep_id (hW : 0 < W) (hW2 : W < 1 / 2) :
    ContDiff ℝ ∞ (periodicStep 0 (2 * W) id) :=
  contDiff_iff_contDiffAt.2 fun u => ((contDiff_const.add ((contDiff_smoothStep _ _).comp
    (contDiff_id.sub contDiff_const))).contDiffAt).congr_of_eventuallyEq
      (periodicStep_id_eventuallyEq hW hW2 u)

/-- At distance `W` or more from the integers the step has whole values. -/
theorem exists_periodicStep_id_eventuallyEq_int (hW : 0 < W) (hW2 : W < 1 / 2) {u : ℝ}
    (hu : ∀ m : ℤ, W ≤ |u - m|) :
    ∃ n : ℤ, periodicStep 0 (2 * W) id u = n ∧
      HasDerivAt (periodicStep 0 (2 * W) id) 0 u := by
  have hev := periodicStep_id_eventuallyEq hW hW2 u
  have hd : DifferentiableAt ℝ (smoothStep (-W) W) (u - round u) :=
    (contDiff_smoothStep _ _).differentiable (by simp) _
  have hder : deriv (smoothStep (-W) W) (u - round u) = 0 := by
    rcases le_total (u - round u) 0 with h | h
    · have h' : u - round u ≤ -W := by linarith [abs_of_nonpos h ▸ hu (round u)]
      refine (IsLocalMin.deriv_eq_zero ?_)
      filter_upwards with z
      rw [smoothStep_of_le (by linarith) h']
      exact smoothTransition.nonneg _
    · have h' : W ≤ u - round u := abs_of_nonneg h ▸ hu (round u)
      refine (IsLocalMax.deriv_eq_zero ?_)
      filter_upwards with z
      rw [smoothStep_of_ge (by linarith) h']
      exact smoothTransition.le_one _
  have hs : HasDerivAt (periodicStep 0 (2 * W) id) 0 u := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have := (hd.hasDerivAt.comp u ((hasDerivAt_id' u).sub_const (round u : ℝ))).const_add
      (round u : ℝ)
    simpa [hder] using this
  have hval : periodicStep 0 (2 * W) id u = round u + smoothStep (-W) W (u - round u) :=
    hev.self_of_nhds
  rcases le_total (u - round u) 0 with h | h
  · refine ⟨round u, hval.trans ?_, hs⟩
    rw [smoothStep_of_le (by linarith) (by linarith [abs_of_nonpos h ▸ hu (round u)]), add_zero]
  · refine ⟨round u + 1, hval.trans ?_, hs⟩
    rw [smoothStep_of_ge (by linarith) (abs_of_nonneg h ▸ hu (round u))]
    push_cast
    ring

/-- **Many turns are steep.**  For large `|N|` the derivative of `N` times the step exceeds `L`
wherever the value keeps the distance `r` from the integers. -/
theorem exists_step_slope (hW : 0 < W) (hW2 : W < 1 / 2) {r : ℝ} (hr : 0 < r) (L : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℤ, (N₀ : ℤ) ≤ |N| → ∀ u,
      (∀ n : ℤ, r ≤ |N * periodicStep 0 (2 * W) id u - n|) →
        L < |(N : ℝ) * deriv (periodicStep 0 (2 * W) id) u| := by
  set Λ := 4 * W * (|L| + 1) / r with hΛdef
  have hΛ : 0 < Λ := by positivity
  set η := min (1 / 2) (1 / (Λ + 1)) with hηdef
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  set μ := smoothTransition η * (1 - smoothTransition (1 - η)) with hμdef
  have hμ : 0 < μ := mul_pos (smoothTransition.pos_of_pos hη)
    (sub_pos.2 (smoothTransition.lt_one_of_lt_one (by linarith)))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * W * (|L| + 1) / μ)
  refine ⟨N₀, fun N hN u hu => ?_⟩
  have hNR : (N₀ : ℝ) ≤ |(N : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast hN
  set m := round u
  have hev := periodicStep_id_eventuallyEq hW hW2 u
  have hin : ∀ m' : ℤ, periodicStep 0 (2 * W) id u ≠ m' := fun m' e => by
    have := hu (N * m')
    rw [e, Int.cast_mul, sub_self, abs_zero] at this
    linarith
  have hval0 : periodicStep 0 (2 * W) id u = m + smoothStep (-W) W (u - m) := hev.self_of_nhds
  have hv : -W < u - m ∧ u - m < W := by
    constructor <;> by_contra h <;> rw [not_lt] at h
    · exact hin m (hval0.trans (by rw [smoothStep_of_le (by linarith) h, add_zero]))
    · exact hin (m + 1) (hval0.trans (by
        rw [smoothStep_of_ge (by linarith) h]; push_cast; ring))
  set s := (u - m - -W) / (W - -W) with hsdef
  have hW' : 0 < W - -W := by linarith
  have hs0 : 0 < s := div_pos (by linarith) hW'
  have hs1 : s < 1 := (div_lt_one hW').2 (by linarith)
  set T := smoothTransition s with hT
  have hT0 : 0 ≤ T := smoothTransition.nonneg _
  have hT1 : T ≤ 1 := smoothTransition.le_one _
  have hval : periodicStep 0 (2 * W) id u = m + T := hev.self_of_nhds
  have hd : HasDerivAt (periodicStep 0 (2 * W) id)
      (T * (1 - T) * ((s ^ 2)⁻¹ + ((1 - s) ^ 2)⁻¹) * (1 / (W - -W))) u :=
    (((hasDerivAt_smoothTransition hs0 hs1).comp_of_eq u
      ((((hasDerivAt_id' u).sub_const (m : ℝ)).sub_const (-W)).div_const (W - -W)) rfl).const_add
        (m : ℝ)).congr_of_eventuallyEq hev
  have hn0 : 0 ≤ |(N : ℝ)| := abs_nonneg _
  have ha : r ≤ |(N : ℝ)| * T := by
    have h := hu (N * m)
    rw [hval, Int.cast_mul, show (N : ℝ) * (m + T) - N * m = N * T by ring, abs_mul,
      abs_of_nonneg hT0] at h
    exact h
  have hb : r ≤ |(N : ℝ)| * (1 - T) := by
    have h := hu (N * (m + 1))
    rw [hval, Int.cast_mul, Int.cast_add, Int.cast_one,
      show (N : ℝ) * (m + T) - N * (m + 1) = -(N * (1 - T)) by ring, abs_neg, abs_mul,
      abs_of_nonneg (sub_nonneg.2 hT1)] at h
    exact h
  have hprod : r / 2 ≤ |(N : ℝ)| * (T * (1 - T)) := by
    rcases le_total T (1 / 2) with h | h
    · calc r / 2 ≤ |(N : ℝ)| * T * (1 / 2) := by linarith
        _ ≤ |(N : ℝ)| * T * (1 - T) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hn0 hT0)
        _ = _ := by ring
    · calc r / 2 ≤ |(N : ℝ)| * (1 - T) * (1 / 2) := by linarith
        _ ≤ |(N : ℝ)| * (1 - T) * T :=
          mul_le_mul_of_nonneg_left h (mul_nonneg hn0 (sub_nonneg.2 hT1))
        _ = _ := by ring
  set P := (s ^ 2)⁻¹ + ((1 - s) ^ 2)⁻¹ with hP
  have hP0 : 0 ≤ P := by positivity
  suffices hkey : 2 * W * (|L| + 1) ≤ |(N : ℝ)| * (T * (1 - T)) * P by
    rw [hd.deriv, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hT0
      (sub_nonneg.2 hT1)) hP0) (by positivity))]
    have hc : |(N : ℝ)| * (T * (1 - T) * P * (1 / (W - -W))) =
        |(N : ℝ)| * (T * (1 - T)) * P / (2 * W) := by
      field_simp
      ring
    rw [hc, lt_div_iff₀ (by linarith)]
    nlinarith [le_abs_self L]
  have hinv : ∀ z, 0 < z → z < η → Λ ≤ (z ^ 2)⁻¹ := fun z hz hzη => by
    have h1 : z ^ 2 ≤ 1 / (Λ + 1) := by
      nlinarith [min_le_right (1 / 2 : ℝ) (1 / (Λ + 1))]
    rw [one_div] at h1
    calc Λ ≤ Λ + 1 := by linarith
      _ ≤ _ := (le_inv_comm₀ (by positivity) (by positivity)).1 h1
  have hbig : Λ ≤ P → 2 * W * (|L| + 1) ≤ |(N : ℝ)| * (T * (1 - T)) * P := fun h =>
    calc 2 * W * (|L| + 1) = r / 2 * Λ := by rw [hΛdef]; field_simp; ring
      _ ≤ _ := mul_le_mul hprod h hΛ.le (le_trans (by linarith) hprod)
  have hs2 : 0 ≤ (s ^ 2)⁻¹ := by positivity
  have hs3 : 0 ≤ ((1 - s) ^ 2)⁻¹ := by positivity
  rcases lt_or_ge s η with hsη | hsη
  · exact hbig (by linarith [hinv s hs0 hsη])
  rcases lt_or_ge (1 - s) η with hsη' | hsη'
  · exact hbig (by linarith [hinv (1 - s) (by linarith) hsη'])
  have hμT : μ ≤ T * (1 - T) := mul_le_mul (smoothTransition.monotone hsη)
    (sub_le_sub_left (smoothTransition.monotone (by linarith)) 1)
    (sub_nonneg.2 (smoothTransition.le_one _)) hT0
  have hP1 : 1 ≤ P := by
    have : 1 ≤ (s ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 (by nlinarith)
    linarith
  calc 2 * W * (|L| + 1) ≤ (N₀ : ℝ) * μ := ((div_lt_iff₀ hμ).1 hN₀).le
    _ ≤ |(N : ℝ)| * (T * (1 - T)) := mul_le_mul hNR hμT hμ.le hn0
    _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hn0 (mul_nonneg hT0 (sub_nonneg.2 hT1))) hP1

end FloerTheory.NegativeDefinite

end
