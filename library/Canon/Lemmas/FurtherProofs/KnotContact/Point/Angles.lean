/-
Changes of an angle with a given speed on an arc.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Changes of an angle with a given speed on an arc

On an arc of the circle that is shorter than the `n`-th part of it, a smooth change of the angle
may multiply the angle by `n`: integrate a positive periodic function that is `n` on the arc, small
on the rest of the circle and of the right mean.

## Main results

* `KnotContact.Thin.exists_angle`
-/

open Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace KnotContact.Thin

/-- A smooth periodic function with values in `[0, 1]` that is one on an arc and whose integral is
at most that of a given longer arc. -/
private theorem exists_bump {l l' : ℝ} (hl : 0 ≤ l) (h1 : l < l') (h2 : l' < Real.pi) (c : ℝ) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ Function.Periodic χ (2 * Real.pi) ∧ (∀ s, χ s ∈ Icc 0 1) ∧
      (∀ s, |s - c| ≤ l → χ s = 1) ∧
      ∫ s in (c - Real.pi)..(c - Real.pi + 2 * Real.pi), χ s ≤ 2 * l' := by
  have hcos : Real.cos l' < Real.cos l := Real.cos_lt_cos_of_nonneg_of_le_pi hl h2.le h1
  set χ : ℝ → ℝ := fun s =>
    Real.smoothTransition ((Real.cos (s - c) - Real.cos l') / (Real.cos l - Real.cos l')) with hχ
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (((Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const _)
  have hχ0 (s : ℝ) (hs : l' ≤ |s - c|) (hs' : |s - c| ≤ Real.pi) : χ s = 0 := by
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith))
    rw [← Real.cos_abs (s - c)]
    exact sub_nonpos.2 (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hs' hs)
  have hint (x y : ℝ) : IntervalIntegrable χ volume x y := hχs.continuous.intervalIntegrable x y
  refine ⟨χ, hχs, fun s => ?_, fun s => ⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩, fun s hs => ?_, ?_⟩
  · simp only [hχ, show s + 2 * Real.pi - c = s - c + 2 * Real.pi by ring, Real.cos_add_two_pi]
  · refine Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hcos)).2 ?_)
    rw [← Real.cos_abs (s - c)]
    exact sub_le_sub_right (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hs) _
  · have h4 : ∫ s in (c - Real.pi)..(c - l'), χ s = 0 := by
      refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le (by linarith)] at hs
      have h5 : |s - c| = c - s := by rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
      exact hχ0 s (by linarith [hs.2]) (by linarith [hs.1])
    have h5 : ∫ s in (c + l')..(c + Real.pi), χ s = 0 := by
      refine (intervalIntegral.integral_congr fun s hs => ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le (by linarith)] at hs
      have h5 : |s - c| = s - c := abs_of_nonneg (by linarith [hs.1])
      exact hχ0 s (by linarith [hs.1]) (by linarith [hs.2])
    have h6 : ∫ s in (c - l')..(c + l'), χ s ≤ 2 * l' := by
      refine (intervalIntegral.integral_mono_on (by linarith) (hint _ _) intervalIntegrable_const
        fun s _ => Real.smoothTransition.le_one _).trans ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      linarith
    rw [show c - Real.pi + 2 * Real.pi = c + Real.pi by ring,
      ← intervalIntegral.integral_add_adjacent_intervals (hint _ (c - l')) (hint _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (c - l') (c + l')) (hint _ _),
      h4, h5]
    linarith

/-- **An angle of given speed on an arc.**  On an arc that is shorter than the `n`-th part of the
circle a smooth change of the angle may multiply it by `n`. -/
theorem exists_angle {n : ℕ} (hn : 0 < n) {a b : ℝ} (h : n * (b - a) < 2 * Real.pi) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ s, 0 < deriv φ s) ∧
      (∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) ∧ ∀ s ∈ Icc a b, φ s = n * s := by
  rcases lt_or_ge b a with hab | hab
  · exact ⟨id, contDiff_id, by simp, by simp, fun s hs => absurd (hs.1.trans hs.2) hab.not_ge⟩
  have hπ := Real.pi_pos
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨l', h1, h2⟩ : ∃ l', (b - a) / 2 < l' ∧ l' < Real.pi / n := exists_between (by
    rw [lt_div_iff₀ hn0]
    linarith)
  have h3 : n * l' < Real.pi := by
    rw [lt_div_iff₀ hn0] at h2
    linarith
  set c := (a + b) / 2 with hc
  obtain ⟨χ, hχ, hχp, hχm, hχ1, hχi⟩ :=
    exists_bump (by linarith) h1 (h2.trans_le (div_le_self hπ.le hn')) c
  set A := ∫ s in (c - Real.pi)..(c - Real.pi + 2 * Real.pi), χ s with hA
  have hA1 : 0 < 2 * Real.pi - n * A := by linarith [mul_le_mul_of_nonneg_left hχi hn0.le]
  have hA2 : 0 < 2 * Real.pi - A := by
    linarith [mul_le_mul_of_nonneg_right hn' (by linarith : 0 ≤ l')]
  -- the speed: `n` on the arc, and of the right integral
  set k := (2 * Real.pi - n * A) / (2 * Real.pi - A) with hk
  have hk0 : 0 < k := div_pos hA1 hA2
  set w : ℝ → ℝ := fun s => k + (n - k) * χ s with hw
  have hws : ContDiff ℝ ∞ w := contDiff_const.add (contDiff_const.mul hχ)
  have hwp : Function.Periodic w (2 * Real.pi) := fun s => by simp only [hw, hχp s]
  have hw0 (s : ℝ) : 0 < w s := by
    obtain h6 | h6 := (hχm s).2.lt_or_eq
    · have h7 := add_pos_of_pos_of_nonneg (mul_pos hk0 (sub_pos.2 h6))
        (mul_nonneg hn0.le (hχm s).1)
      simp only [hw]
      linarith
    · simp only [hw, h6]
      linarith
  have hwi (x y : ℝ) : IntervalIntegrable w volume x y := hws.continuous.intervalIntegrable x y
  have hw2 : ∫ s in (c - Real.pi)..(c - Real.pi + 2 * Real.pi), w s = 2 * Real.pi := by
    have h4 : k * (2 * Real.pi - A) = 2 * Real.pi - n * A := div_mul_cancel₀ _ hA2.ne'
    rw [hw, intervalIntegral.integral_add intervalIntegrable_const
      ((hχ.continuous.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, ← hA, smul_eq_mul]
    linear_combination h4
  have hφ (s : ℝ) : HasDerivAt (fun s => n * a + ∫ t in a..s, w t) (w s) s :=
    (intervalIntegral.integral_hasStrictDerivAt_right (hwi _ _)
      hws.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
        hws.continuous.continuousAt).hasDerivAt.const_add _
  refine ⟨fun s => n * a + ∫ t in a..s, w t, contDiff_infty_iff_deriv.2
    ⟨fun s => (hφ s).differentiableAt, ?_⟩, fun s => (hφ s).deriv ▸ hw0 s, fun s => ?_,
    fun s hs => ?_⟩
  · rwa [show deriv (fun s => n * a + ∫ t in a..s, w t) = w from funext fun s => (hφ s).deriv]
  · change n * a + ∫ t in a..s + 2 * Real.pi, w t = n * a + (∫ t in a..s, w t) + 2 * Real.pi
    rw [← intervalIntegral.integral_add_adjacent_intervals (hwi a s) (hwi _ _),
      hwp.intervalIntegral_add_eq s (c - Real.pi), hw2, add_assoc]
  · have h4 : ∫ t in a..s, w t = ∫ _ in a..s, (n : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hs.1] at ht
      have h5 : χ t = 1 := hχ1 t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2, hs.2]⟩)
      simp only [hw, h5]
      ring
    change n * a + ∫ t in a..s, w t = n * s
    rw [h4, intervalIntegral.integral_const, smul_eq_mul]
    ring

end KnotContact.Thin
end
