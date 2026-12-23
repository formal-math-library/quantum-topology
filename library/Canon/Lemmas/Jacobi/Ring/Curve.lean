/-
Curves that run several times along a closed curve at a small distance.
-/
import Canon.Lemmas.Jacobi.Convergence.Chord

/-!
# Thin rings

A thin ring runs `n` times along a closed curve `c` of period `2π`, displaced by `ε A`.  Two of its
parameters are over one point of `c` if they differ by a multiple of `2π / n`.  Near such a pair the
difference of the two points is, with `δ` the rest of the difference of the parameters, linear in
`(δ, ε)` with continuously differentiable coefficients.  If the displacements over each point are
apart modulo the tangent of `c`, the difference is comparable to the larger of `|δ|` and `ε`.

## Main definitions

* `Jacobi.ThinRing.RingData`: the data.
* `Jacobi.ThinRing.ringCurve`: the curve.
* `Jacobi.ThinRing.stepDifference`: the coefficient form of a difference.

## Main results

* `Jacobi.ThinRing.ringCurve_sub`, `Jacobi.ThinRing.stepDifference_sameLap`
* `Jacobi.ThinRing.exists_step_lowerBound`, `Jacobi.ThinRing.exists_step_bounds`: the comparison.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Jacobi.ThinRing

open Convergence

/-- The points of space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- A closed curve, a number of laps and a displacement that separates the laps sideways. -/
structure RingData where
  /-- The closed curve. -/
  base : ℝ → Space
  /-- The number of laps. -/
  laps : ℕ
  /-- The displacement. -/
  shift : ℝ → Space
  laps_pos : 0 < laps
  base_smooth : ContDiff ℝ ∞ base
  base_periodic : Function.Periodic base (2 * Real.pi)
  base_immersed : ∀ u, deriv base u ≠ 0
  base_injective : ∀ u v, base u = base v → ∃ k : ℤ, u - v = k * (2 * Real.pi)
  shift_smooth : ContDiff ℝ ∞ shift
  shift_periodic : Function.Periodic shift (2 * Real.pi)
  shift_apart : ∀ (θ : ℝ) (j : ℤ), ¬ (laps : ℤ) ∣ j → ∀ x : ℝ,
    shift (θ + j * (2 * Real.pi / laps)) - shift θ ≠ x • deriv base (laps * θ)

variable (R : RingData)

/-- The curve at distance `ε`. -/
def ringCurve (ε θ : ℝ) : Space :=
  R.base (R.laps * θ) + ε • R.shift θ

theorem contDiff_ringCurve (ε : ℝ) : ContDiff ℝ ∞ (ringCurve R ε) :=
  (R.base_smooth.comp (contDiff_const.mul contDiff_id)).add
    (R.shift_smooth.const_smul ε)

theorem periodic_ringCurve (ε : ℝ) : Function.Periodic (ringCurve R ε) (2 * Real.pi) := fun θ => by
  unfold ringCurve
  rw [R.shift_periodic θ, mul_add, (R.base_periodic.nat_mul R.laps) _]

/-- The difference of two points of the ring whose parameters differ by `j` laps of the base and
`δ`, as a linear function of `(p, q)` where `(δ, ε)` is a multiple of `(p, q)`. -/
def stepDifference (j : ℤ) (θ δ p q : ℝ) : Space :=
  (p * R.laps) • chord R.base (R.laps * θ, R.laps * δ) +
    q • (R.shift (θ + j * (2 * Real.pi / R.laps) + δ) - R.shift θ)

theorem ringCurve_sub (j : ℤ) (θ δ ε : ℝ) :
    ringCurve R ε (θ + j * (2 * Real.pi / R.laps) + δ) - ringCurve R ε θ =
      stepDifference R j θ δ δ ε := by
  have hn : (R.laps : ℝ) ≠ 0 := Nat.cast_ne_zero.2 R.laps_pos.ne'
  unfold ringCurve stepDifference
  rw [mul_comm δ (R.laps : ℝ), smul_chord R.base_smooth,
    show (R.laps : ℝ) * (θ + j * (2 * Real.pi / R.laps) + δ) =
      (R.laps : ℝ) * θ + R.laps * δ + j * (2 * Real.pi) by field_simp; ring,
    (R.base_periodic.int_mul j) _, smul_sub]
  abel

theorem stepDifference_smul (j : ℤ) (θ δ p q m : ℝ) :
    stepDifference R j θ δ (m * p) (m * q) = m • stepDifference R j θ δ p q := by
  simp only [stepDifference, smul_add, smul_smul, mul_assoc]

/-- On one lap the displacement enters through its chord. -/
theorem stepDifference_sameLap {j : ℤ} (hj : (R.laps : ℤ) ∣ j) (θ δ p ε : ℝ) :
    stepDifference R j θ δ (δ * p) ε = (δ * p * R.laps) • chord R.base (R.laps * θ, R.laps * δ) +
      (δ * ε) • chord R.shift (θ, δ) := by
  obtain ⟨k, rfl⟩ := hj
  have hn : (R.laps : ℝ) ≠ 0 := Nat.cast_ne_zero.2 R.laps_pos.ne'
  unfold stepDifference
  rw [show θ + ((R.laps : ℤ) * k : ℤ) * (2 * Real.pi / R.laps) + δ =
      θ + δ + k * (2 * Real.pi) by push_cast; field_simp; ring,
    (R.shift_periodic.int_mul k) _, ← smul_chord R.shift_smooth, smul_smul, mul_comm ε δ]

theorem contDiff_stepDifference (j : ℤ) :
    ContDiff ℝ 1 fun x : ℝ × ℝ × ℝ × ℝ => stepDifference R j x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold stepDifference
  refine ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).mul contDiff_const).smul
    ((contDiff_chord R.base_smooth).comp ((contDiff_const.mul contDiff_fst).prodMk
      (contDiff_const.mul (contDiff_fst.comp contDiff_snd)))) |>.add
    ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).smul ?_)
  exact ((R.shift_smooth.of_le (by simp)).comp
    ((contDiff_fst.add contDiff_const).add (contDiff_fst.comp contDiff_snd))).sub
      ((R.shift_smooth.of_le (by simp)).comp contDiff_fst)

theorem continuous_stepDifference (j : ℤ) :
    Continuous fun x : ℝ × ℝ × ℝ × ℝ => stepDifference R j x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  (contDiff_stepDifference R j).continuous

theorem stepDifference_add_period (j : ℤ) (θ δ p q : ℝ) :
    stepDifference R j (θ + 2 * Real.pi) δ p q = stepDifference R j θ δ p q := by
  unfold stepDifference
  congr 2
  · have h : Function.Periodic (fun u => chord R.base (u, R.laps * δ)) (2 * Real.pi) :=
      fun u => chord_add_period R.base_periodic u _
    rw [mul_add]
    exact h.nat_mul R.laps _
  · rw [R.shift_periodic θ, show θ + 2 * Real.pi + j * (2 * Real.pi / R.laps) + δ =
      θ + j * (2 * Real.pi / R.laps) + δ + 2 * Real.pi by ring, R.shift_periodic]

/-- Off the laps of one point and at a small scale a difference does not vanish. -/
theorem exists_otherLap_lowerBound (j : ℤ) (hj : ¬ (R.laps : ℤ) ∣ j) :
    ∃ a ε₀ : ℝ, 0 < a ∧ 0 < ε₀ ∧ ∀ θ δ p q, |δ| ≤ Real.pi / R.laps →
      max |p| q = 1 → 0 ≤ q → q * |δ| ≤ ε₀ → a ≤ ‖stepDifference R j θ δ p q‖ := by
  have hπ := Real.pi_pos
  have hn : (0 : ℝ) < R.laps := Nat.cast_pos.2 R.laps_pos
  set w := Real.pi / R.laps
  set f := fun x : ℝ × ℝ × ℝ × ℝ => stepDifference R j x.1 x.2.1 x.2.2.1 x.2.2.2
  set K : Set (ℝ × ℝ × ℝ × ℝ) := (Icc 0 (2 * Real.pi) ×ˢ Icc (-w) w ×ˢ
    Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {x | max |x.2.2.1| x.2.2.2 = 1} with hK
  have hKc : IsCompact K := (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc))).inter_right
      (isClosed_eq (by fun_prop) continuous_const)
  -- the zeros lie at a positive scale
  have hzero : ∀ x ∈ K, f x = 0 → 0 < x.2.2.2 * |x.2.1| := by
    rintro ⟨θ, δ, p, q⟩ ⟨⟨-, hδ, -, hq⟩, hmax⟩ h0
    simp only [mem_ofPred_eq] at hmax h0 ⊢
    rcases eq_or_lt_of_le hq.1 with rfl | hq0
    · have hp : p ≠ 0 := fun e => by simp [e] at hmax
      simp only [f, stepDifference, zero_smul, add_zero, smul_eq_zero, mul_eq_zero, hp, hn.ne',
        or_self, false_or] at h0
      obtain ⟨a, ha, hb⟩ := exists_chord_bounds R.base_smooth R.base_periodic R.base_immersed
        R.base_injective
      have := (hb (R.laps * θ) (R.laps * δ) (by
        rw [abs_mul, abs_of_pos hn, mul_comm]
        exact (le_div_iff₀ hn).1 (abs_le.2 hδ))).1
      rw [h0, norm_zero] at this
      linarith
    · rcases eq_or_ne δ 0 with rfl | hδ0
      · have hc : chord R.base (R.laps * θ, (R.laps : ℝ) * 0) = deriv R.base (R.laps * θ) := by
          simp [chord]
        simp only [f, stepDifference, hc, add_zero] at h0
        refine absurd ?_ (R.shift_apart θ j hj (-(p * R.laps / q)))
        rw [add_comm, add_eq_zero_iff_eq_neg] at h0
        have h := congrArg (q⁻¹ • ·) h0
        simp only [smul_neg, smul_smul, inv_mul_cancel₀ hq0.ne', one_smul] at h
        rw [h, ← neg_smul]
        congr 1
        ring
      · exact mul_pos hq0 (abs_pos.2 hδ0)
  obtain ⟨ε₀, hε₀, hK'⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ x ∈ K, x.2.2.2 * |x.2.1| ≤ ε₀ → f x ≠ 0 := by
    rcases (K ∩ {x | f x = 0}).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx _ h0 => (he ▸ ⟨hx, h0⟩ : x ∈ (∅ : Set (ℝ × ℝ × ℝ × ℝ)))⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := (hKc.inter_right (isClosed_eq (continuous_stepDifference R j)
        continuous_const)).exists_isMinOn hne (f := fun x => x.2.2.2 * |x.2.1|) (by fun_prop)
      have hpos := hzero x₀ hx₀.1 hx₀.2
      refine ⟨x₀.2.2.2 * |x₀.2.1| / 2, half_pos hpos, fun x hx hle h0 => ?_⟩
      have := hmin ⟨hx, h0⟩
      simp only [mem_ofPred_eq] at this
      linarith
  obtain ⟨a, ha, hlow⟩ := (hKc.inter_right (t := {x : ℝ × ℝ × ℝ × ℝ | x.2.2.2 * |x.2.1| ≤ ε₀})
      (isClosed_le (by fun_prop) continuous_const)).exists_forall_le' (f := fun x => ‖f x‖)
    (continuous_stepDifference R j).norm.continuousOn (a := 0)
    fun x hx => norm_pos_iff.2 (hK' x hx.1 hx.2)
  refine ⟨a, ε₀, ha, hε₀, fun θ δ p q hδ hmax hq hle => ?_⟩
  have hper : Function.Periodic (fun θ => stepDifference R j θ δ p q) (2 * Real.pi) :=
    fun θ => stepDifference_add_period R j θ δ p q
  obtain ⟨θ', hθ', he⟩ := hper.exists_mem_Ico₀ (by positivity) θ
  change stepDifference R j θ δ p q = stepDifference R j θ' δ p q at he
  rw [he]
  exact hlow (θ', δ, p, q) ⟨⟨⟨Ico_subset_Icc_self hθ', abs_le.1 hδ,
    abs_le.1 ((le_max_left _ _).trans hmax.le), hq, (le_max_right _ _).trans hmax.le⟩, hmax⟩, hle⟩

/-- On one lap a difference is comparable to the difference of the parameters. -/
theorem exists_sameLap_lowerBound : ∃ a ε₀ : ℝ, 0 < a ∧ 0 < ε₀ ∧ ∀ θ δ ε : ℝ,
    |δ| ≤ Real.pi / R.laps → 0 ≤ ε → ε ≤ ε₀ →
      a ≤ ‖(R.laps : ℝ) • chord R.base (R.laps * θ, R.laps * δ) + ε • chord R.shift (θ, δ)‖ := by
  have hπ := Real.pi_pos
  have hn : (0 : ℝ) < R.laps := Nat.cast_pos.2 R.laps_pos
  obtain ⟨b, hb, hbound⟩ := exists_chord_bounds R.base_smooth R.base_periodic R.base_immersed
    R.base_injective
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
    (isCompact_Icc (a := -Real.pi) (b := Real.pi)) |>.exists_bound_of_continuousOn
    (contDiff_chord R.shift_smooth).continuous.continuousOn
  refine ⟨R.laps * b / 2, R.laps * b / (2 * (|C| + 1)), by positivity, by positivity,
    fun θ δ ε hδ hε hle => ?_⟩
  have hδπ : |δ| ≤ Real.pi := hδ.trans (div_le_self hπ.le (Nat.one_le_cast.2 R.laps_pos))
  have hlap : |(R.laps : ℝ) * δ| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos hn, mul_comm]
    exact (le_div_iff₀ hn).1 hδ
  obtain ⟨θ', hθ', he⟩ := Function.Periodic.exists_mem_Ico₀
    (f := fun θ => chord R.shift (θ, δ)) (fun θ => chord_add_period R.shift_periodic θ δ)
    (by positivity) θ
  change chord R.shift (θ, δ) = chord R.shift (θ', δ) at he
  have h1 : ‖ε • chord R.shift (θ, δ)‖ ≤ R.laps * b / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hε, he]
    calc ε * ‖chord R.shift (θ', δ)‖ ≤ R.laps * b / (2 * (|C| + 1)) * (|C| + 1) :=
          mul_le_mul hle ((hC (θ', δ) ⟨Ico_subset_Icc_self hθ', abs_le.1 hδπ⟩).trans
            ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)))
            (norm_nonneg _) (by positivity)
      _ = R.laps * b / 2 := by field_simp
  have h2 : R.laps * b ≤ ‖(R.laps : ℝ) • chord R.base (R.laps * θ, R.laps * δ)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hn.le]
    exact mul_le_mul_of_nonneg_left (hbound _ _ hlap).1 hn.le
  have h3 := norm_sub_norm_le ((R.laps : ℝ) • chord R.base (R.laps * θ, R.laps * δ))
    (-(ε • chord R.shift (θ, δ)))
  rw [norm_neg, sub_neg_eq_add] at h3
  linarith

/-- **The comparison.**  For small `ε` the difference of two points at parameters that differ by
`j` laps of the base and `δ` is at least a multiple of `|δ|`, and of `ε` unless they are on one
lap. -/
theorem exists_step_lowerBound : ∃ a ε₀ : ℝ, 0 < a ∧ 0 < ε₀ ∧ ∀ (j : ℤ) (θ δ ε : ℝ),
    |j| ≤ R.laps → |δ| ≤ Real.pi / R.laps → 0 < ε → ε ≤ ε₀ →
      a * (if (R.laps : ℤ) ∣ j then |δ| else max |δ| ε) ≤ ‖stepDifference R j θ δ δ ε‖ := by
  classical
  obtain ⟨a₀, e₀, ha₀, he₀, h₀⟩ := exists_sameLap_lowerBound R
  have h : ∀ j : ℤ, ∃ a e : ℝ, 0 < a ∧ 0 < e ∧ (¬ (R.laps : ℤ) ∣ j → ∀ θ δ p q,
      |δ| ≤ Real.pi / R.laps → max |p| q = 1 → 0 ≤ q → q * |δ| ≤ e →
        a ≤ ‖stepDifference R j θ δ p q‖) := fun j => by
    by_cases hj : (R.laps : ℤ) ∣ j
    · exact ⟨1, 1, one_pos, one_pos, fun h => absurd hj h⟩
    · obtain ⟨a, e, ha, he, h⟩ := exists_otherLap_lowerBound R j hj
      exact ⟨a, e, ha, he, fun _ => h⟩
  choose a e ha he hb using h
  set J := Finset.Icc (-(R.laps : ℤ)) R.laps
  have hJ : J.Nonempty := ⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  refine ⟨min a₀ (J.inf' hJ a), min e₀ (J.inf' hJ e),
    lt_min ha₀ ((Finset.lt_inf'_iff hJ).2 fun j _ => ha j),
    lt_min he₀ ((Finset.lt_inf'_iff hJ).2 fun j _ => he j), fun j θ δ ε hj hδ hε hle => ?_⟩
  have hjJ : j ∈ J := Finset.mem_Icc.2 (abs_le.1 hj)
  split_ifs with hd
  · have h := stepDifference_sameLap R hd θ δ 1 ε
    rw [mul_one] at h
    rw [h, mul_smul δ, mul_smul δ, ← smul_add, norm_smul, Real.norm_eq_abs, mul_comm |δ|]
    exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans
      (h₀ θ δ ε hδ hε.le (hle.trans (min_le_left _ _)))) (abs_nonneg δ)
  · set m := max |δ| ε
    have hm : 0 < m := lt_max_of_lt_right hε
    rw [show stepDifference R j θ δ δ ε = stepDifference R j θ δ (m * (δ / m)) (m * (ε / m)) by
      rw [mul_div_cancel₀ _ hm.ne', mul_div_cancel₀ _ hm.ne'],
      stepDifference_smul, norm_smul, Real.norm_of_nonneg hm.le, mul_comm m]
    refine mul_le_mul_of_nonneg_right (((min_le_right _ _).trans (Finset.inf'_le a hjJ)).trans
      (hb j hd θ δ (δ / m) (ε / m) hδ ?_ (by positivity) ?_)) hm.le
    · rw [abs_div, abs_of_pos hm, max_div_div_right hm.le, div_self hm.ne']
    · refine le_trans ?_ ((hle.trans (min_le_right _ _)).trans (Finset.inf'_le e hjJ))
      rw [div_mul_eq_mul_div, div_le_iff₀ hm]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le

/-- The difference of two points of a thin ring is comparable to the scale of their parameters. -/
theorem exists_step_bounds : ∃ a ε₀ : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
    ∀ (j : ℤ) (θ δ ε : ℝ), |j| ≤ R.laps → |δ| ≤ Real.pi / R.laps → 0 < ε → ε ≤ ε₀ →
      a * (if (R.laps : ℤ) ∣ j then |δ| else max |δ| ε) ≤ ‖stepDifference R j θ δ δ ε‖ ∧
      a * ‖stepDifference R j θ δ δ ε‖ ≤ if (R.laps : ℤ) ∣ j then |δ| else max |δ| ε := by
  have hπ := Real.pi_pos
  have hn : (0 : ℝ) < R.laps := Nat.cast_pos.2 R.laps_pos
  obtain ⟨a, ε₀, ha, hε₀, hlow⟩ := exists_step_lowerBound R
  obtain ⟨b, hb, hbound⟩ := exists_chord_bounds R.base_smooth R.base_periodic R.base_immersed
    R.base_injective
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
    (isCompact_Icc (a := -Real.pi) (b := Real.pi)) |>.exists_bound_of_continuousOn
    (contDiff_chord R.shift_smooth).continuous.continuousOn
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    R.shift_smooth.continuous.continuousOn
  have hA' : ∀ θ, ‖R.shift θ‖ ≤ |A| := fun θ => by
    obtain ⟨θ', hθ', he⟩ := R.shift_periodic.exists_mem_Ico₀ (by positivity) θ
    rw [he]
    exact (hA θ' (Ico_subset_Icc_self hθ')).trans (le_abs_self A)
  set M := R.laps / b + |C| + 2 * |A| + 2 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨min a M⁻¹, min ε₀ 1, lt_min ha (inv_pos.2 hM0),
    (min_le_right _ _).trans (by
      rw [one_div]
      exact inv_anti₀ two_pos (by
        have : 0 ≤ R.laps / b + |C| + 2 * |A| := by positivity
        linarith)),
    lt_min hε₀ one_pos, min_le_right _ _, fun j θ δ ε hj hδ hε hle => ⟨?_, ?_⟩⟩
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) ?_).trans
      (hlow j θ δ ε hj hδ hε (hle.trans (min_le_left _ _)))
    split_ifs
    exacts [abs_nonneg δ, le_max_of_le_left (abs_nonneg δ)]
  suffices h : ‖stepDifference R j θ δ δ ε‖ ≤
      M * if (R.laps : ℤ) ∣ j then |δ| else max |δ| ε by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans ?_
    rw [inv_mul_le_iff₀ hM0]
    exact h
  have hδπ : |δ| ≤ Real.pi := hδ.trans (div_le_self hπ.le (Nat.one_le_cast.2 R.laps_pos))
  have hlap : |(R.laps : ℝ) * δ| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos hn, mul_comm]
    exact (le_div_iff₀ hn).1 hδ
  have h1 : ‖(δ * R.laps) • chord R.base (R.laps * θ, R.laps * δ)‖ ≤ |δ| * (R.laps / b) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hn, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg δ)
    rw [le_div_iff₀ hb, mul_assoc, mul_comm _ b]
    exact mul_le_of_le_one_right hn.le (hbound _ _ hlap).2
  split_ifs with hd
  · have h := stepDifference_sameLap R hd θ δ 1 ε
    rw [mul_one] at h
    rw [h]
    refine (norm_add_le _ _).trans ((add_le_add h1 (le_refl _)).trans ?_)
    obtain ⟨θ', hθ', he⟩ := Function.Periodic.exists_mem_Ico₀
      (f := fun θ => chord R.shift (θ, δ)) (fun θ => chord_add_period R.shift_periodic θ δ)
      (by positivity) θ
    change chord R.shift (θ, δ) = chord R.shift (θ', δ) at he
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε, he, mul_assoc, ← mul_add,
      mul_comm M]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg δ)
    have h2 := mul_le_mul (hle.trans (min_le_right _ _))
      ((hC (θ', δ) ⟨Ico_subset_Icc_self hθ', abs_le.1 hδπ⟩).trans (le_abs_self C))
      (norm_nonneg _) zero_le_one
    linarith [abs_nonneg A]
  · refine (norm_add_le _ _).trans ((add_le_add h1 (le_refl _)).trans ?_)
    rw [norm_smul, Real.norm_of_nonneg hε.le, hM, mul_comm _ (max |δ| ε)]
    have hsub := norm_sub_le (R.shift (θ + j * (2 * Real.pi / R.laps) + δ)) (R.shift θ)
    have := hA' (θ + j * (2 * Real.pi / R.laps) + δ)
    have := hA' θ
    have h3 : |δ| * (R.laps / b) ≤ max |δ| ε * (R.laps / b) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h4 := mul_le_mul (le_max_right |δ| ε) (show ‖R.shift (θ + j * (2 * Real.pi / R.laps) + δ)
      - R.shift θ‖ ≤ 2 * |A| + |C| + 2 by linarith [abs_nonneg C]) (norm_nonneg _)
      (le_max_of_le_left (abs_nonneg δ))
    linarith

end Jacobi.ThinRing

end
