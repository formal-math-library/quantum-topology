/-
Profiles of a jog.
-/
import Canon.Lemmas.Analysis.Staircase
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Profiles of a jog

`Knot.SpineModel.ramp l u` rises from `0` to `1` on `[l, u]`.  `Knot.SpineModel.pause t e` is a
monotone reparametrisation that is the identity at distance `e` from `t` and has the value `t` at
distance `e / 2`.  `Knot.SpineModel.dip t e` is a dip of depth at most `e` whose slope is negative
at `t - e / 2` and positive at `t + e / 2`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Knot.SpineModel

/-- The rise from `0` to `1` on `[l, u]`. -/
def ramp (l u φ : ℝ) : ℝ := Real.smoothTransition ((φ - l) / (u - l))

/-- The reparametrisation that stops at `t`. -/
def pause (t e φ : ℝ) : ℝ :=
  t + (φ - t) * Real.smoothTransition ((4 * ((φ - t) / e) ^ 2 - 1) / 3)

/-- The dip about `t`. -/
def dip (t e φ : ℝ) : ℝ := -e * Real.smoothTransition (1 - ((φ - t) / e) ^ 2)

variable {l u t e φ : ℝ}

theorem hasDerivAt_smoothTransition (x : ℝ) :
    HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt

theorem deriv_smoothTransition_nonneg (x : ℝ) : 0 ≤ deriv Real.smoothTransition x :=
  Real.smoothTransition.monotone.deriv_nonneg

theorem deriv_smoothTransition_eq_zero {x : ℝ} (h : x ≤ 0 ∨ 1 ≤ x) :
    deriv Real.smoothTransition x = 0 := by
  rcases h with h | h
  · exact IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => by
      rw [Real.smoothTransition.zero_of_nonpos h]; exact Real.smoothTransition.nonneg y)
  · exact IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun y => by
      rw [Real.smoothTransition.one_of_one_le h]; exact Real.smoothTransition.le_one y)

theorem exists_bound_deriv_smoothTransition :
    ∃ C, 0 < C ∧ ∀ x, |deriv Real.smoothTransition x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  refine ⟨max C 1, by positivity, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact ((Real.norm_eq_abs _).symm.le.trans (hC x hx)).trans (le_max_left _ _)
  · rw [deriv_smoothTransition_eq_zero, abs_zero]
    · positivity
    · rcases not_and_or.1 hx with h | h
      exacts [Or.inl (le_of_not_ge h), Or.inr (le_of_not_ge h)]

theorem contDiff_ramp (l u : ℝ) : ContDiff ℝ ∞ (ramp l u) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem ramp_mem (l u φ : ℝ) : ramp l u φ ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem ramp_of_le (hlu : l < u) (h : φ ≤ l) : ramp l u φ = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem ramp_of_ge (hlu : l < u) (h : u ≤ φ) : ramp l u φ = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hlu)).2 (by linarith))

theorem hasDerivAt_ramp (l u φ : ℝ) :
    HasDerivAt (ramp l u) (deriv Real.smoothTransition ((φ - l) / (u - l)) * (1 / (u - l))) φ := by
  exact (hasDerivAt_smoothTransition _).comp φ (((hasDerivAt_id φ).sub_const l).div_const _)

theorem deriv_ramp_eq_zero (hlu : l < u) (h : φ ∉ Ioo l u) : deriv (ramp l u) φ = 0 := by
  rw [(hasDerivAt_ramp l u φ).deriv, deriv_smoothTransition_eq_zero, zero_mul]
  rcases not_and_or.1 h with h | h
  · exact Or.inl (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h]) (by linarith))
  · exact Or.inr ((one_le_div (sub_pos.2 hlu)).2 (by linarith [not_lt.1 h]))

theorem deriv_ramp_pos (h : φ ∈ Ioo l u) : 0 < deriv (ramp l u) φ := by
  have hlu : 0 < u - l := by linarith [h.1, h.2]
  rw [(hasDerivAt_ramp l u φ).deriv]
  exact mul_pos (Real.deriv_smoothTransition_pos (div_pos (by linarith [h.1]) hlu)
    ((div_lt_one hlu).2 (by linarith [h.2]))) (by positivity)

theorem abs_deriv_ramp_le {C : ℝ} (hC : ∀ x, |deriv Real.smoothTransition x| ≤ C) (hlu : l < u)
    (φ : ℝ) : |deriv (ramp l u) φ| ≤ C / (u - l) := by
  have h : 0 < u - l := by linarith
  rw [(hasDerivAt_ramp l u φ).deriv, abs_mul, abs_of_pos (show 0 < 1 / (u - l) by positivity),
    mul_one_div]
  gcongr
  exact hC _

theorem contDiff_pause (t e : ℝ) : ContDiff ℝ ∞ (pause t e) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (((contDiff_id.sub contDiff_const).div_const e).pow 2)).sub
      contDiff_const).div_const 3)))

theorem sq_div_le_one (he : 0 < e) : ((φ - t) / e) ^ 2 ≤ 1 ↔ |φ - t| ≤ e := by
  rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos he, div_le_one he]

theorem four_mul_sq_div_le_one (he : 0 < e) :
    4 * ((φ - t) / e) ^ 2 ≤ 1 ↔ |φ - t| ≤ e / 2 := by
  rw [show 4 * ((φ - t) / e) ^ 2 = ((φ - t) / (e / 2)) ^ 2 by field_simp; ring,
    sq_div_le_one (by linarith)]

theorem pause_of_le (he : 0 < e) (h : |φ - t| ≤ e / 2) : pause t e φ = t := by
  rw [pause, Real.smoothTransition.zero_of_nonpos, mul_zero, add_zero]
  linarith [(four_mul_sq_div_le_one (t := t) he).2 h]

theorem pause_of_ge (he : 0 < e) (h : e ≤ |φ - t|) : pause t e φ = φ := by
  rw [pause, Real.smoothTransition.one_of_one_le, mul_one, add_sub_cancel]
  have h1 : 1 ≤ |(φ - t) / e| := by rwa [abs_div, abs_of_pos he, one_le_div he]
  nlinarith [sq_abs ((φ - t) / e), abs_nonneg ((φ - t) / e)]

theorem abs_pause_sub_le (t e φ : ℝ) : |pause t e φ - t| ≤ |φ - t| := by
  rw [pause, add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)

theorem hasDerivAt_pause (t e φ : ℝ) : HasDerivAt (pause t e)
    (Real.smoothTransition ((4 * ((φ - t) / e) ^ 2 - 1) / 3) +
      deriv Real.smoothTransition ((4 * ((φ - t) / e) ^ 2 - 1) / 3) *
        (8 * ((φ - t) / e) ^ 2 / 3)) φ := by
  have h1 : HasDerivAt (fun x => (x - t) / e) (1 / e) φ :=
    ((hasDerivAt_id φ).sub_const t).div_const e
  have h2 := (hasDerivAt_smoothTransition ((4 * ((φ - t) / e) ^ 2 - 1) / 3)).comp φ
    ((((h1.pow 2).const_mul (4 : ℝ)).sub_const 1).div_const 3)
  refine ((((hasDerivAt_id φ).sub_const t).mul h2).const_add t).congr_deriv ?_
  simp only [Function.comp_apply, Pi.pow_apply, id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, one_mul]
  rcases eq_or_ne e 0 with rfl | he
  · simp
  field_simp
  ring

theorem deriv_pause_nonneg (t e φ : ℝ) : 0 ≤ deriv (pause t e) φ := by
  rw [(hasDerivAt_pause t e φ).deriv]
  exact add_nonneg (Real.smoothTransition.nonneg _)
    (mul_nonneg (deriv_smoothTransition_nonneg _) (by positivity))

theorem deriv_pause_eq_zero (he : 0 < e) (h : |φ - t| ≤ e / 2) : deriv (pause t e) φ = 0 := by
  have h1 : (4 * ((φ - t) / e) ^ 2 - 1) / 3 ≤ 0 := by
    linarith [(four_mul_sq_div_le_one (t := t) he).2 h]
  rw [(hasDerivAt_pause t e φ).deriv, Real.smoothTransition.zero_of_nonpos h1,
    deriv_smoothTransition_eq_zero (Or.inl h1)]
  ring

theorem deriv_pause_pos (he : 0 < e) (h : e / 2 < |φ - t|) : 0 < deriv (pause t e) φ := by
  rw [(hasDerivAt_pause t e φ).deriv]
  refine add_pos_of_pos_of_nonneg (Real.smoothTransition.pos_of_pos ?_)
    (mul_nonneg (deriv_smoothTransition_nonneg _) (by positivity))
  have h1 : ¬4 * ((φ - t) / e) ^ 2 ≤ 1 := fun h' => by
    linarith [(four_mul_sq_div_le_one (t := t) he).1 h']
  linarith [not_le.1 h1]

theorem deriv_pause_eq_one (he : 0 < e) (h : e ≤ |φ - t|) : deriv (pause t e) φ = 1 := by
  have h1 : 1 ≤ (4 * ((φ - t) / e) ^ 2 - 1) / 3 := by
    have h1 : 1 ≤ |(φ - t) / e| := by rwa [abs_div, abs_of_pos he, one_le_div he]
    nlinarith [sq_abs ((φ - t) / e), abs_nonneg ((φ - t) / e)]
  rw [(hasDerivAt_pause t e φ).deriv, Real.smoothTransition.one_of_one_le h1,
    deriv_smoothTransition_eq_zero (Or.inr h1)]
  ring

theorem contDiff_dip (t e : ℝ) : ContDiff ℝ ∞ (dip t e) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (((contDiff_id.sub contDiff_const).div_const e).pow 2)))

theorem abs_dip_le (he : 0 ≤ e) (φ : ℝ) : |dip t e φ| ≤ e := by
  rw [dip, abs_mul, abs_neg, abs_of_nonneg he, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_right he (Real.smoothTransition.le_one _)

theorem dip_eq_zero (he : 0 < e) (h : e ≤ |φ - t|) : dip t e φ = 0 := by
  rw [dip, Real.smoothTransition.zero_of_nonpos, mul_zero]
  have h1 : 1 ≤ |(φ - t) / e| := by rwa [abs_div, abs_of_pos he, one_le_div he]
  nlinarith [sq_abs ((φ - t) / e), abs_nonneg ((φ - t) / e)]

theorem hasDerivAt_dip (he : e ≠ 0) (φ : ℝ) : HasDerivAt (dip t e)
    (deriv Real.smoothTransition (1 - ((φ - t) / e) ^ 2) * (2 * ((φ - t) / e))) φ := by
  have h2 := (hasDerivAt_smoothTransition (1 - ((φ - t) / e) ^ 2)).comp φ
    (((((hasDerivAt_id φ).sub_const t).div_const e).pow 2).const_sub 1)
  refine (h2.const_mul (-e)).congr_deriv ?_
  simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp

theorem deriv_dip_eq_zero (he : 0 < e) (h : e ≤ |φ - t|) : deriv (dip t e) φ = 0 := by
  rw [(hasDerivAt_dip he.ne' φ).deriv, deriv_smoothTransition_eq_zero, zero_mul]
  left
  have h1 : 1 ≤ |(φ - t) / e| := by rwa [abs_div, abs_of_pos he, one_le_div he]
  nlinarith [sq_abs ((φ - t) / e), abs_nonneg ((φ - t) / e)]

theorem deriv_dip_left (he : 0 < e) :
    deriv (dip t e) (t - e / 2) = -deriv Real.smoothTransition (3 / 4) := by
  rw [(hasDerivAt_dip he.ne' _).deriv, show (t - e / 2 - t) / e = -(1 / 2) by field_simp; ring]
  norm_num

theorem deriv_dip_right (he : 0 < e) :
    deriv (dip t e) (t + e / 2) = deriv Real.smoothTransition (3 / 4) := by
  rw [(hasDerivAt_dip he.ne' _).deriv, show (t + e / 2 - t) / e = 1 / 2 by field_simp; ring]
  norm_num

end Knot.SpineModel

end
