/-
The turn of an exchange that carries one crossing round the component.
-/
import Canon.Lemmas.Analysis.SmoothWave
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.Ramp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The turn of a sweep

At a time `u` the turn is `-1` except about an arc, where it is `1`.  As `u` runs from `0` to `1`
the arc is born at a point, one of its ends stays near that point, the other runs once round the
circle, and the arc fills the circle.  The zeros of the turn are the points where
`cos (τ - middle u) = level u`.

## Main definitions

* `Lasagna.CableBraid.Profile`, with `level`, `middle`, `turn`, `fixedEnd`, `movingEnd`.

## Main results

* `Lasagna.CableBraid.Profile.turn_eq_zero_iff`, `deriv_turn_ne_zero`,
  `timeRate_turn_movingEnd_pos`, `contact_turn_ne_zero`: the zeros.
* `Lasagna.CableBraid.Profile.exists_profile`: profiles with a still fixed end.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Lasagna.CableBraid

/-- The parameters of a turn: the place of the fixed end, the lag and the width of a ramp. -/
structure Profile where
  /-- The place of the birth and of the fixed end. -/
  base : ℝ
  /-- The lag of the middle. -/
  lag : ℝ
  /-- The width of a ramp. -/
  ramp : ℝ
  /-- The lag is positive. -/
  lag_pos : 0 < lag
  /-- The width is positive. -/
  ramp_pos : 0 < ramp
  /-- The lag keeps the middle smooth. -/
  lag_mul_lt : lag * (1 + ramp) < 1

namespace Profile

variable (P : Profile)

/-- The cosine of half the arc. -/
def level (u : ℝ) : ℝ := (1 + P.ramp) * (1 - 2 * Real.smoothTransition u)

/-- The middle of the arc. -/
def middle (u : ℝ) : ℝ := P.base + Real.arccos (P.lag * P.level u)

/-- The turn. -/
def turn (u τ : ℝ) : ℝ :=
  2 * Real.smoothTransition ((Real.cos (τ - P.middle u) - P.level u) / P.ramp + 1 / 2) - 1

/-- The end of the arc that stays near the base. -/
def fixedEnd (u : ℝ) : ℝ := P.middle u - Real.arccos (P.level u)

/-- The end of the arc that runs round. -/
def movingEnd (u : ℝ) : ℝ := P.middle u + Real.arccos (P.level u)

theorem abs_level_le (u : ℝ) : |P.level u| ≤ 1 + P.ramp := by
  have := Real.smoothTransition.nonneg u
  have := Real.smoothTransition.le_one u
  rw [level, abs_mul, abs_of_pos (by linarith [P.ramp_pos] : (0 : ℝ) < 1 + P.ramp)]
  refine mul_le_of_le_one_right (by linarith [P.ramp_pos]) ?_
  rw [abs_le]
  constructor <;> linarith

theorem abs_lag_mul_level_lt (u : ℝ) : |P.lag * P.level u| < 1 := by
  rw [abs_mul, abs_of_pos P.lag_pos]
  exact (mul_le_mul_of_nonneg_left (P.abs_level_le u) P.lag_pos.le).trans_lt P.lag_mul_lt

theorem contDiff_level : ContDiff ℝ ∞ P.level :=
  contDiff_const.mul (contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff))

theorem contDiff_middle : ContDiff ℝ ∞ P.middle :=
  contDiff_const.add <| contDiff_iff_contDiffAt.2 fun u =>
    ContDiffAt.comp (g := Real.arccos) u
      (Real.contDiffAt_arccos (abs_lt.1 (P.abs_lag_mul_level_lt u)).1.ne'
        (abs_lt.1 (P.abs_lag_mul_level_lt u)).2.ne)
      (contDiff_const.mul P.contDiff_level).contDiffAt

theorem contDiff_turn : ContDiff ℝ ∞ fun p : ℝ × ℝ => P.turn p.1 p.2 :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((((Real.contDiff_cos.comp (contDiff_snd.sub (P.contDiff_middle.comp contDiff_fst))).sub
      (P.contDiff_level.comp contDiff_fst)).div_const P.ramp).add contDiff_const))).sub
    contDiff_const

theorem periodic_turn (u : ℝ) : Function.Periodic (P.turn u) (2 * Real.pi) := fun τ => by
  simp only [turn]
  rw [show τ + 2 * Real.pi - P.middle u = τ - P.middle u + 2 * Real.pi by ring, Real.cos_add_two_pi]

theorem abs_turn_le (u τ : ℝ) : |P.turn u τ| ≤ 1 := by
  have h1 := Real.smoothTransition.nonneg ((Real.cos (τ - P.middle u) - P.level u) / P.ramp + 1 / 2)
  have h2 := Real.smoothTransition.le_one ((Real.cos (τ - P.middle u) - P.level u) / P.ramp + 1 / 2)
  rw [turn, abs_le]
  constructor <;> linarith

/-- The turn is constant where the cosine is apart from the level. -/
theorem turn_eq_of_le (u τ : ℝ) :
    (Real.cos (τ - P.middle u) + P.ramp / 2 ≤ P.level u → P.turn u τ = -1) ∧
      (P.level u + P.ramp / 2 ≤ Real.cos (τ - P.middle u) → P.turn u τ = 1) := by
  have hw := P.ramp_pos
  constructor <;> intro h
  · rw [turn, Real.smoothTransition.zero_of_nonpos]
    · norm_num
    · have : (Real.cos (τ - P.middle u) - P.level u) / P.ramp ≤ -(1 / 2) := by
        rw [div_le_iff₀ hw]; linarith
      linarith
  · rw [turn, Real.smoothTransition.one_of_one_le]
    · norm_num
    · have : 1 / 2 ≤ (Real.cos (τ - P.middle u) - P.level u) / P.ramp := by
        rw [le_div_iff₀ hw]; linarith
      linarith

/-- Before the birth the turn is `-1`. -/
theorem turn_of_nonpos {u : ℝ} (hu : u ≤ 0) (τ : ℝ) : P.turn u τ = -1 := by
  refine (P.turn_eq_of_le u τ).1 ?_
  rw [level, Real.smoothTransition.zero_of_nonpos hu]
  linarith [Real.cos_le_one (τ - P.middle u), P.ramp_pos]

/-- After the death the turn is `1`. -/
theorem turn_of_one_le {u : ℝ} (hu : 1 ≤ u) (τ : ℝ) : P.turn u τ = 1 := by
  refine (P.turn_eq_of_le u τ).2 ?_
  rw [level, Real.smoothTransition.one_of_one_le hu]
  linarith [Real.neg_one_le_cos (τ - P.middle u), P.ramp_pos]

/-- **The zeros of the turn.** -/
theorem turn_eq_zero_iff {u τ : ℝ} :
    P.turn u τ = 0 ↔ Real.cos (τ - P.middle u) = P.level u := by
  set x := (Real.cos (τ - P.middle u) - P.level u) / P.ramp + 1 / 2 with hx
  have key : P.turn u τ = 0 ↔ x = 1 / 2 := by
    rw [turn, ← hx]
    constructor
    · intro h
      rcases lt_trichotomy x (1 / 2) with h' | h' | h'
      · linarith [Real.smoothTransition_lt_half h']
      · exact h'
      · linarith [Real.half_lt_smoothTransition h']
    · intro h
      rw [h, Real.smoothTransition_half]
      norm_num
  rw [key, hx, add_eq_right, div_eq_zero_iff, or_iff_left P.ramp_pos.ne', sub_eq_zero]

/-- The slope of the smooth step at the zeros. -/
def steepness : ℝ := 2 * deriv Real.smoothTransition (1 / 2) / P.ramp

theorem steepness_pos : 0 < P.steepness :=
  div_pos (mul_pos two_pos (DefectTQFT.FRS.smoothTransition_deriv_pos ⟨by norm_num, by norm_num⟩))
    P.ramp_pos

theorem hasDerivAt_turn (u τ : ℝ) :
    HasDerivAt (P.turn u)
      (2 * (deriv Real.smoothTransition
        ((Real.cos (τ - P.middle u) - P.level u) / P.ramp + 1 / 2) *
        (-Real.sin (τ - P.middle u) / P.ramp))) τ := by
  have h : HasDerivAt (fun τ => (Real.cos (τ - P.middle u) - P.level u) / P.ramp + 1 / 2)
      (-Real.sin (τ - P.middle u) / P.ramp) τ := by
    simpa using (((hasDerivAt_id τ).sub_const (P.middle u)).cos.sub_const
      (P.level u)).div_const P.ramp |>.add_const (1 / 2)
  exact ((HasDerivAt.comp (h₂ := Real.smoothTransition) τ
    (Real.hasDerivAt_smoothTransition _) h).const_mul 2).sub_const 1

theorem deriv_turn_zero {u τ : ℝ} (h : P.turn u τ = 0) :
    deriv (P.turn u) τ = -P.steepness * Real.sin (τ - P.middle u) := by
  rw [(P.hasDerivAt_turn u τ).deriv, P.turn_eq_zero_iff.1 h, sub_self, zero_div, zero_add,
    steepness]
  ring

/-- **Zeros are simple inside.** -/
theorem deriv_turn_ne_zero {u τ : ℝ} (hu : |P.level u| < 1) (h : P.turn u τ = 0) :
    deriv (P.turn u) τ ≠ 0 := by
  rw [P.deriv_turn_zero h, mul_ne_zero_iff]
  refine ⟨neg_ne_zero.2 P.steepness_pos.ne', fun hs => ?_⟩
  have := Real.sin_sq_add_cos_sq (τ - P.middle u)
  rw [hs, P.turn_eq_zero_iff.1 h] at this
  nlinarith [abs_lt.1 hu]

/-- **The zeros are the two ends.** -/
theorem exists_end_of_turn_eq_zero {u τ : ℝ} (h : P.turn u τ = 0) :
    |P.level u| ≤ 1 ∧ ∃ k : ℤ,
      τ = P.fixedEnd u + k * (2 * Real.pi) ∨ τ = P.movingEnd u + k * (2 * Real.pi) := by
  have hc := P.turn_eq_zero_iff.1 h
  have hl : |P.level u| ≤ 1 := hc ▸ Real.abs_cos_le_one _
  obtain ⟨h1, h2⟩ := abs_le.1 hl
  refine ⟨hl, ?_⟩
  rw [← Real.cos_arccos h1 h2, Real.cos_eq_cos_iff] at hc
  obtain ⟨k, hk | hk⟩ := hc
  · exact ⟨-k, Or.inr (by rw [movingEnd]; push_cast; linarith)⟩
  · exact ⟨k, Or.inl (by rw [fixedEnd]; linarith)⟩

theorem turn_ends_eq_zero {u : ℝ} (hu : |P.level u| ≤ 1) :
    P.turn u (P.fixedEnd u) = 0 ∧ P.turn u (P.movingEnd u) = 0 := by
  constructor <;> rw [P.turn_eq_zero_iff]
  · rw [fixedEnd, sub_sub_cancel_left, Real.cos_neg,
      Real.cos_arccos (abs_le.1 hu).1 (abs_le.1 hu).2]
  · rw [movingEnd, add_sub_cancel_left, Real.cos_arccos (abs_le.1 hu).1 (abs_le.1 hu).2]

theorem deriv_level {u : ℝ} :
    deriv P.level u = -(2 * (1 + P.ramp) * deriv Real.smoothTransition u) := by
  refine ((((Real.hasDerivAt_smoothTransition u).const_mul 2).const_sub 1).const_mul
    (1 + P.ramp)).deriv.trans ?_
  ring

/-- The level is inside `[-1, 1]` only at times between `0` and `1`. -/
theorem mem_Ioo_of_abs_level_le {u : ℝ} (hu : |P.level u| ≤ 1) : u ∈ Ioo (0 : ℝ) 1 := by
  have hw := P.ramp_pos
  refine ⟨lt_of_not_ge fun h => ?_, lt_of_not_ge fun h => ?_⟩ <;>
    [rw [level, Real.smoothTransition.zero_of_nonpos h] at hu;
      rw [level, Real.smoothTransition.one_of_one_le h] at hu] <;>
    rw [abs_le] at hu <;> linarith [hu.1, hu.2]

theorem deriv_level_neg {u : ℝ} (hu : |P.level u| ≤ 1) : deriv P.level u < 0 := by
  rw [P.deriv_level, neg_lt_zero]
  have := P.ramp_pos
  exact mul_pos (by linarith) (DefectTQFT.FRS.smoothTransition_deriv_pos
    (P.mem_Ioo_of_abs_level_le hu))

theorem deriv_middle_nonneg {u : ℝ} (hu : |P.level u| ≤ 1) : 0 ≤ deriv P.middle u := by
  have h := abs_lt.1 (P.abs_lag_mul_level_lt u)
  have hd : deriv P.middle u = -(1 / √(1 - (P.lag * P.level u) ^ 2)) *
      (P.lag * deriv P.level u) :=
    ((HasDerivAt.comp (h₂ := Real.arccos) u (Real.hasDerivAt_arccos h.1.ne' h.2.ne)
      ((P.contDiff_level.differentiable (by simp) u).hasDerivAt.const_mul P.lag)).const_add
        P.base).deriv
  rw [hd, neg_mul, neg_nonneg]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonneg_of_nonpos P.lag_pos.le (P.deriv_level_neg hu).le)

theorem deriv_turn_time {u τ : ℝ} (h : P.turn u τ = 0) :
    deriv (fun u => P.turn u τ) u =
      P.steepness * (Real.sin (τ - P.middle u) * deriv P.middle u - deriv P.level u) := by
  have hm := (P.contDiff_middle.differentiable (by simp) u).hasDerivAt
  have hl := (P.contDiff_level.differentiable (by simp) u).hasDerivAt
  have hg := ((((hm.const_sub τ).cos).fun_sub hl).div_const P.ramp).add_const (1 / 2 : ℝ)
  refine (((HasDerivAt.comp (h₂ := Real.smoothTransition) u (Real.hasDerivAt_smoothTransition _)
    hg).const_mul 2).sub_const 1).deriv.trans ?_
  rw [P.turn_eq_zero_iff.1 h, sub_self, zero_div, zero_add, steepness]
  ring

/-- **The moving end moves.** -/
theorem timeRate_turn_movingEnd_pos {u : ℝ} (hu : |P.level u| ≤ 1) {τ : ℝ} (k : ℤ)
    (hτ : τ = P.movingEnd u + k * (2 * Real.pi)) : 0 < deriv (fun u => P.turn u τ) u := by
  have h0 : P.turn u τ = 0 := by
    rw [hτ, (P.periodic_turn u).int_mul k, (P.turn_ends_eq_zero hu).2]
  rw [P.deriv_turn_time h0]
  refine mul_pos P.steepness_pos ?_
  have hs : 0 ≤ Real.sin (τ - P.middle u) := by
    rw [show τ - P.middle u = Real.arccos (P.level u) + k * (2 * Real.pi) by
      rw [hτ, movingEnd]; ring, Real.sin_add_int_mul_two_pi]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  linarith [mul_nonneg hs (P.deriv_middle_nonneg hu), P.deriv_level_neg hu]

/-- **The contact of a double zero is of first order.** -/
theorem contact_turn_ne_zero {u τ : ℝ} (hu : |P.level u| = 1) (h : P.turn u τ = 0) :
    deriv (deriv (P.turn u)) τ ≠ 0 := by
  have hc := P.turn_eq_zero_iff.1 h
  have hs : Real.sin (τ - P.middle u) = 0 := by
    have := Real.sin_sq_add_cos_sq (τ - P.middle u)
    rw [hc, ← sq_abs (P.level u), hu] at this
    nlinarith
  have hd : deriv (P.turn u) = fun τ => 2 * (deriv Real.smoothTransition
      ((Real.cos (τ - P.middle u) - P.level u) / P.ramp + 1 / 2) *
      (-Real.sin (τ - P.middle u) / P.ramp)) := funext fun τ => (P.hasDerivAt_turn u τ).deriv
  have hg : HasDerivAt (fun τ => (Real.cos (τ - P.middle u) - P.level u) / P.ramp + 1 / 2)
      (-Real.sin (τ - P.middle u) / P.ramp) τ := by
    simpa using (((hasDerivAt_id τ).sub_const (P.middle u)).cos.sub_const
      (P.level u)).div_const P.ramp |>.add_const (1 / 2)
  have h1 := HasDerivAt.comp (h₂ := deriv Real.smoothTransition) τ
    (((contDiff_infty_iff_deriv.1 Real.smoothTransition.contDiff).2.differentiable
      (by simp)) _).hasDerivAt hg
  have h2 := (((hasDerivAt_id τ).sub_const (P.middle u)).sin.neg).div_const P.ramp
  have h3 := ((h1.fun_mul h2).const_mul 2).deriv
  simp only [Function.comp_def, Pi.neg_apply, id_eq] at h3
  rw [hd, h3]
  simp only [hs, hc, neg_zero, zero_div, mul_zero, zero_add,
    sub_self, mul_one]
  refine mul_ne_zero two_ne_zero (mul_ne_zero
    (DefectTQFT.FRS.smoothTransition_deriv_pos ⟨by norm_num, by norm_num⟩).ne'
    (div_ne_zero (neg_ne_zero.2 fun h0 => ?_) P.ramp_pos.ne'))
  rw [h0, abs_zero] at hu
  exact zero_ne_one hu

/-- Away from both ends the cosine is apart from the level by more than half a ramp. -/
theorem ramp_half_lt_abs_cos_sub_level {u τ d : ℝ} (hd : P.ramp < 2 * (1 - Real.cos d))
    (h1 : Real.cos (τ - P.fixedEnd u) ≤ Real.cos d)
    (h2 : Real.cos (τ - P.movingEnd u) ≤ Real.cos d) (hu : |P.level u| ≤ 1) :
    P.ramp / 2 < |Real.cos (τ - P.middle u) - P.level u| := by
  set x := τ - P.middle u
  set a := Real.arccos (P.level u)
  have hca : Real.cos a = P.level u := Real.cos_arccos (abs_le.1 hu).1 (abs_le.1 hu).2
  rw [show τ - P.fixedEnd u = x + a by rw [fixedEnd]; ring] at h1
  rw [show τ - P.movingEnd u = x - a by rw [movingEnd]; ring] at h2
  have hsq : (1 - Real.cos d) ^ 2 ≤ (Real.cos x - Real.cos a) ^ 2 := by
    have e : ∀ y b : ℝ, (Real.cos y - Real.cos b) ^ 2 =
        (1 - Real.cos (y + b)) * (1 - Real.cos (y - b)) := fun y b => by
      rw [Real.cos_add, Real.cos_sub]
      linear_combination Real.sin b ^ 2 * Real.sin_sq_add_cos_sq y +
        (1 - Real.cos y ^ 2) * Real.sin_sq_add_cos_sq b
    rw [e, sq]
    exact mul_le_mul (by linarith) (by linarith) (by linarith [Real.cos_le_one d]) (by
      linarith [Real.cos_le_one (x + a)])
  rw [hca, sq_le_sq, abs_of_nonneg (by linarith [Real.cos_le_one d])] at hsq
  linarith

/-- Away from both ends the turn is `1` or `-1`. -/
theorem abs_turn_eq_one_of_cos_le {u τ d : ℝ} (hd : P.ramp < 2 * (1 - Real.cos d))
    (h1 : Real.cos (τ - P.fixedEnd u) ≤ Real.cos d)
    (h2 : Real.cos (τ - P.movingEnd u) ≤ Real.cos d) (hu : |P.level u| ≤ 1) :
    |P.turn u τ| = 1 := by
  rcases lt_abs.1 (P.ramp_half_lt_abs_cos_sub_level hd h1 h2 hu) with h | h
  · rw [(P.turn_eq_of_le u τ).2 (by linarith), abs_one]
  · rw [(P.turn_eq_of_le u τ).1 (by linarith), abs_neg, abs_one]

/-- Away from both ends the turn is still in time and constant along the circle to first order. -/
theorem deriv_turn_eq_zero_of_cos_le {u τ d : ℝ} (hd : P.ramp < 2 * (1 - Real.cos d))
    (h1 : Real.cos (τ - P.fixedEnd u) ≤ Real.cos d)
    (h2 : Real.cos (τ - P.movingEnd u) ≤ Real.cos d) (hu : |P.level u| ≤ 1) :
    deriv (fun u => P.turn u τ) u = 0 ∧ deriv (P.turn u) τ = 0 := by
  set x := τ - P.middle u
  have hgap : P.ramp / 2 < |Real.cos x - P.level u| :=
    P.ramp_half_lt_abs_cos_sub_level hd h1 h2 hu
  set g : ℝ × ℝ → ℝ := fun p =>
    (Real.cos (p.2 - P.middle p.1) - P.level p.1) / P.ramp + 1 / 2 with hg
  have hout : g (u, τ) < 0 ∨ 1 < g (u, τ) := by
    have hw := P.ramp_pos
    rcases lt_abs.1 hgap with h | h
    · right
      have : 1 / 2 < (Real.cos x - P.level u) / P.ramp := by rw [lt_div_iff₀ hw]; linarith
      simp only [hg]
      linarith
    · left
      have : (Real.cos x - P.level u) / P.ramp < -(1 / 2) := by rw [div_lt_iff₀ hw]; linarith
      simp only [hg]
      linarith
  have h0 : deriv Real.smoothTransition (g (u, τ)) = 0 := by
    rcases hout with h | h
    exacts [Real.deriv_smoothTransition_of_nonpos h.le, Real.deriv_smoothTransition_of_one_le h.le]
  constructor
  · have hm := (P.contDiff_middle.differentiable (by simp) u).hasDerivAt
    have hl := (P.contDiff_level.differentiable (by simp) u).hasDerivAt
    refine (((HasDerivAt.comp (h₂ := Real.smoothTransition) u (Real.hasDerivAt_smoothTransition _)
      (((((hm.const_sub τ).cos).fun_sub hl).div_const P.ramp).add_const (1 / 2 : ℝ))).const_mul
        2).sub_const 1).deriv.trans ?_
    rw [show deriv Real.smoothTransition _ = _ from h0, zero_mul, mul_zero]
  · rw [(P.hasDerivAt_turn u τ).deriv, show deriv Real.smoothTransition _ = _ from h0, zero_mul,
      mul_zero]

/-- The fixed end is close to the base for a lag close to `1`. -/
theorem exists_profile (base : ℝ) {ε W : ℝ} (hε : 0 < ε) (hW : 0 < W) :
    ∃ P : Profile, P.base = base ∧ P.ramp ≤ W ∧
      ∀ u, |P.level u| ≤ 1 → |P.fixedEnd u - base| < ε := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (-1 : ℝ) 1)
      Real.continuous_arccos.continuousOn) ε hε
  set lag := max (1 - δ / 2) (1 / 2)
  have h1 : lag < 1 := max_lt (by linarith) (by norm_num)
  have h2 : 1 / 2 ≤ lag := le_max_right _ _
  set w := min W ((1 - lag) / 2)
  have hw : 0 < w := lt_min hW (by linarith)
  have hw' : w ≤ (1 - lag) / 2 := min_le_right _ _
  refine ⟨⟨base, lag, w, by linarith, hw, by nlinarith⟩, rfl, min_le_left _ _, fun u hl => ?_⟩
  simp only [fixedEnd, middle]
  rw [add_sub_assoc, add_sub_cancel_left, ← Real.dist_eq]
  refine hu _ ?_ _ (abs_le.1 hl) ?_
  · refine abs_le.1 ?_
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < lag)]
    exact (mul_le_of_le_one_right (by linarith) hl).trans h1.le
  · rw [Real.dist_eq, ← sub_one_mul, abs_mul, abs_of_neg (by linarith : lag - 1 < 0)]
    refine (mul_le_of_le_one_right (by linarith) hl).trans_lt ?_
    linarith [le_max_left (1 - δ / 2) (1 / 2)]

end Profile

end Lasagna.CableBraid

end
