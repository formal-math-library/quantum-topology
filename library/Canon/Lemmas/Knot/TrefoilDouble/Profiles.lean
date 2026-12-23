/-
The profiles with which the double of the trefoil is drawn.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Profiles for drawing a Whitehead double

To draw a Whitehead double over a diagram of its companion, the two strands are put at constant
levels over an arc that holds all crossings of the companion, the twist is done on two short arcs
outside it, and the clasp stays over a short arc opposite to it.

## Main definitions

* `Knot.TrefoilDouble.turning`: the angle of the twist, one left-handed turn in two halves, which
  is `0` over `[-π/2, π/2]` and `∓π` around `±π`.
* `Knot.TrefoilDouble.spreadLevel`: the level of a strand as a function of `cos s`: `3/4` from
  `1/2` on and `1/4` up to `-1/2`.
* `Knot.TrefoilDouble.claspHeight`: the height at the clasp, zero over the rest of the pattern.
* `Knot.TrefoilDouble.squeeze k`: an increasing change of the parameter of the circle.
-/

open scoped ContDiff Topology
open Real Filter Set

noncomputable section

namespace Knot.TrefoilDouble

/-! ### The smooth step -/

/-- The smooth step increases strictly on `[0, 1]`. -/
theorem strictMonoOn_smoothTransition : StrictMonoOn smoothTransition (Icc 0 1) := by
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with rfl | hx0
  · rw [smoothTransition.zero]
    exact smoothTransition.pos_of_pos hxy
  rcases hy.2.eq_or_lt with rfl | hy1
  · rw [smoothTransition.one]
    exact smoothTransition.lt_one_of_lt_one hxy
  have hlt : ∀ a b : ℝ, 0 < a → a < b → expNegInvGlue a < expNegInvGlue b := fun a b ha hab => by
    simp only [expNegInvGlue, if_neg (not_le.2 ha), if_neg (not_le.2 (ha.trans hab))]
    exact exp_lt_exp.2 (neg_lt_neg ((inv_lt_inv₀ (ha.trans hab) ha).2 hab))
  simp only [smoothTransition]
  rw [div_lt_div_iff₀ (smoothTransition.pos_denom x) (smoothTransition.pos_denom y)]
  have h1 := hlt x y hx0 hxy
  have h2 := hlt (1 - y) (1 - x) (by linarith) (by linarith)
  have h3 := expNegInvGlue.pos_of_pos hx0
  have h4 := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 - y by linarith)
  nlinarith

/-- The smooth step takes the value `1/2` only at `1/2`. -/
theorem smoothTransition_eq_half_iff {x : ℝ} : smoothTransition x = 1 / 2 ↔ x = 1 / 2 := by
  have h : smoothTransition (1 / 2) = 1 / 2 := by
    have := (expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)).ne'
    simp only [smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    field_simp
    ring
  refine ⟨fun he => ?_, fun he => he ▸ h⟩
  rcases le_or_gt x 0 with h0 | h0
  · rw [smoothTransition.zero_of_nonpos h0] at he
    norm_num at he
  rcases le_or_gt 1 x with h1 | h1
  · rw [smoothTransition.one_of_one_le h1] at he
    norm_num at he
  exact strictMonoOn_smoothTransition.injOn ⟨h0.le, h1.le⟩ ⟨by norm_num, by norm_num⟩
    (he.trans h.symm)

/-- The smooth step has slope `2` at `1/2`. -/
theorem hasDerivAt_smoothTransition_half : HasDerivAt smoothTransition 2 (1 / 2) := by
  have hE : ∀ x : ℝ, 0 < x → HasDerivAt expNegInvGlue (expNegInvGlue x / x ^ 2) x := fun x _ => by
    simpa [div_eq_mul_inv, mul_comm] using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  have h1 := hE (1 / 2) (by norm_num)
  have h2 : HasDerivAt (fun x : ℝ => expNegInvGlue (1 - x))
      (expNegInvGlue (1 / 2) / (1 / 2) ^ 2 * -1) (1 / 2) := by
    have h1' : HasDerivAt expNegInvGlue (expNegInvGlue (1 / 2) / (1 / 2) ^ 2)
        (1 - (1 / 2 : ℝ)) := by rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact h1'.comp (1 / 2 : ℝ) ((hasDerivAt_id _).const_sub 1)
  have hne := (expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)).ne'
  refine (h1.div (h1.add h2) (smoothTransition.pos_denom _).ne').congr_deriv ?_
  simp only [Pi.add_apply, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  field_simp
  ring

/-- The smooth step has a positive slope inside `(0, 1)`. -/
theorem deriv_smoothTransition_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    0 < deriv smoothTransition x := by
  have hE : ∀ y : ℝ, 0 < y → HasDerivAt expNegInvGlue (expNegInvGlue y / y ^ 2) y := fun y _ => by
    simpa [div_eq_mul_inv, mul_comm] using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y
  have e1 := hE x h0
  have e2 : HasDerivAt (fun y : ℝ => expNegInvGlue (1 - y))
      (expNegInvGlue (1 - x) / (1 - x) ^ 2 * -1) x :=
    HasDerivAt.comp x (h := fun y : ℝ => 1 - y) (hE (1 - x) (by linarith))
      ((hasDerivAt_id _).const_sub 1)
  have h := e1.div (e1.add e2) (smoothTransition.pos_denom x).ne'
  rw [show deriv smoothTransition x = _ from h.deriv]
  refine div_pos ?_ (pow_pos (smoothTransition.pos_denom x) 2)
  simp only [Pi.add_apply]
  have a := expNegInvGlue.pos_of_pos h0
  have b := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 - x by linarith)
  have a' : 0 < expNegInvGlue x / x ^ 2 := by positivity
  have b' : 0 < expNegInvGlue (1 - x) / (1 - x) ^ 2 := by
    have : (0 : ℝ) < 1 - x := by linarith
    positivity
  nlinarith [mul_pos a' b, mul_pos a b']

/-! ### The twist -/

/-- The twist on one period: from `π` through `0` down to `-π`. -/
def turnArc (r : ℝ) : ℝ :=
  -π * (smoothTransition ((r - π / 2) / (3 * π / 10)) -
    smoothTransition ((-r - π / 2) / (3 * π / 10)))

/-- The angle of the twist: it loses `2π` in each period. -/
def turning (θ : ℝ) : ℝ :=
  turnArc (θ - ⌊(θ + π) / (2 * π)⌋ * (2 * π)) - ⌊(θ + π) / (2 * π)⌋ * (2 * π)

/-- The twist is odd on the period. -/
theorem turnArc_neg (r : ℝ) : turnArc (-r) = -turnArc r := by
  simp only [turnArc, neg_neg]
  ring

/-- There is no twist over `[-π/2, π/2]`. -/
theorem turnArc_of_abs_le {r : ℝ} (h : |r| ≤ π / 2) : turnArc r = 0 := by
  have := abs_le.1 h
  rw [turnArc, smoothTransition.zero_of_nonpos, smoothTransition.zero_of_nonpos, sub_zero, mul_zero]
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- The twist from `4π/5` on. -/
theorem turnArc_of_le {r : ℝ} (h : 4 * π / 5 ≤ r) : turnArc r = -π := by
  rw [turnArc, smoothTransition.one_of_one_le, smoothTransition.zero_of_nonpos]
  · ring
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith [pi_pos]) (by positivity)
  · rw [le_div_iff₀ (by positivity)]
    linarith

/-- The twist up to `-4π/5`. -/
theorem turnArc_of_le_neg {r : ℝ} (h : r ≤ -(4 * π / 5)) : turnArc r = π := by
  rw [← neg_neg r, turnArc_neg, turnArc_of_le (by linarith), neg_neg]

/-- Around each period the twist is the twist of the period, moved. -/
theorem turning_eq {θ : ℝ} {n : ℤ} (h : |θ - n * (2 * π)| < 6 * π / 5) :
    turning θ = turnArc (θ - n * (2 * π)) - n * (2 * π) := by
  set m := ⌊(θ + π) / (2 * π)⌋
  have h1 := Int.floor_le ((θ + π) / (2 * π))
  have h2 := Int.lt_floor_add_one ((θ + π) / (2 * π))
  rw [le_div_iff₀ two_pi_pos] at h1
  rw [div_lt_iff₀ two_pi_pos] at h2
  rw [abs_lt] at h
  have hπ := pi_pos
  have hnm : n = m ∨ n = m + 1 ∨ n = m - 1 := by
    have a1 : (n : ℝ) - m < 2 := by nlinarith
    have a2 : -2 < (n : ℝ) - m := by nlinarith
    have b1 : n - m < 2 := by exact_mod_cast a1
    have b2 : -2 < n - m := by exact_mod_cast a2
    omega
  show turnArc (θ - m * (2 * π)) - m * (2 * π) = _
  rcases hnm with e | e | e <;> rw [e] <;> rw [e] at h <;> push_cast at h ⊢
  · rw [turnArc_of_le (by linarith), turnArc_of_le_neg (by linarith)]
    ring
  · rw [turnArc_of_le_neg (r := θ - m * (2 * π)) (by linarith), turnArc_of_le (by linarith)]
    ring

/-- Near the first period the twist is the twist of the period. -/
theorem turning_eq_turnArc {θ : ℝ} (h : |θ| < 6 * π / 5) : turning θ = turnArc θ := by
  simpa using turning_eq (n := 0) (by simpa using h)

/-- The twist loses `2π` in each period. -/
theorem turning_add_two_pi (θ : ℝ) : turning (θ + 2 * π) = turning θ - 2 * π := by
  have e : (θ + 2 * π + π) / (2 * π) = (θ + π) / (2 * π) + 1 := by field_simp; ring
  simp only [turning, e, Int.floor_add_one, Int.cast_add, Int.cast_one]
  ring_nf

/-- The twist is smooth. -/
theorem contDiff_turning : ContDiff ℝ ∞ turning := by
  have hF : ContDiff ℝ ∞ turnArc := contDiff_const.mul
    ((smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).sub
      (smoothTransition.contDiff.comp ((contDiff_id.neg.sub contDiff_const).div_const _)))
  refine contDiff_iff_contDiffAt.2 fun θ => ?_
  set n := ⌊(θ + π) / (2 * π)⌋
  have h1 := Int.floor_le ((θ + π) / (2 * π))
  have h2 := Int.lt_floor_add_one ((θ + π) / (2 * π))
  rw [le_div_iff₀ two_pi_pos] at h1
  rw [div_lt_iff₀ two_pi_pos] at h2
  have hG : ContDiff ℝ ∞ fun y : ℝ => turnArc (y - n * (2 * π)) - n * (2 * π) :=
    (hF.comp (contDiff_id.sub contDiff_const)).sub contDiff_const
  refine (hG.contDiffAt (x := θ)).congr_of_eventuallyEq (eventually_of_mem
      (Ioo_mem_nhds (a := (n : ℝ) * (2 * π) - 6 * π / 5) (b := (n : ℝ) * (2 * π) + 6 * π / 5)
        (by linarith [pi_pos]) (by linarith [pi_pos])) fun y hy => ?_)
  exact turning_eq (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)

/-- There is no twist over `[-π/2, π/2]`. -/
theorem turning_of_abs_le {θ : ℝ} (h : |θ| ≤ π / 2) : turning θ = 0 := by
  rw [turning_eq_turnArc (by linarith [pi_pos]), turnArc_of_abs_le h]

/-- Around `π` and `-π` the disc is turned by half a turn. -/
theorem turning_cos_sin {θ : ℝ} (h : 4 * π / 5 ≤ |θ|) (h' : |θ| < 6 * π / 5) :
    cos (turning θ) = -1 ∧ sin (turning θ) = 0 := by
  rw [turning_eq_turnArc h']
  rcases le_abs.1 h with h | h
  · rw [turnArc_of_le h]; simp
  · rw [turnArc_of_le_neg (by linarith)]; simp

/-- The twist at the middle of its two arcs. -/
theorem turning_twist :
    turning (13 * π / 20) = -(π / 2) ∧ turning (-(13 * π / 20)) = π / 2 := by
  have h : turnArc (13 * π / 20) = -(π / 2) := by
    rw [turnArc, show (13 * π / 20 - π / 2) / (3 * π / 10) = 1 / 2 by field_simp; ring,
      (smoothTransition_eq_half_iff).2 rfl, smoothTransition.zero_of_nonpos]
    · ring
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith [pi_pos]) (by positivity)
  have hlt : |13 * π / 20| < 6 * π / 5 := by rw [abs_lt]; constructor <;> linarith [pi_pos]
  refine ⟨by rw [turning_eq_turnArc hlt, h], ?_⟩
  rw [turning_eq_turnArc (by rwa [abs_neg]), turnArc_neg, h, neg_neg]

/-- The disc is turned by a quarter turn only at the middle of the two arcs of the twist. -/
theorem cos_turning_eq_zero {θ : ℝ} (h : |θ| < 6 * π / 5) (hc : cos (turning θ) = 0) :
    θ = 13 * π / 20 ∨ θ = -(13 * π / 20) := by
  have key : ∀ r : ℝ, 0 ≤ r → cos (turnArc r) = 0 → r = 13 * π / 20 := by
    intro r hr hc
    have h0 : smoothTransition ((-r - π / 2) / (3 * π / 10)) = 0 :=
      smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [pi_pos]) (by positivity))
    rw [turnArc, h0, sub_zero, neg_mul, cos_neg, ← cos_pi_div_two] at hc
    set v := smoothTransition ((r - π / 2) / (3 * π / 10))
    have hv0 := smoothTransition.nonneg ((r - π / 2) / (3 * π / 10))
    have hv1 := smoothTransition.le_one ((r - π / 2) / (3 * π / 10))
    have he : π * v = π / 2 := injOn_cos ⟨by positivity, mul_le_of_le_one_right pi_pos.le hv1⟩
      ⟨by positivity, by linarith [pi_pos]⟩ hc
    have hv : v = 1 / 2 := by
      refine mul_left_cancel₀ pi_pos.ne' ?_
      linarith
    have := smoothTransition_eq_half_iff.1 hv
    field_simp at this
    linarith
  rw [turning_eq_turnArc h] at hc
  rcases le_total 0 θ with h0 | h0
  · exact Or.inl (key θ h0 hc)
  · refine Or.inr ?_
    have := key (-θ) (by linarith) (by rwa [turnArc_neg, cos_neg])
    linarith

/-- The slope of the twist at the middle of its two arcs. -/
theorem hasDerivAt_turning_twist {θ : ℝ} (h : θ = 13 * π / 20 ∨ θ = -(13 * π / 20)) :
    HasDerivAt turning (-(20 / 3)) θ := by
  have hπ := pi_pos
  have hpos : HasDerivAt turnArc (-(20 / 3)) (13 * π / 20) := by
    have h1 : HasDerivAt (fun r : ℝ => smoothTransition ((r - π / 2) / (3 * π / 10)))
        (2 * (1 / (3 * π / 10))) (13 * π / 20) := by
      have hS : HasDerivAt smoothTransition 2 ((13 * π / 20 - π / 2) / (3 * π / 10)) := by
        rw [show (13 * π / 20 - π / 2) / (3 * π / 10) = 1 / 2 by field_simp; ring]
        exact hasDerivAt_smoothTransition_half
      have hi : HasDerivAt (fun r : ℝ => (r - π / 2) / (3 * π / 10)) (1 / (3 * π / 10))
          (13 * π / 20) := ((hasDerivAt_id _).sub_const _).div_const _
      exact hS.comp (13 * π / 20) hi
    refine ((h1.const_mul (-π)).congr_of_eventuallyEq ?_).congr_deriv (by field_simp; ring)
    refine eventually_of_mem (Ioi_mem_nhds (show 0 < 13 * π / 20 by positivity)) fun r hr => ?_
    have h0 : smoothTransition ((-r - π / 2) / (3 * π / 10)) = 0 :=
      smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [mem_Ioi.1 hr]) (by positivity))
    rw [turnArc, h0, sub_zero]
  have harc : HasDerivAt turnArc (-(20 / 3)) θ := by
    rcases h with rfl | rfl
    · exact hpos
    · have hp : HasDerivAt turnArc (-(20 / 3)) (- -(13 * π / 20)) := by rwa [neg_neg]
      refine ((hp.comp (-(13 * π / 20)) (hasDerivAt_neg _)).neg.congr_of_eventuallyEq
        ?_).congr_deriv
        (by ring)
      exact Eventually.of_forall fun r => by simp [turnArc_neg]
  refine harc.congr_of_eventuallyEq (eventually_of_mem
    (Ioo_mem_nhds (a := -(6 * π / 5)) (b := 6 * π / 5) ?_ ?_)
    fun y hy => turning_eq_turnArc (abs_lt.2 hy))
  · rcases h with rfl | rfl <;> linarith
  · rcases h with rfl | rfl <;> linarith

/-! ### The levels and the height -/

/-- The level of a strand, as a function of `cos s`. -/
def spreadLevel (x : ℝ) : ℝ := 1 / 4 + smoothTransition (x + 1 / 2) / 2

/-- The levels are smooth. -/
theorem contDiff_spreadLevel : ContDiff ℝ ∞ spreadLevel :=
  contDiff_const.add ((smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).div_const _)

/-- The level from `1/2` on. -/
theorem spreadLevel_of_le {x : ℝ} (h : 1 / 2 ≤ x) : spreadLevel x = 3 / 4 := by
  rw [spreadLevel, smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- The level up to `-1/2`. -/
theorem spreadLevel_of_le_neg {x : ℝ} (h : x ≤ -(1 / 2)) : spreadLevel x = 1 / 4 := by
  rw [spreadLevel, smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

/-- The levels increase. -/
theorem monotone_spreadLevel : Monotone spreadLevel := fun x y h => by
  simp only [spreadLevel]
  linarith [smoothTransition.monotone (show x + 1 / 2 ≤ y + 1 / 2 by linarith)]

/-- The levels lie between `1/4` and `3/4`. -/
theorem spreadLevel_mem (x : ℝ) : spreadLevel x ∈ Icc (1 / 4 : ℝ) (3 / 4) :=
  ⟨by simp only [spreadLevel]; linarith [smoothTransition.nonneg (x + 1 / 2)],
    by simp only [spreadLevel]; linarith [smoothTransition.le_one (x + 1 / 2)]⟩

/-- Where the two strands turn, the levels increase strictly. -/
theorem strictMonoOn_spreadLevel : StrictMonoOn spreadLevel (Icc (-(1 / 2)) (1 / 2)) :=
  fun x hx y hy hxy => by
    have := strictMonoOn_smoothTransition (a := x + 1 / 2) (b := y + 1 / 2)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (by linarith)
    simp only [spreadLevel]
    linarith

/-- Opposite cosines have different levels. -/
theorem spreadLevel_neg_lt {x : ℝ} (h : 0 < x) : spreadLevel (-x) < spreadLevel x := by
  rcases le_or_gt (1 / 2) x with hx | hx
  · rw [spreadLevel_of_le hx, spreadLevel_of_le_neg (by linarith)]
    norm_num
  · exact strictMonoOn_spreadLevel ⟨by linarith, by linarith⟩ ⟨by linarith, hx.le⟩ (by linarith)

/-- The slope of the levels at `0`. -/
theorem hasDerivAt_spreadLevel_zero : HasDerivAt spreadLevel 1 0 := by
  have hS : HasDerivAt smoothTransition 2 ((0 : ℝ) + 1 / 2) := by
    rw [zero_add]; exact hasDerivAt_smoothTransition_half
  have hi : HasDerivAt (fun x : ℝ => x + 1 / 2) 1 0 := (hasDerivAt_id _).add_const _
  have hc : HasDerivAt (fun x : ℝ => smoothTransition (x + 1 / 2)) (2 * 1) 0 :=
    HasDerivAt.comp (0 : ℝ) (h := fun x : ℝ => x + 1 / 2) hS hi
  exact ((hc.div_const 2).const_add _).congr_deriv (by norm_num)

/-- Where the strands turn, the levels have a positive slope. -/
theorem deriv_spreadLevel_pos {x : ℝ} (h : |x| < 1 / 2) : 0 < deriv spreadLevel x := by
  obtain ⟨h0, h1⟩ := abs_lt.1 h
  have hd : HasDerivAt spreadLevel (deriv smoothTransition (x + 1 / 2) * 1 / 2) x :=
    ((HasDerivAt.comp x (h := fun y : ℝ => y + 1 / 2)
      ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
      ((hasDerivAt_id _).add_const _)).div_const 2).const_add _
  rw [hd.deriv]
  linarith [deriv_smoothTransition_pos (x := x + 1 / 2) (by linarith) (by linarith)]

/-- The weight of the height. -/
def claspWeight (s : ℝ) : ℝ := smoothTransition (5 * (sin s ^ 2 - 2 / 3))

/-- The height of the pattern. -/
def claspHeight (s : ℝ) : ℝ := claspWeight s * (sin (2 * s) / 4)

/-- The weight of the height is smooth. -/
theorem contDiff_claspWeight : ContDiff ℝ ∞ claspWeight :=
  smoothTransition.contDiff.comp (contDiff_const.mul ((contDiff_sin.pow 2).sub contDiff_const))

/-- Away from the clasp the pattern is flat. -/
theorem claspWeight_eq_zero {s : ℝ} (h : sin s ^ 2 ≤ 2 / 3) : claspWeight s = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- Near the clasp the height has a positive weight. -/
theorem claspWeight_pos {s : ℝ} (h : 2 / 3 < sin s ^ 2) : 0 < claspWeight s :=
  smoothTransition.pos_of_pos (by linarith)

/-! ### The change of the parameter -/

/-- A change of the parameter of the circle, increasing for `|k| < 1`. -/
def squeeze (k θ : ℝ) : ℝ := θ + 2 * arctan (k * sin θ / (1 - k * cos θ))

/-- The denominator of `squeeze` is positive. -/
theorem squeeze_denom_pos {k : ℝ} (hk : |k| < 1) (θ : ℝ) : 0 < 1 - k * cos θ := by
  have : |k * cos θ| < 1 := by
    rw [abs_mul]
    calc |k| * |cos θ| ≤ |k| * 1 := mul_le_mul_of_nonneg_left (abs_cos_le_one θ) (abs_nonneg k)
      _ < 1 := by linarith
  linarith [le_abs_self (k * cos θ)]

/-- Without a parameter `squeeze` is the identity. -/
@[simp] theorem squeeze_zero (θ : ℝ) : squeeze 0 θ = θ := by simp [squeeze]

/-- `squeeze` commutes with the shift by a period. -/
theorem squeeze_add_int_mul (k θ : ℝ) (n : ℤ) :
    squeeze k (θ + n * (2 * π)) = squeeze k θ + n * (2 * π) := by
  simp only [squeeze, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]
  ring

/-- The derivative of `squeeze`. -/
theorem hasDerivAt_squeeze {k : ℝ} (hk : |k| < 1) (θ : ℝ) :
    HasDerivAt (squeeze k) ((1 - k ^ 2) / (1 - 2 * k * cos θ + k ^ 2)) θ := by
  have hd := squeeze_denom_pos hk θ
  have h1 : HasDerivAt (fun x : ℝ => k * sin x / (1 - k * cos x))
      ((k * cos θ * (1 - k * cos θ) - k * sin θ * (k * sin θ)) / (1 - k * cos θ) ^ 2) θ := by
    have hn : HasDerivAt (fun x : ℝ => k * sin x) (k * cos θ) θ := (hasDerivAt_sin θ).const_mul k
    have hd' : HasDerivAt (fun x : ℝ => 1 - k * cos x) (k * sin θ) θ :=
      (((hasDerivAt_cos θ).const_mul k).const_sub 1).congr_deriv (by ring)
    exact hn.div hd' hd.ne'
  refine ((hasDerivAt_id θ).add ((h1.arctan).const_mul 2)).congr_deriv ?_
  have hden : 0 < 1 - 2 * k * cos θ + k ^ 2 := by
    nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (k * sin θ), mul_pos hd hd]
  have e : 1 + (k * sin θ / (1 - k * cos θ)) ^ 2 =
      (1 - 2 * k * cos θ + k ^ 2) / (1 - k * cos θ) ^ 2 := by
    field_simp
    linear_combination k ^ 2 * sin_sq_add_cos_sq θ
  rw [e]
  field_simp
  linear_combination -(2 * k ^ 2) * sin_sq_add_cos_sq θ

/-- The slope of `squeeze` is positive. -/
theorem deriv_squeeze_pos {k : ℝ} (hk : |k| < 1) (θ : ℝ) : 0 < deriv (squeeze k) θ := by
  rw [(hasDerivAt_squeeze hk θ).deriv]
  have h := abs_lt.1 hk
  refine div_pos (by nlinarith) ?_
  nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (k * sin θ),
    mul_pos (squeeze_denom_pos hk θ) (squeeze_denom_pos hk θ)]

/-- `squeeze` increases strictly. -/
theorem strictMono_squeeze {k : ℝ} (hk : |k| < 1) : StrictMono (squeeze k) :=
  strictMono_of_deriv_pos (deriv_squeeze_pos hk)

/-- The values of `squeeze` at `±π/2` and `±π`. -/
theorem squeeze_values (k : ℝ) :
    squeeze k (π / 2) = π / 2 + 2 * arctan k ∧
      squeeze k (-(π / 2)) = -(π / 2) - 2 * arctan k ∧
      squeeze k π = π ∧ squeeze k (-π) = -π := by
  simp [squeeze, arctan_neg]
  ring

/-- An interval of any length less than the period is squeezed into half a period. -/
theorem exists_squeeze {H : ℝ} (h0 : 0 < H) (h1 : H < π) :
    ∃ k, |k| < 1 ∧ squeeze k (π / 2) = H ∧ squeeze k (-(π / 2)) = -H := by
  refine ⟨tan ((H - π / 2) / 2), ?_, ?_, ?_⟩
  · have hlt : |(H - π / 2) / 2| < π / 4 := by rw [abs_lt]; constructor <;> linarith
    rw [abs_lt] at hlt ⊢
    have hm := tan_lt_tan_of_lt_of_lt_pi_div_two (x := -(π / 4)) (y := (H - π / 2) / 2)
      (by linarith) (by linarith) hlt.1
    have hp := tan_lt_tan_of_lt_of_lt_pi_div_two (x := (H - π / 2) / 2) (y := π / 4)
      (by linarith) (by linarith) hlt.2
    rw [tan_neg, tan_pi_div_four] at hm
    rw [tan_pi_div_four] at hp
    exact ⟨hm, hp⟩
  · rw [(squeeze_values _).1, arctan_tan (by linarith) (by linarith)]
    ring
  · rw [(squeeze_values _).2.1, arctan_tan (by linarith) (by linarith)]
    ring

end Knot.TrefoilDouble
