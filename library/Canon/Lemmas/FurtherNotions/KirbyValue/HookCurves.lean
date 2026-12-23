/-
The drawing of a coupon with a leg that is turned round it.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.FootBox
import Canon.Lemmas.FurtherNotions.KirbyValue.TurnedHeight
import Canon.Lemmas.RibbonGraph.EvalLaws.StandardCoupon
import Canon.Lemmas.RibbonGraph.PlanarDrawing

/-!
# A coupon with a turned leg

In the coordinates of a box round a foot of a 1-handle the coupon with one vertical leg and one leg
that is turned round it is a ribbon graph in the plane of the centres.

## Main definitions

* `FurtherNotions.RelativeHandlebody.footLeg`: the two legs in space.
* `FurtherNotions.RelativeHandlebody.hookCurves`: the drawing.

## Main results

* `FurtherNotions.RelativeHandlebody.IsHookAngle.deriv_hook_pos`: the turned leg has one highest point.
* `FurtherNotions.RelativeHandlebody.IsHookAngle.isGood_hookCurves`: the drawing is a ribbon graph.
-/

open Set Function Filter Topology RibbonGraphB CategoryTheory
open Real (sin cos)
open scoped ContDiff Real

universe v u

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The number of the turned leg among the legs from left to right. -/
def turnedRibbon (e : Bool) : Fin 2 :=
  if e then 1 else 0

/-- The legs at the distance `x` from the centre of the foot `e`: one of them is turned, the other
one is vertical. -/
def footLeg (β : ℝ → ℝ) (e : Bool) (i : Fin 2) (x : ℝ) : Space :=
  mirror e (if i = turnedRibbon e then turnedLeg β x else EuclideanSpace.single 2 x)

variable {β : ℝ → ℝ} {μ x : ℝ} {e : Bool} {i : Fin 2}

/-- The point of a leg at the parameter `x` has the distance `x` from the centre of the foot. -/
theorem norm_footLeg (β : ℝ → ℝ) (e : Bool) (i : Fin 2) (hx : 0 < x) : ‖footLeg β e i x‖ = x := by
  rw [footLeg, norm_mirror]
  split_ifs
  · rw [← turnLower_single β hx, norm_turnLower, PiLp.norm_single, norm_neg,
      Real.norm_of_nonneg hx.le]
  · rw [PiLp.norm_single, Real.norm_of_nonneg hx.le]

/-- The legs lie in the plane of the centres. -/
theorem footLeg_one (β : ℝ → ℝ) (e : Bool) (i : Fin 2) (x : ℝ) : footLeg β e i x 1 = 0 := by
  rw [footLeg]
  split_ifs <;> simp [mirror, turnedLeg]

/-- The turned leg is smooth. -/
theorem contDiff_turnedLeg (hβ : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ (turnedLeg β) := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · exact (contDiff_id.mul hβ.sin).neg
  · exact contDiff_const
  · exact (contDiff_id.mul hβ.cos).neg

/-- The legs are smooth. -/
theorem contDiff_footLeg (hβ : ContDiff ℝ ∞ β) (e : Bool) (i : Fin 2) :
    ContDiff ℝ ∞ (footLeg β e i) := by
  refine (contDiff_mirror e).comp ?_
  split_ifs
  · exact contDiff_turnedLeg hβ
  · refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp <;> fun_prop

/-- The legs do not meet. -/
theorem eq_of_footLeg_eq {b : ℝ} (hβ : IsTurnAngle β b) {j : Fin 2} {y : ℝ} (hx : 0 < x)
    (hy : 0 < y) (h : footLeg β e i x = footLeg β e j y) : i = j ∧ x = y := by
  have h1 := congrArg norm h
  rw [norm_footLeg β e i hx, norm_footLeg β e j hy] at h1
  subst h1
  refine ⟨?_, rfl⟩
  have h2 := (mirror_mirror e _).symm.trans ((congrArg (mirror e) h).trans (mirror_mirror e _))
  have h3 : turnedLeg β x ≠ EuclideanSpace.single 2 x := fun h4 => by
    have h5 : -(x * cos (β x)) = x := (congrArg (fun v : Space => v 2) h4).trans (by simp)
    have h6 : cos (β x) = cos π := by
      rw [Real.cos_pi]
      exact mul_left_cancel₀ hx.ne' (by linarith)
    have h7 := hβ.mem_Icc x
    have h8 := Real.pi_pos
    have := Real.injOn_cos ⟨h7.1, by linarith [h7.2]⟩ ⟨h8.le, le_rfl⟩ h6
    linarith [h7.2]
  by_cases hi : i = turnedRibbon e <;> by_cases hj : j = turnedRibbon e
  · rw [hi, hj]
  · rw [if_pos hi, if_neg hj] at h2
    exact absurd h2 h3
  · rw [if_neg hi, if_pos hj] at h2
    exact absurd h2.symm h3
  · omega

/-! ### The drawing -/

/-- **The drawing of the coupon with its legs** in the coordinates of the box. -/
def hookCurves (β : ℝ → ℝ) (e : Bool) (d : Fin 2 → Bool) : PlanarCurves (crownGraph d) where
  curve i s := (boxCoordinates (footLeg β e i (1 + 41 / 100 * s))).2
  across _ q := 1 / 2 + 50 / 141 * sin ((2 * q.1 - 1) * (π / 4))
  low _ := 41 / 282
  high _ := 100 / 141

variable {d : Fin 2 → Bool}

/-- The curves of the drawing are the legs, in the coordinates of the box. -/
theorem footBoxPoint_curve (β : ℝ → ℝ) (e : Bool) (d : Fin 2 → Bool) (i : Fin 2) (s : ℝ) :
    footBoxPoint (1 / 2, (hookCurves β e d).curve i s) = footLeg β e i (1 + 41 / 100 * s) := by
  have h1 : (boxCoordinates (footLeg β e i (1 + 41 / 100 * s))).1 = 1 / 2 := by
    have h2 : 3 / 20 * (1 - 2 * (boxCoordinates (footLeg β e i (1 + 41 / 100 * s))).1) = 0 :=
      (congrArg (fun v : Space => v 1) (footBoxPoint_boxCoordinates _)).trans (footLeg_one β e i _)
    linarith
  rw [← h1]
  exact footBoxPoint_boxCoordinates _

/-- The square of the drawing is the square of the coupon, in the coordinates of the box. -/
theorem footBoxPoint_square (β : ℝ → ℝ) (e : Bool) (d : Fin 2 → Bool) (c : Fin 1) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    footBoxPoint (1 / 2, (hookCurves β e d).square c q) = couponSquare 1 false q := by
  have h1 := cos_angle_pos hq.1
  have e1 : 141 / 100 * (2 * (1 / 2 + 50 / 141 * sin ((2 * q.1 - 1) * (π / 4))) - 1) =
    sin ((2 * q.1 - 1) * (π / 4)) := by ring
  have e2 : (141 / 100 * (2 * (41 / 282 + 100 / 141 * q.2) - 1) : ℝ) = 2 * q.2 - 1 := by ring
  have h3 : sin ((2 * q.1 - 1) * (π / 4)) ^ 2 ≤ 1 / 2 := by
    have h2 := Real.sin_sq_add_cos_sq ((2 * q.1 - 1) * (π / 4))
    have h5 := Real.cos_sq ((2 * q.1 - 1) * (π / 4))
    have h6 : 0 ≤ cos (2 * ((2 * q.1 - 1) * (π / 4))) := by
      refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_ <;>
        nlinarith [Real.pi_pos, hq.1.1, hq.1.2]
    linarith
  have h4 : (2 * q.2 - 1) ^ 2 ≤ 1 := by
    nlinarith [hq.2.1, hq.2.2]
  ext j
  fin_cases j
  · simp [footBoxPoint, hookCurves, PlanarCurves.square, couponSquare, mirror]
    ring
  · simp [footBoxPoint, couponSquare, mirror]
  · show boxHeight (141 / 100 * (2 * (1 / 2 + 50 / 141 * sin ((2 * q.1 - 1) * (π / 4))) - 1))
      (141 / 100 * (2 * (41 / 282 + 100 / 141 * q.2) - 1)) =
        (2 * q.2 - 1) * (1 * cos ((2 * q.1 - 1) * (π / 4)))
    rw [e1, e2, boxHeight_of_sq_le h4, arcHeight_of_sq_le h3, one_mul,
      ← Real.abs_cos_eq_sqrt_one_sub_sin_sq, abs_of_pos h1]

/-- The curves of the drawing are smooth. -/
theorem contDiff_curve (hβ : ContDiff ℝ ∞ β) (e : Bool) (d : Fin 2 → Bool) (i : Fin 2) :
    ContDiff ℝ ∞ ((hookCurves β e d).curve i) :=
  (contDiff_boxCoordinates.comp ((contDiff_footLeg hβ e i).comp
    (contDiff_const.add (contDiff_const.mul contDiff_id)))).snd

/-- The velocity of the curves, compared with the change of the height of the legs. -/
theorem IsHookAngle.exists_deriv_curve (h : IsHookAngle β μ) (e : Bool) (d : Fin 2 → Bool)
    (i : Fin 2) {s : ℝ} (hs : 0 ≤ s) : ∃ k > 0, ∃ l ≥ 0,
      k * (deriv ((hookCurves β e d).curve i) s).2 =
        deriv (fun x => footLeg β e i x 2) (1 + 41 / 100 * s) + l ∧
      (i ≠ turnedRibbon e ∨ 13 / 10 ≤ 1 + 41 / 100 * s → l = 0) := by
  set c := (hookCurves β e d).curve i with hc
  have h1 := ((contDiff_curve h.contDiff e d i).differentiable (by simp) s).hasDerivAt
  have hL := contDiff_footLeg h.contDiff e i
  have hLj : ∀ j, ContDiff ℝ ∞ fun x => footLeg β e i x j := fun j =>
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp hL
  have hx : HasDerivAt (fun s : ℝ => 1 + 41 / 100 * s) (41 / 100 * 1) s :=
    ((hasDerivAt_id s).const_mul _).const_add _
  have h2 : ∀ j, HasDerivAt (fun s => footLeg β e i (1 + 41 / 100 * s) j)
      (deriv (fun x => footLeg β e i x j) (1 + 41 / 100 * s) * (41 / 100 * 1)) s := fun j =>
    (((hLj j).differentiable (by simp)) _).hasDerivAt.comp s hx
  have h3 : ∀ s, 141 / 100 * (2 * (c s).1 - 1) = footLeg β e i (1 + 41 / 100 * s) 0 := fun s =>
    congrArg (fun v : Space => v 0) (footBoxPoint_curve β e d i s)
  have h4 : ∀ s, boxHeight (footLeg β e i (1 + 41 / 100 * s) 0) (141 / 100 * (2 * (c s).2 - 1)) =
      footLeg β e i (1 + 41 / 100 * s) 2 := fun s => by
    rw [← h3]
    exact congrArg (fun v : Space => v 2) (footBoxPoint_curve β e d i s)
  have h5 : HasDerivAt (fun s => 141 / 100 * (2 * (c s).2 - 1)) (141 / 100 * (2 * (deriv c s).2))
      s := (((hasFDerivAt_snd.comp_hasDerivAt s h1).const_mul 2).sub_const 1).const_mul _
  obtain ⟨k, hk, h6⟩ := exists_hasDerivAt_boxHeight (h2 0) h5
  simp only [h4] at h6
  have h7 := h6.unique (h2 2)
  set x := 1 + 41 / 100 * s with hxs
  set ζ := 141 / 100 * (2 * (c s).2 - 1) with hζ
  set Z := footLeg β e i x 2 with hZ
  set X := footLeg β e i x 0 with hX
  have hx1 : 1 ≤ x := by linarith
  have h8 : i ≠ turnedRibbon e ∨ 13 / 10 ≤ x → (1 - smoothStep 1 (11 / 10) (ζ ^ 2)) * ζ *
      (deriv (fun x => footLeg β e i x 0) x * deriv arcHeight X) = 0 := by
    rintro (hi | hi)
    · have h9 : (fun x => footLeg β e i x 0) = fun _ => 0 := by
        funext x
        rw [footLeg, if_neg hi]
        simp [mirror]
      rw [h9, deriv_const, zero_mul, mul_zero]
    rcases le_or_gt (11 / 10) (ζ ^ 2) with h9 | h9
    · rw [smoothStep_of_ge (by norm_num) h9, sub_self, zero_mul, zero_mul]
    · have h10 : x ^ 2 = X ^ 2 + Z ^ 2 := by
        rw [← norm_footLeg β e i (zero_lt_one.trans_le hx1), EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_three, footLeg_one]
        ring
      have h11 := sq_le_sq.2 (abs_boxHeight_le X ζ)
      rw [h4] at h11
      rw [deriv_arcHeight_of_lt_sq (by nlinarith), mul_zero, mul_zero]
  refine ⟨k * (141 / 100 * 2) * (100 / 41), by positivity,
    -((1 - smoothStep 1 (11 / 10) (ζ ^ 2)) * ζ * (deriv (fun x => footLeg β e i x 0) x *
      deriv arcHeight X)), ?_, by linear_combination 100 / 41 * h7,
    fun hi => by rw [h8 hi, neg_zero]⟩
  by_cases hi : i ≠ turnedRibbon e ∨ 13 / 10 ≤ x
  · rw [h8 hi, neg_zero]
  push Not at hi
  have h9 : ∀ y ∈ Ioo (10 / 13 : ℝ) (13 / 10),
      footLeg β e i y 0 = outward e / 2 * y ∧ 0 < footLeg β e i y 2 := fun y hy => by
    have e1 : 5 * π / 6 = π - π / 6 := by ring
    rw [footLeg, if_pos hi.1, turnedLeg, h.eq_of_mem y hy, e1, Real.sin_pi_sub, Real.cos_pi_sub,
      Real.sin_pi_div_six, Real.cos_pi_div_six]
    refine ⟨by cases e <;> simp [mirror, outward] <;> ring, ?_⟩
    have : 0 < y := by linarith [hy.1]
    simp [mirror]
    positivity
  have h10 : x ∈ Ioo (10 / 13 : ℝ) (13 / 10) := ⟨by linarith, hi.2⟩
  have h11 : deriv (fun x => footLeg β e i x 0) x = outward e / 2 := by
    have h12 : (fun x => footLeg β e i x 0) =ᶠ[𝓝 x] fun y => outward e / 2 * y := by
      filter_upwards [Ioo_mem_nhds h10.1 h10.2] with y hy using (h9 y hy).1
    rw [h12.deriv_eq]
    simp
  have h12 : 0 < ζ := (strictMono_boxHeight X).lt_iff_lt.1 <| by
    rw [h4, boxHeight, zero_mul]
    exact (h9 x h10).2
  have h13 := mul_deriv_arcHeight_nonpos X
  have h14 := sub_nonneg.2 (smoothStep_le_one 1 (11 / 10) (ζ ^ 2))
  have h15 : X = outward e / 2 * x := (h9 x h10).1
  have h16 : outward e / 2 * deriv arcHeight X * x = X * deriv arcHeight X := by
    linear_combination -deriv arcHeight X * h15
  rw [h11]
  exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h14 h12.le)
    (nonpos_of_mul_nonpos_left (h16.trans_le h13) (zero_lt_one.trans_le hx1)))

/-- **The vertical leg** rises. -/
theorem IsHookAngle.deriv_axis_pos (h : IsHookAngle β μ) (d : Fin 2 → Bool)
    (hi : i ≠ turnedRibbon e) {s : ℝ} (hs : 0 ≤ s) :
    0 < (deriv ((hookCurves β e d).curve i) s).2 := by
  obtain ⟨k, hk, l, -, h1, h2⟩ := h.exists_deriv_curve e d i hs
  have h3 : (fun x => footLeg β e i x 2) = fun x => x := by
    funext x
    rw [footLeg, if_neg hi]
    simp [mirror]
  rw [h2 (Or.inl hi), h3, deriv_id'', add_zero] at h1
  exact pos_of_mul_pos_right (h1 ▸ one_pos) hk.le

/-- **The turned leg** rises up to one highest point, and then it falls. -/
theorem IsHookAngle.deriv_hook_pos (h : IsHookAngle β μ) (e : Bool) (d : Fin 2 → Bool) {s : ℝ}
    (hs : 0 ≤ s) (hne : s ≠ 100 / 41 * (μ - 1)) : 0 < (100 / 41 * (μ - 1) - s) *
      (deriv ((hookCurves β e d).curve (turnedRibbon e)) s).2 := by
  obtain ⟨k, hk, l, hl, h1, h2⟩ := h.exists_deriv_curve e d (turnedRibbon e) hs
  have h3 : (fun x => footLeg β e (turnedRibbon e) x 2) = fun x => turnedLeg β x 2 := by
    funext x
    rw [footLeg, if_pos rfl]
    rfl
  rw [h3] at h1
  have h4 := h.deriv_pos (1 + 41 / 100 * s) (by linarith) fun h5 => hne (by linarith)
  have h5 : μ - (1 + 41 / 100 * s) = 41 / 100 * (100 / 41 * (μ - 1) - s) := by ring
  rw [h5] at h4
  rcases hne.lt_or_gt with h6 | h6
  · have h7 := pos_of_mul_pos_right h4 (mul_nonneg (by norm_num) (sub_nonneg.2 h6.le))
    exact mul_pos (sub_pos.2 h6) (pos_of_mul_pos_right (h1 ▸ add_pos_of_pos_of_nonneg h7 hl) hk.le)
  · have h7 : deriv (fun x => turnedLeg β x 2) (1 + 41 / 100 * s) < 0 :=
      neg_of_mul_pos_right h4 (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.2 h6.le))
    rw [h2 (Or.inr (by linarith [h.mem.1])), add_zero] at h1
    exact mul_pos_of_neg_of_neg (sub_neg.2 h6) (neg_of_mul_neg_right (h1 ▸ h7) hk.le)

/-- The highest point of the turned leg is not degenerate. -/
theorem IsHookAngle.iteratedDeriv_hook_neg (h : IsHookAngle β μ) (e : Bool) (d : Fin 2 → Bool) :
    iteratedDeriv 2 (fun s => ((hookCurves β e d).curve (turnedRibbon e) s).2)
      (100 / 41 * (μ - 1)) < 0 := by
  set Z : ℝ → ℝ := fun x => turnedLeg β x 2 with hZ
  have hZ2 : ∀ x, footLeg β e (turnedRibbon e) x 2 = Z x := fun x => by
    rw [footLeg, if_pos rfl]
    rfl
  have hc : ContDiff ℝ ∞ Z := (contDiff_id.mul h.contDiff.cos).neg
  have hμ := h.mem.1
  have e1 : 1 + 41 / 100 * (100 / 41 * (μ - 1)) = μ := by ring
  -- the highest point lies above the coupon
  have h1 : 11 / 10 < Z μ ^ 2 := by
    have h2 : StrictMonoOn Z (Icc 1 μ) := strictMonoOn_of_deriv_pos (convex_Icc 1 μ)
      hc.continuous.continuousOn fun x hx => by
        rw [interior_Icc] at hx
        exact pos_of_mul_pos_right (h.deriv_pos x hx.1.le hx.2.ne) (sub_nonneg.2 hx.2.le)
    have h3 := h2 (a := 5 / 4) (b := μ) ⟨by norm_num, by linarith⟩ ⟨by linarith, le_rfl⟩
      (by linarith)
    have h4 : Z (5 / 4) = 5 / 4 * (√3 / 2) := by
      simp only [hZ, turnedLeg, h.eq_of_mem (5 / 4) ⟨by norm_num, by norm_num⟩]
      rw [← Real.cos_pi_div_six, show 5 * π / 6 = π - π / 6 by ring, Real.cos_pi_sub]
      simp
    have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have h6 := Real.sqrt_nonneg 3
    nlinarith
  have h2 : (fun s => ((hookCurves β e d).curve (turnedRibbon e) s).2)
      =ᶠ[𝓝 (100 / 41 * (μ - 1))] fun s => (1 + 100 / 141 * Z (1 + 41 / 100 * s)) / 2 := by
    have h3 : Continuous fun s => Z (1 + 41 / 100 * s) ^ 2 :=
      (hc.continuous.comp (by fun_prop)).pow 2
    filter_upwards [h3.continuousAt.eventually
      (lt_mem_nhds (h1.trans_eq (congrArg (fun x => Z x ^ 2) e1).symm))] with s hs
    have h4 : boxHeight (141 / 100 * (2 * ((hookCurves β e d).curve (turnedRibbon e) s).1 - 1))
        (141 / 100 * (2 * ((hookCurves β e d).curve (turnedRibbon e) s).2 - 1)) =
          Z (1 + 41 / 100 * s) :=
      (congrArg (fun v : Space => v 2) (footBoxPoint_curve β e d (turnedRibbon e) s)).trans (hZ2 _)
    have h5 := (strictMono_boxHeight _).injective (h4.trans (boxHeight_of_le_sq hs.le _).symm)
    linarith
  have h3 : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → ∀ s, HasDerivAt (fun s => f (1 + 41 / 100 * s))
      (deriv f (1 + 41 / 100 * s) * (41 / 100 * 1)) s := fun f hf s =>
    ((hf.differentiable (by simp)) _).hasDerivAt.comp s
      (((hasDerivAt_id s).const_mul _).const_add _)
  have h4 : deriv (fun s => (1 + 100 / 141 * Z (1 + 41 / 100 * s)) / 2) =
      fun s => 41 / 282 * deriv Z (1 + 41 / 100 * s) := by
    funext s
    rw [((((h3 Z hc s).const_mul (100 / 141)).const_add 1).div_const 2).deriv]
    ring
  have h5 := h.iteratedDeriv_neg
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h5
  rw [h2.iteratedDeriv_eq, iteratedDeriv_succ, iteratedDeriv_one, h4,
    ((h3 (deriv Z) (hc.iterate_deriv 1) _).const_mul _).deriv, e1]
  linarith

/-- On its way down the turned leg passes the upper base of the coupon outside of the coupon. -/
theorem IsHookAngle.lt_curve (h : IsHookAngle β μ) (e : Bool) (d : Fin 2 → Bool) {s : ℝ}
    (hs : 100 / 41 * (μ - 1) ≤ s)
    (hs' : ((hookCurves β e d).curve (turnedRibbon e) s).2 = 41 / 282 + 100 / 141) :
    50 / 141 * sin (π / 4) <
      outward e * (((hookCurves β e d).curve (turnedRibbon e) s).1 - 1 / 2) := by
  have hx : 13 / 10 < 1 + 41 / 100 * s := by linarith [h.mem.1]
  have h1 := footBoxPoint_curve β e d (turnedRibbon e) s
  set c := (hookCurves β e d).curve (turnedRibbon e) s
  set x := 1 + 41 / 100 * s
  have h2 := h.mem_Icc x
  have h3 : outward e * (141 / 100 * (2 * c.1 - 1)) = x * sin (β x) := by
    have h4 : 141 / 100 * (2 * c.1 - 1) = footLeg β e (turnedRibbon e) x 0 :=
      congrArg (fun v : Space => v 0) h1
    rw [h4, footLeg, if_pos rfl]
    cases e <;> simp [mirror, turnedLeg, outward]
  have h4 : |x * cos (β x)| ≤ 1 := by
    have h5 : boxHeight (141 / 100 * (2 * c.1 - 1)) (141 / 100 * (2 * c.2 - 1)) =
        footLeg β e (turnedRibbon e) x 2 := congrArg (fun v : Space => v 2) h1
    have h6 := abs_boxHeight_le (141 / 100 * (2 * c.1 - 1)) (141 / 100 * (2 * c.2 - 1))
    rw [h5, hs', footLeg, if_pos rfl] at h6
    have h7 : |-(x * cos (β x))| ≤ |141 / 100 * (2 * (41 / 282 + 100 / 141) - 1)| := h6
    rw [abs_neg] at h7
    exact h7.trans_eq (by norm_num)
  have h5 : 0 ≤ x * sin (β x) := mul_nonneg (by linarith)
    (Real.sin_nonneg_of_nonneg_of_le_pi h2.1 (by linarith [h2.2, Real.pi_pos]))
  have h6 : sin (π / 4) < x * sin (β x) := by
    have h7 := sq_le_one_iff_abs_le_one _ |>.2 h4
    have h8 := Real.sin_sq_add_cos_sq (β x)
    have h9 : sin (π / 4) ^ 2 = 1 / 2 := by
      rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt two_pos.le]
      norm_num
    have h10 : (x * sin (β x)) ^ 2 + (x * cos (β x)) ^ 2 = x ^ 2 := by
      linear_combination x ^ 2 * h8
    have h11 : 3 / 2 < x ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 h5 (by linarith)
  linarith

/-- The leg that is not turned is the turned one of the other foot. -/
theorem ne_turnedRibbon_iff : i ≠ turnedRibbon e ↔ i = turnedRibbon !e := by
  cases e <;> simp only [turnedRibbon] <;> simp <;> omega

/-- The legs are vertical at their ends. -/
theorem IsHookAngle.eventually_curve (h : IsHookAngle β μ) (e : Bool) (d : Fin 2 → Bool)
    (i : Fin 2) : ∀ᶠ s in 𝓝 1, (hookCurves β e d).curve i s = (1 / 2,
      1 / 2 + (if i = turnedRibbon e then -1 else 1) * (50 / 141 * (1 + 41 / 100 * s))) := by
  have h1 : ∀ᶠ x in 𝓝 (141 / 100 : ℝ), β x = 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun h1 => (h.tsupport_subset h1).2.false
  have h2 : Tendsto (fun s : ℝ => 1 + 41 / 100 * s) (𝓝 1) (𝓝 (141 / 100)) :=
    (show Continuous fun s : ℝ => 1 + 41 / 100 * s by fun_prop).tendsto' _ _ (by norm_num)
  filter_upwards [h2.eventually h1] with s hs
  have h3 : footBoxPoint (1 / 2, 1 / 2, 1 / 2 + (if i = turnedRibbon e then -1 else 1) *
      (50 / 141 * (1 + 41 / 100 * s))) = footLeg β e i (1 + 41 / 100 * s) := by
    ext j
    fin_cases j
    · split_ifs with hi <;> simp [footBoxPoint, footLeg, hi, turnedLeg, hs, mirror]
    · simp [footBoxPoint, footLeg_one]
    · show boxHeight (141 / 100 * (2 * (1 / 2) - 1)) (141 / 100 * (2 * (1 / 2 +
        (if i = turnedRibbon e then -1 else 1) * (50 / 141 * (1 + 41 / 100 * s))) - 1)) = _
      rw [show (141 / 100 * (2 * (1 / 2) - 1) : ℝ) = 0 by norm_num, boxHeight_zero]
      split_ifs with hi
      · simp [footLeg, hi, turnedLeg, hs, mirror]
        ring
      · simp [footLeg, hi, mirror]
        ring
  show (boxCoordinates (footLeg β e i (1 + 41 / 100 * s))).2 = _
  rw [← h3, boxCoordinates_footBoxPoint]

/-- The turned leg ends at the bottom of the box and the vertical one at the top. -/
theorem IsHookAngle.curve_one (h : IsHookAngle β μ) (e : Bool) (d : Fin 2 → Bool) :
    (hookCurves β e d).curve (turnedRibbon e) 1 = (1 / 2, level false) ∧
      (hookCurves β e d).curve (turnedRibbon !e) 1 = (1 / 2, level true) := by
  refine ⟨(h.eventually_curve e d _).self_of_nhds.trans ?_,
    (h.eventually_curve e d _).self_of_nhds.trans ?_⟩
  · rw [if_pos rfl]
    norm_num [level]
  · rw [if_neg (ne_turnedRibbon_iff.2 rfl)]
    norm_num [level]

/-- The point of a curve at the parameter `s` has the distance `1 + 41 s / 100` from the centre of
the foot. -/
theorem norm_footBoxPoint_curve (β : ℝ → ℝ) (e : Bool) (d : Fin 2 → Bool) (i : Fin 2) {s : ℝ}
    (hs : -1 < s) : ‖footBoxPoint (1 / 2, (hookCurves β e d).curve i s)‖ = 1 + 41 / 100 * s := by
  rw [footBoxPoint_curve, norm_footLeg β e i (by linarith)]

/-- The curves run inside the square. -/
theorem curve_mem (β : ℝ → ℝ) (e : Bool) (d : Fin 2 → Bool) (i : Fin 2) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : (hookCurves β e d).curve i s ∈ openSquare := by
  have h1 := norm_footBoxPoint_curve β e d i (s := s) (by linarith [hs.1])
  set c := (hookCurves β e d).curve i s
  have h3 : ∀ j, |footBoxPoint (1 / 2, c) j| < 141 / 100 := fun j =>
    (PiLp.norm_apply_le (footBoxPoint (1 / 2, c)) j).trans_lt (by rw [h1]; linarith [hs.2])
  have h4 : |141 / 100 * (2 * c.1 - 1)| < 141 / 100 := h3 0
  have h5 : |141 / 100 * (2 * c.2 - 1)| < 141 / 100 := by
    by_contra! h6
    have h7 : 11 / 10 ≤ (141 / 100 * (2 * c.2 - 1)) ^ 2 := by
      rw [← sq_abs]
      nlinarith
    refine h6.not_gt ?_
    rw [← boxHeight_of_le_sq h7 (141 / 100 * (2 * c.1 - 1))]
    exact h3 2
  rw [abs_lt] at h4 h5
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The places of the legs on the upper base of the coupon. -/
def hookPlace (e : Bool) (i : Fin 2) : ℝ :=
  if i = turnedRibbon e then 1 / 2 + outward e / 3 else 1 / 2

/-- The legs start in the interior of the upper base of the coupon. -/
theorem hookPlace_mem (e : Bool) (i : Fin 2) : hookPlace e i ∈ Ioo (0 : ℝ) 1 := by
  cases e <;> simp only [hookPlace, outward] <;> split_ifs <;> constructor <;> norm_num

/-- The legs are numbered from left to right. -/
theorem strictMono_hookPlace (e : Bool) : StrictMono (hookPlace e) :=
  Fin.strictMono_iff_lt_succ.2 fun i => by
    obtain rfl := Subsingleton.elim i 0
    cases e <;> norm_num [hookPlace, turnedRibbon, outward]

/-- The legs start at the upper base of the coupon. -/
theorem IsHookAngle.curve_zero (h : IsHookAngle β μ) (e : Bool) (d : Fin 2 → Bool) (i : Fin 2) :
    (hookCurves β e d).curve i 0 = (hookCurves β e d).square (0 : Fin 1) (hookPlace e i, 1) := by
  have h1 : (hookPlace e i, (1 : ℝ)) ∈ unitSquare :=
    ⟨Ioo_subset_Icc_self (hookPlace_mem e i), zero_le_one, le_rfl⟩
  have h2 : footBoxPoint (1 / 2, (hookCurves β e d).curve i 0) =
      footBoxPoint (1 / 2, (hookCurves β e d).square (0 : Fin 1) (hookPlace e i, 1)) := by
    rw [footBoxPoint_curve, footBoxPoint_square β e d 0 h1, footLeg, hookPlace]
    split_ifs with hi
    · have e1 : (2 * (1 / 2 + outward e / 3) - 1) * (π / 4) = outward e * (π / 6) := by ring
      rw [turnedLeg, h.eq_of_mem _ ⟨by norm_num, by norm_num⟩, couponSquare]
      simp only [e1, show 5 * π / 6 = π - π / 6 by ring, Real.sin_pi_sub, Real.cos_pi_sub]
      ext j
      cases e <;> fin_cases j <;> simp [mirror, outward] <;> norm_num
    · ext j
      cases e <;> fin_cases j <;> simp [mirror, couponSquare] <;> norm_num
  exact (Prod.mk.inj (injective_footBoxPoint h2)).2

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The drawing is a ribbon graph.** -/
theorem IsHookAngle.isGood_hookCurves (h : IsHookAngle β μ) (e : Bool) {d : Fin 2 → Bool}
    {col : (crownGraph d).Colouring C} {X : C} (hcol : ∀ i : Fin 2, col.ribbon i = X)
    {A B : Boundary C} (hA : A.pts = {((1 / 2, 1 / 2), (1, 0), X, !d (turnedRibbon e))})
    (hB : B.pts = {((1 / 2, 1 / 2), (1, 0), X, d (turnedRibbon !e))}) :
    (hookCurves β e d).IsGood col A B where
  annular _ := rfl
  contDiff i := contDiff_curve h.contDiff e d i
  regular i s hs h0 := by
    have h1 := ((contDiff_curve h.contDiff e d i).differentiable (by simp) s).hasDerivAt
    rw [h0] at h1
    have h2 := ((contDiff_footBoxPoint.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk h1)
    have h3 := h2.norm_sq
    have h4 : (fun s => ‖(footBoxPoint ∘ fun s => (1 / 2, (hookCurves β e d).curve i s)) s‖ ^ 2)
        =ᶠ[𝓝 s] fun s => (1 + 41 / 100 * s) ^ 2 := by
      filter_upwards [lt_mem_nhds (show -1 < s by linarith [hs.1])] with s hs
      exact congrArg (· ^ 2) (norm_footBoxPoint_curve β e d i hs)
    have h5 := (h3.congr_of_eventuallyEq h4.symm).unique
      ((((hasDerivAt_id s).const_mul (41 / 100)).const_add 1).pow 2)
    rw [show ((0 : ℝ), (0 : ℝ × ℝ)) = 0 from rfl, map_zero, inner_zero_right] at h5
    simp at h5
    linarith [hs.1]
  injective i j s hs t ht hst := by
    have h1 : footLeg β e i (1 + 41 / 100 * s) = footLeg β e j (1 + 41 / 100 * t) :=
      (footBoxPoint_curve β e d i s).symm.trans
        ((congrArg (fun p => footBoxPoint (1 / 2, p)) hst).trans (footBoxPoint_curve β e d j t))
    obtain ⟨h2, h3⟩ := eq_of_footLeg_eq h.toIsTurnAngle (by linarith [hs.1]) (by linarith [ht.1]) h1
    exact ⟨h2, by linarith⟩
  contDiff_across _ := contDiff_const.add (contDiff_const.mul
    (((contDiff_const.mul contDiff_fst).sub contDiff_const).mul contDiff_const).sin)
  across_increases c q hq := by
    have h1 : HasDerivAt (fun x : ℝ => 1 / 2 + 50 / 141 * sin ((2 * x - 1) * (π / 4))) _ q.1 :=
      (((((hasDerivAt_id q.1).const_mul 2).sub_const 1).mul_const (π / 4)).sin.const_mul
        (50 / 141)).const_add (1 / 2)
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => 1 / 2 + 50 / 141 * sin ((2 * q.1 - 1) * (π / 4))) _ q :=
      h1.comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have h3 := cos_angle_pos hq.1
    show 0 < fderiv ℝ (fun q : ℝ × ℝ => 1 / 2 + 50 / 141 * sin ((2 * q.1 - 1) * (π / 4))) q (1, 0)
    rw [h2.fderiv]
    simp
    positivity
  high_pos _ := by norm_num [hookCurves]
  square_mem c q hq := by
    have h1 := Real.abs_sin_le_one ((2 * q.1 - 1) * (π / 4))
    rw [abs_le] at h1
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [PlanarCurves.square, hookCurves] <;>
      linarith [hq.2.1, hq.2.2]
  square_injective c c' _ _ _ _ _ := Subsingleton.elim (α := Fin 1) c c'
  avoids i c s hs q hq hsq := by
    have h1 : footBoxPoint (1 / 2, (hookCurves β e d).curve i s) = couponSquare 1 false q :=
      (congrArg (fun p => footBoxPoint (1 / 2, p)) hsq).trans (footBoxPoint_square β e d c hq)
    have h2 := norm_footBoxPoint_curve β e d i (s := s) (by linarith [hs.1])
    have h3 := norm_couponSquare_le zero_le_one false hq
    rw [← h1] at h3
    have h4 : s = 0 := le_antisymm (by linarith [h2.symm.trans_le h3]) hs.1
    subst h4
    have h5 : 41 / 282 + 100 / 141 * (1 : ℝ) = 41 / 282 + 100 / 141 * q.2 :=
      congrArg Prod.snd ((h.curve_zero e d i).symm.trans hsq)
    exact ⟨false, true, List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩, rfl, by
      simp only [level, if_true]
      linarith⟩
  attached c top := by
    cases top
    · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, List.Forall₂.nil⟩
    refine ⟨(List.finRange 2).map (hookPlace e),
      (strictMono_hookPlace e).sortedLT_listMap.2 (List.sortedLT_finRange 2), ?_, ?_⟩
    · exact List.forall_mem_map.2 fun i _ => hookPlace_mem e i
    · refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2
        fun i _ => ⟨h.curve_zero e d i, ?_⟩))
      have h1 : 0 < (deriv ((hookCurves β e d).curve i) 0).2 := by
        by_cases hi : i = turnedRibbon e
        · have h2 : 0 < 100 / 41 * (μ - 1) := by linarith [h.mem.1]
          have h3 := h.deriv_hook_pos e d le_rfl h2.ne
          rw [sub_zero] at h3
          rw [hi]
          exact pos_of_mul_pos_right h3 h2.le
        · exact h.deriv_axis_pos d hi le_rfl
      simpa [outward, level] using h1
  mem i s hs hfree := curve_mem β e d i ⟨hs.1, hs.2.lt_of_ne
    (hfree true ((crownGraph_isFree_iff d (i, true)).2 rfl))⟩
  free b hb := by
    obtain ⟨i, b⟩ := b
    obtain rfl : b = true := (crownGraph_isFree_iff d _).1 hb
    have h1 : ∀ᶠ s in 𝓝[Icc 0 1] (1 : ℝ), ((hookCurves β e d).curve i s).1 = 1 / 2 :=
      ((h.eventually_curve e d i).mono fun s hs => congrArg Prod.fst hs).filter_mono
        nhdsWithin_le_nhds
    obtain rfl | rfl : i = turnedRibbon e ∨ i = turnedRibbon !e :=
      (em _).imp_right ne_turnedRibbon_iff.1
    · exact ⟨false, ((1 / 2, 1 / 2), (1, 0), X, !d (turnedRibbon e)), hA ▸ rfl, hcol _,
        by simp [upward, crownGraph], (h.curve_one e d).1, h1⟩
    · exact ⟨true, ((1 / 2, 1 / 2), (1, 0), X, d (turnedRibbon !e)), hB ▸ rfl, hcol _,
        by simp [upward, crownGraph], (h.curve_one e d).2, h1⟩
  covered top a ha := by
    cases top
    · obtain rfl : a = _ := mem_singleton_iff.1 (hA ▸ ha)
      exact ⟨(turnedRibbon e, true), (crownGraph_isFree_iff d _).2 rfl, (h.curve_one e d).1⟩
    · obtain rfl : a = _ := mem_singleton_iff.1 (hB ▸ ha)
      exact ⟨(turnedRibbon !e, true), (crownGraph_isFree_iff d _).2 rfl, (h.curve_one e d).2⟩

end FurtherNotions.RelativeHandlebody

end
