/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.GoldmanTuraev.PlanarSurface
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.ClosedArc
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Closing a path by an arc outside a disc

A plane path between two points of a circle that enters the disc at the first and leaves it at the
second is closed by a simple arc outside the disc, whose velocity makes half a turn clockwise.

## Main results

* `FurtherTheory.GoldmanTuraev.exists_periodic_of_arcs`: two arcs with matching ends and velocities
  make a closed curve.
* `FurtherTheory.GoldmanTuraev.exists_closedUp`: the closed curve.
-/

open Filter MeasureTheory Set Topology
open Real hiding exp
open _root_.GoldmanTuraev (IsAngleOn planeComplex eq_norm_smul_iff)
open _root_.GoldmanTuraev.PlanarSurface (circlePoint)

noncomputable section

namespace FurtherTheory.GoldmanTuraev

/-- Two arcs with matching ends and velocities make a closed curve. -/
theorem exists_periodic_of_arcs {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {a T : ℝ} (ha : 0 < a) (haT : a < T) {X V Y W : ℝ → F}
    (hX : ContinuousOn X (Icc 0 a)) (hV : ContinuousOn V (Icc 0 a))
    (hXd : ∀ t ∈ Ioo 0 a, HasDerivAt X (V t) t) (hY : ContinuousOn Y (Icc a T))
    (hW : ContinuousOn W (Icc a T)) (hYd : ∀ t ∈ Ioo a T, HasDerivAt Y (W t) t)
    (hXY : X a = Y a) (hVW : V a = W a) (hYX : Y T = X 0) (hWV : W T = V 0) :
    ∃ pos vel : ℝ → F, (∀ t, HasDerivAt pos (vel t) t) ∧ Continuous vel ∧
      Function.Periodic pos T ∧ (∀ t ∈ Icc 0 a, pos t = X t ∧ vel t = V t) ∧
      ∀ t ∈ Icc a T, pos t = Y t ∧ vel t = W t := by
  have hT : 0 < T := ha.trans haT
  let v : ℝ → F := fun t => if t ≤ a then V t else W t
  have hv1 : ∀ t ∈ Icc 0 a, v t = V t := fun t ht => if_pos ht.2
  have hv2 : ∀ t ∈ Icc a T, v t = W t := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h
    · exact (if_pos le_rfl).trans hVW
    · exact if_neg h.not_ge
  have hv : ContinuousOn v (Icc 0 T) := by
    rw [← Icc_union_Icc_eq_Icc ha.le haT.le]
    exact (hV.congr hv1).union_of_isClosed (hW.congr hv2) isClosed_Icc isClosed_Icc
  have hv0 : v 0 = v T :=
    (hv1 0 (left_mem_Icc.2 ha.le)).trans (hWV.symm.trans (hv2 T (right_mem_Icc.2 haT.le)).symm)
  let vel : ℝ → F := fun t => v (toIcoMod hT 0 t)
  have hper : Function.Periodic vel T := fun t => congrArg v (toIcoMod_periodic hT 0 t)
  have hvel : Continuous vel := by
    have : Fact (0 < T) := ⟨hT⟩
    have hc := AddCircle.liftIco_continuous (f := v) (p := T) (a := 0)
      (by rw [zero_add]; exact hv0) (by rw [zero_add]; exact hv)
    refine (hc.comp (AddCircle.continuous_mk' T)).congr fun t => ?_
    rw [Function.comp_apply]
    have e : ((toIcoMod hT 0 t : ℝ) : AddCircle T) = (t : AddCircle T) := by
      rw [toIcoMod, AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
        sub_zero]
    show AddCircle.liftIco T 0 v (t : AddCircle T) = _
    rw [← e, AddCircle.liftIco_coe_apply (toIcoMod_mem_Ico hT 0 t)]
  have hvv : ∀ t ∈ Icc 0 T, vel t = v t := fun t ht => by
    rcases ht.2.eq_or_lt with rfl | h
    · rw [← hv0, ← zero_add t, hper 0]
      exact congrArg v ((toIcoMod_eq_self hT).2 ⟨le_rfl, by simpa using hT⟩)
    · exact congrArg v ((toIcoMod_eq_self hT).2 ⟨ht.1, by simpa using h⟩)
  have h1 : ∀ t ∈ Icc 0 a, vel t = V t := fun t ht =>
    (hvv t ⟨ht.1, ht.2.trans haT.le⟩).trans (hv1 t ht)
  have h2 : ∀ t ∈ Icc a T, vel t = W t := fun t ht =>
    (hvv t ⟨ha.le.trans ht.1, ht.2⟩).trans (hv2 t ht)
  have hi : ∀ s t, IntervalIntegrable vel volume s t := fun s t => hvel.intervalIntegrable s t
  have hI1 : ∀ t ∈ Icc 0 a, ∫ s in 0..t, vel s = X t - X 0 := fun t ht =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hX.mono (Icc_subset_Icc_right ht.2))
      (fun s hs => by
        rw [h1 s ⟨hs.1.le, hs.2.le.trans ht.2⟩]
        exact hXd s ⟨hs.1, hs.2.trans_le ht.2⟩) (hi _ _)
  have hI2 : ∀ t ∈ Icc a T, ∫ s in 0..t, vel s = Y t - X 0 := fun t ht => by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a t),
      hI1 a (right_mem_Icc.2 ha.le), hXY,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hY.mono (Icc_subset_Icc_right ht.2))
        (fun s hs => by
          rw [h2 s ⟨hs.1.le, hs.2.le.trans ht.2⟩]
          exact hYd s ⟨hs.1, hs.2.trans_le ht.2⟩) (hi _ _)]
    abel
  refine ⟨fun t => X 0 + ∫ s in 0..t, vel s, vel, fun t =>
    (hvel.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _, hvel, fun t => ?_,
    fun t ht => ⟨?_, h1 t ht⟩, fun t ht => ⟨?_, h2 t ht⟩⟩
  · have e := hper.intervalIntegral_add_eq_add 0 t hi
    rw [zero_add, hI2 T (right_mem_Icc.2 haT.le), hYX, sub_self, add_zero] at e
    exact congrArg (X 0 + ·) e
  · show X 0 + ∫ s in 0..t, vel s = X t
    rw [hI1 t ht, add_sub_cancel]
  · show X 0 + ∫ s in 0..t, vel s = Y t
    rw [hI2 t ht, add_sub_cancel]

/-! ### The arc -/

variable {c : EuclideanSpace ℝ (Fin 2)} {ρ b δ k l : ℝ}

/-- The cubic that runs from `0` to `1` and rests at both ends. -/
private def ramp (u : ℝ) : ℝ := 3 * u ^ 2 - 2 * u ^ 3

private theorem hasDerivAt_ramp (u : ℝ) : HasDerivAt ramp (6 * (u * (1 - u))) u := by
  refine (((hasDerivAt_pow 2 u).const_mul 3).sub ((hasDerivAt_pow 3 u).const_mul 2)).congr_deriv ?_
  push_cast
  ring

private theorem ramp_lt_ramp {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ramp u < ramp v := by
  have h : ramp v - ramp u =
      (v - u) * (2 * (u * (1 - u)) + 2 * (v * (1 - v)) + u * (1 - v) + v * (1 - u)) := by
    unfold ramp; ring
  have h1 : 0 ≤ u * (1 - u) := mul_nonneg hu (by linarith)
  have h2 : 0 ≤ v * (1 - v) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ u * (1 - v) := mul_nonneg hu (by linarith)
  have h4 : 0 < v * (1 - u) := mul_pos (by linarith) (by linarith)
  nlinarith [mul_pos (sub_pos.2 huv) (by linarith :
    0 < 2 * (u * (1 - u)) + 2 * (v * (1 - v)) + u * (1 - v) + v * (1 - u))]

private theorem ramp_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : ramp u ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rcases hu.1.eq_or_lt with rfl | h
    · simp [ramp]
    · exact (ramp_lt_ramp le_rfl h hu.2).le.trans' (by simp [ramp])
  · rcases hu.2.eq_or_lt with rfl | h
    · norm_num [ramp]
    · exact (ramp_lt_ramp hu.1 h le_rfl).le.trans (by norm_num [ramp])

variable (k l) in
/-- The cubic that vanishes at `0` and `1` and leaves them with the rates `k` and `-l`. -/
private def bump (u : ℝ) : ℝ := k * (u * (1 - u) ^ 2) + l * (u ^ 2 * (1 - u))

variable (k l) in
/-- The derivative of the bump. -/
private def bumpRate (u : ℝ) : ℝ := k * ((1 - u) * (1 - 3 * u)) + l * (u * (2 - 3 * u))

private theorem hasDerivAt_bump (u : ℝ) : HasDerivAt (bump k l) (bumpRate k l u) u := by
  have h := (hasDerivAt_id u).const_sub 1
  refine ((((hasDerivAt_id u).mul (h.pow 2)).const_mul k).add
    (((hasDerivAt_pow 2 u).mul h).const_mul l)).congr_deriv ?_
  simp [bumpRate]
  ring

private theorem bump_pos (hk : 0 < k) (hl : 0 < l) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < bump k l u := by
  have := hu.1
  have := sub_pos.2 hu.2
  unfold bump
  positivity

private theorem bump_nonneg (hk : 0 < k) (hl : 0 < l) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ bump k l u := by
  have := hu.1
  have := sub_nonneg.2 hu.2
  unfold bump
  positivity

private theorem bumpRate_pos (hk : 0 < k) (hl : 0 < l) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) (1 / 3)) :
    0 < bumpRate k l u :=
  add_pos (mul_pos hk (mul_pos (by linarith [hu.2]) (by linarith [hu.2])))
    (mul_pos hl (mul_pos hu.1 (by linarith [hu.2])))

/-- The bump grows up to a third. -/
private theorem monotoneOn_bump (hk : 0 < k) (hl : 0 < l) :
    MonotoneOn (bump k l) (Icc 0 (1 / 3)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun u _ => (hasDerivAt_bump u).continuousAt.continuousWithinAt)
    (fun u _ => (hasDerivAt_bump u).differentiableAt.differentiableWithinAt) fun u hu => ?_
  rw [(hasDerivAt_bump u).deriv]
  rw [interior_Icc] at hu
  exact (bumpRate_pos hk hl hu).le

variable (c ρ b δ k l) in
/-- The arc outside the disc, from the angle `b` to the angle `b - δ`. -/
private def arcPoint (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[c 0 + ρ * cos (b - δ * ramp u) + bump k l u * cos b,
    c 1 + ρ * sin (b - δ * ramp u) + bump k l u * sin b]

variable (ρ b δ k l) in
/-- The velocity of the arc. -/
private def arcVelocity (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[6 * ρ * δ * (u * (1 - u)) * sin (b - δ * ramp u) + bumpRate k l u * cos b,
    -(6 * ρ * δ * (u * (1 - u)) * cos (b - δ * ramp u)) + bumpRate k l u * sin b]

private theorem hasDerivAt_arcPoint (u : ℝ) :
    HasDerivAt (arcPoint c ρ b δ k l) (arcVelocity ρ b δ k l u) u := by
  have hθ : HasDerivAt (fun u => b - δ * ramp u) (-(δ * (6 * (u * (1 - u))))) u :=
    ((hasDerivAt_ramp u).const_mul δ).const_sub b
  have hp : HasDerivAt (bump k l) (bumpRate k l u) u := hasDerivAt_bump u
  refine Knot.hasDerivAt_euclidean_iff.2 fun i => ?_
  fin_cases i
  · refine (((hθ.cos.const_mul ρ).const_add (c 0)).add (hp.mul_const (cos b))).congr_deriv ?_
    simp [arcVelocity]
    ring
  · refine (((hθ.sin.const_mul ρ).const_add (c 1)).add (hp.mul_const (sin b))).congr_deriv ?_
    simp [arcVelocity]
    ring

private theorem continuous_arcVelocity : Continuous (arcVelocity ρ b δ k l) := by
  unfold arcVelocity ramp bumpRate
  fun_prop

/-- The angles of the arc lie in the first quadrant. -/
private theorem angle_mem (hδ : δ ∈ Ioo 0 b) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    b - δ * ramp u ∈ Ioc 0 b := by
  have h := ramp_mem hu
  constructor
  · nlinarith [hδ.1, hδ.2, h.1, h.2]
  · nlinarith [hδ.1, h.1]

private theorem injOn_arcPoint (hρ : 0 < ρ) (hb : b ∈ Ioo 0 (π / 2)) (hδ : δ ∈ Ioo 0 b) :
    InjOn (arcPoint c ρ b δ k l) (Icc 0 1) := by
  have key : ∀ u, arcPoint c ρ b δ k l u 0 * sin b - arcPoint c ρ b δ k l u 1 * cos b =
      c 0 * sin b - c 1 * cos b + ρ * sin (δ * ramp u) := fun u => by
    have e : sin (δ * ramp u) = sin b * cos (b - δ * ramp u) - cos b * sin (b - δ * ramp u) := by
      rw [← sin_sub]
      congr 1
      ring
    rw [e]
    simp [arcPoint]
    ring
  have hm : ∀ u ∈ Icc (0 : ℝ) 1, δ * ramp u ∈ Icc (-(π / 2)) (π / 2) := fun u hu => by
    have h := angle_mem hδ hu
    have h' := ramp_mem hu
    exact ⟨by nlinarith [pi_pos, hδ.1, h'.1], by linarith [h.1, hb.2]⟩
  refine fun u hu v hv huv => ?_
  have e : sin (δ * ramp u) = sin (δ * ramp v) := by
    have := key u
    rw [huv, key v] at this
    exact (mul_left_cancel₀ hρ.ne' (by linarith)).symm
  have e' : ramp u = ramp v := mul_left_cancel₀ hδ.1.ne' (injOn_sin (hm u hu) (hm v hv) e)
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (ramp_lt_ramp hu.1 h hv.2).ne e'
  · exact (ramp_lt_ramp hv.1 h hu.2).ne e'.symm

private theorem arcPoint_notMem (hρ : 0 < ρ) (hk : 0 < k) (hl : 0 < l) (hb : b ∈ Ioo 0 (π / 2))
    (hδ : δ ∈ Ioo 0 b) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    arcPoint c ρ b δ k l u ∉ Metric.closedBall c ρ := by
  have hθ := angle_mem hδ (Ioo_subset_Icc_self hu)
  have hp := bump_pos hk hl hu
  have hc : 0 < cos (b - δ * ramp u) * cos b + sin (b - δ * ramp u) * sin b := by
    rw [← cos_sub]
    exact cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hb.2], by linarith [hθ.2, pi_pos]⟩
  rw [Metric.mem_closedBall, not_le, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  refine (lt_sqrt hρ.le).2 ?_
  rw [dist_eq, dist_eq, sq_abs, sq_abs]
  simp only [arcPoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have e1 := cos_sq_add_sin_sq (b - δ * ramp u)
  have e2 := cos_sq_add_sin_sq b
  have e : (c 0 + ρ * cos (b - δ * ramp u) + bump k l u * cos b - c 0) ^ 2 +
      (c 1 + ρ * sin (b - δ * ramp u) + bump k l u * sin b - c 1) ^ 2 =
      ρ ^ 2 + 2 * ρ * bump k l u *
        (cos (b - δ * ramp u) * cos b + sin (b - δ * ramp u) * sin b) +
        bump k l u ^ 2 := by
    linear_combination ρ ^ 2 * e1 + bump k l u ^ 2 * e2
  rw [e]
  have h1 := mul_pos (mul_pos (mul_pos two_pos hρ) hp) hc
  nlinarith [sq_nonneg (bump k l u)]

/-- The abscissa grows along the first third of the arc. -/
private theorem arcPoint_zero_lt (hρ : 0 < ρ) (hk : 0 < k) (hl : 0 < l) (hb : b ∈ Ioo 0 (π / 2))
    (hδ : δ ∈ Ioo 0 b) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1 / 3) :
    arcPoint c ρ b δ k l u 0 < arcPoint c ρ b δ k l v 0 := by
  have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu, by linarith⟩
  have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1 : cos (b - δ * ramp u) < cos (b - δ * ramp v) :=
    cos_lt_cos_of_nonneg_of_le_pi_div_two (angle_mem hδ hv').1.le
      ((angle_mem hδ hu').2.trans hb.2.le)
      (by linarith [mul_lt_mul_of_pos_left (ramp_lt_ramp hu huv hv'.2) hδ.1])
  have h2 := monotoneOn_bump hk hl ⟨hu, huv.le.trans hv⟩ ⟨hu.trans huv.le, hv⟩ huv.le
  have h3 : 0 < cos b := cos_pos_of_mem_Ioo ⟨by linarith [hb.1, pi_pos], hb.2⟩
  have h4 := mul_le_mul_of_nonneg_right h2 h3.le
  have h5 := mul_lt_mul_of_pos_left h1 hρ
  simp only [arcPoint, PiLp.toLp_apply, Matrix.cons_val_zero]
  linarith

/-- Further on the arc the abscissa stays away from that of the first end. -/
private theorem le_arcPoint_zero (hρ : 0 < ρ) (hk : 0 < k) (hl : 0 < l) (hb : b ∈ Ioo 0 (π / 2))
    (hδ : δ ∈ Ioo 0 b) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc u 1) :
    c 0 + ρ * cos (b - δ * ramp u) ≤ arcPoint c ρ b δ k l v 0 := by
  have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hu.1.trans hv.1, hv.2⟩
  have hr : ramp u ≤ ramp v := by
    rcases hv.1.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (ramp_lt_ramp hu.1 h hv.2).le
  have h1 : cos (b - δ * ramp u) ≤ cos (b - δ * ramp v) :=
    cos_le_cos_of_nonneg_of_le_pi (angle_mem hδ hv').1.le
      ((angle_mem hδ hu).2.trans (by linarith [hb.2, pi_pos]))
      (by linarith [mul_le_mul_of_nonneg_left hr hδ.1.le])
  have h3 : 0 < cos b := cos_pos_of_mem_Ioo ⟨by linarith [hb.1, pi_pos], hb.2⟩
  have h4 : 0 ≤ bump k l v * cos b := mul_nonneg (bump_nonneg hk hl hv') h3.le
  have h5 := mul_le_mul_of_nonneg_left h1 hρ.le
  simp only [arcPoint, PiLp.toLp_apply, Matrix.cons_val_zero]
  linarith

/-- The components of the velocity along the radius of the first end and across it. -/
private theorem planeComplex_arcVelocity (u : ℝ) :
    planeComplex (arcVelocity ρ b δ k l u) = Circle.exp (b - π / 2) *
      Complex.mk (6 * ρ * δ * (u * (1 - u)) * cos (δ * ramp u))
        (bumpRate k l u - 6 * ρ * δ * (u * (1 - u)) * sin (δ * ramp u)) := by
  have e1 : sin (b - δ * ramp u) = sin b * cos (δ * ramp u) - cos b * sin (δ * ramp u) :=
    sin_sub _ _
  have e2 : cos (b - δ * ramp u) = cos b * cos (δ * ramp u) + sin b * sin (δ * ramp u) :=
    cos_sub _ _
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    cos_sub_pi_div_two, sin_sub_pi_div_two, Complex.orthonormalBasisOneI_repr_symm_apply]
  simp only [arcVelocity, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, e1, e2]
  generalize sin (δ * ramp u) = S, cos (δ * ramp u) = C, sin b = s, cos b = a
  apply Complex.ext
  · simp
    ring
  · simp
    ring

/-- The velocity of the arc has an angle that falls by half a turn. -/
private theorem exists_isAngleOn_arcVelocity (hρ : 0 < ρ) (hk : 0 < k) (hl : 0 < l)
    (hb : b ∈ Ioo 0 (π / 2)) (hδ : δ ∈ Ioo 0 b) :
    (∀ u ∈ Icc (0 : ℝ) 1, arcVelocity ρ b δ k l u ≠ 0) ∧
      ∃ ψ : ℝ → ℝ, IsAngleOn ψ (arcVelocity ρ b δ k l) (Icc 0 1) ∧ ψ 1 - ψ 0 = -π := by
  let z : ℝ → ℂ := fun u => Complex.mk (6 * ρ * δ * (u * (1 - u)) * cos (δ * ramp u))
    (bumpRate k l u - 6 * ρ * δ * (u * (1 - u)) * sin (δ * ramp u))
  have hz : ∀ u ∈ Icc (0 : ℝ) 1, z u ∈ Complex.slitPlane := fun u hu => by
    rcases hu.1.eq_or_lt with rfl | h0
    · exact Or.inr (by simp [z, bumpRate, hk.ne'])
    rcases hu.2.eq_or_lt with rfl | h1
    · refine Or.inr ?_
      norm_num [z, bumpRate, hl.ne']
    · refine Or.inl (mul_pos (by have := hδ.1; have := sub_pos.2 h1; positivity) ?_)
      have h := angle_mem hδ hu
      have h' := ramp_mem hu
      exact cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos, hδ.1, h'.1], by linarith [h.1, hb.2]⟩
  have hzc : Continuous z := by
    have e : z = fun u => ((6 * ρ * δ * (u * (1 - u)) * cos (δ * ramp u) : ℝ) : ℂ) +
        ((bumpRate k l u - 6 * ρ * δ * (u * (1 - u)) * sin (δ * ramp u) : ℝ) : ℂ) * Complex.I :=
      funext fun u => Complex.mk_eq_add_mul_I _ _
    rw [e]
    unfold ramp bumpRate
    fun_prop
  refine ⟨fun u hu h => ?_, fun u => b - π / 2 + (z u).arg, ⟨?_, fun u hu => ?_⟩, ?_⟩
  · have e := planeComplex_arcVelocity (ρ := ρ) (b := b) (δ := δ) (k := k) (l := l) u
    rw [h, map_zero, eq_comm, mul_eq_zero] at e
    exact Complex.slitPlane_ne_zero (hz u hu) (e.resolve_left (Circle.coe_ne_zero _))
  · exact continuousOn_const.add fun u hu =>
      ((Complex.continuousAt_arg (hz u hu)).comp hzc.continuousAt).continuousWithinAt
  · have e : planeComplex (arcVelocity ρ b δ k l u) = Circle.exp (b - π / 2) * z u :=
      planeComplex_arcVelocity u
    have hn : ‖planeComplex (arcVelocity ρ b δ k l u)‖ = ‖z u‖ := by
      rw [e, norm_mul, Circle.norm_coe, one_mul]
    rw [eq_norm_smul_iff, hn, e, Circle.exp_add, Circle.coe_mul, mul_left_comm,
      Circle.coe_exp (z u).arg, Complex.norm_mul_exp_arg_mul_I]
  · have h0 : (z 0).arg = π / 2 := by
      have : z 0 = (k : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [z, bumpRate]
      rw [this, Complex.arg_real_mul _ hk, Complex.arg_I]
    have h1 : (z 1).arg = -(π / 2) := by
      have : z 1 = (l : ℂ) * -Complex.I := by
        apply Complex.ext <;> norm_num [z, bumpRate]
      rw [this, Complex.arg_real_mul _ hl, Complex.arg_neg_I]
    simp only [h0, h1]
    ring

/-- A vertical line just to the right of the first end meets the arc once, above a point that lies
outside the disc. -/
private theorem exists_level (hρ : 0 < ρ) (hk : 0 < k) (hl : 0 < l) (hb : b ∈ Ioo 0 (π / 2))
    (hδ : δ ∈ Ioo 0 b) : ∃ (τ : ℝ) (F : EuclideanSpace ℝ (Fin 2)), F ∉ Metric.closedBall c ρ ∧
      c 1 < F 1 ∧ circlePoint c ρ b 0 < F 0 ∧ τ ∈ Ioo (0 : ℝ) 1 ∧
      arcPoint c ρ b δ k l τ 0 = F 0 ∧ F 1 < arcPoint c ρ b δ k l τ 1 ∧
      0 < arcVelocity ρ b δ k l τ 0 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, arcPoint c ρ b δ k l u 0 = F 0 → u = τ := by
  have hcos : 0 < cos b := cos_pos_of_mem_Ioo ⟨by linarith [hb.1, pi_pos], hb.2⟩
  have hsin : 0 < sin b := sin_pos_of_pos_of_lt_pi hb.1 (by linarith [hb.2, pi_pos])
  have h0 : arcPoint c ρ b δ k l 0 0 = circlePoint c ρ b 0 := by
    simp [arcPoint, ramp, bump, circlePoint]
  have hthird : (1 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlt : arcPoint c ρ b δ k l 0 0 < c 0 + ρ * cos (b - δ * ramp (1 / 3)) := by
    have h1 : cos b < cos (b - δ * ramp (1 / 3)) :=
      cos_lt_cos_of_nonneg_of_le_pi_div_two (angle_mem hδ hthird).1.le hb.2.le
        (by have := hδ.1; norm_num [ramp]; linarith)
    have h2 := mul_lt_mul_of_pos_left h1 hρ
    rw [h0]
    simp only [circlePoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    linarith
  have hc : ContinuousAt (fun u => arcPoint c ρ b δ k l u 0) 0 :=
    (Knot.hasDerivAt_euclidean_iff.1 (hasDerivAt_arcPoint 0) 0).continuousAt
  obtain ⟨τ, hτ, hτ0⟩ := (((hc.tendsto.eventually_lt_const hlt).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3))).exists
  have hτ1 : τ ∈ Ioo (0 : ℝ) 1 := ⟨hτ0.1, by linarith [hτ0.2]⟩
  have hθ := angle_mem hδ (Ioo_subset_Icc_self hτ1)
  have hsθ : 0 < sin (b - δ * ramp τ) :=
    sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, hb.2, pi_pos])
  have hτ2 : 0 < τ * (1 - τ) := mul_pos hτ1.1 (sub_pos.2 hτ1.2)
  have hup : c 1 < arcPoint c ρ b δ k l τ 1 := by
    have h1 := mul_pos hρ hsθ
    have h2 := mul_pos (bump_pos hk hl hτ1) hsin
    simp only [arcPoint, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  have hF : Tendsto
      (fun η : ℝ => arcPoint c ρ b δ k l τ + η • (!₂[0, -1] : EuclideanSpace ℝ (Fin 2)))
      (𝓝[>] 0) (𝓝 (arcPoint c ρ b δ k l τ)) := by
    have : Continuous fun η : ℝ =>
        arcPoint c ρ b δ k l τ + η • (!₂[0, -1] : EuclideanSpace ℝ (Fin 2)) := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [zero_smul, add_zero] at h
  have hF1 : Tendsto (fun η : ℝ => arcPoint c ρ b δ k l τ 1 - η) (𝓝[>] 0)
      (𝓝 (arcPoint c ρ b δ k l τ 1)) := by
    have h : Continuous fun η : ℝ => arcPoint c ρ b δ k l τ 1 - η := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨η, ⟨hη1, hη2⟩, hη⟩ := (((hF.eventually (Metric.isClosed_closedBall.isOpen_compl.mem_nhds
    (arcPoint_notMem hρ hk hl hb hδ hτ1))).and (hF1.eventually_const_lt hup)).and
    self_mem_nhdsWithin).exists
  have e0 : (arcPoint c ρ b δ k l τ + η • (!₂[0, -1] : EuclideanSpace ℝ (Fin 2))) 0 =
      arcPoint c ρ b δ k l τ 0 := by simp
  have e1 : (arcPoint c ρ b δ k l τ + η • (!₂[0, -1] : EuclideanSpace ℝ (Fin 2))) 1 =
      arcPoint c ρ b δ k l τ 1 - η := by simp; ring
  refine ⟨τ, arcPoint c ρ b δ k l τ + η • !₂[0, -1], hη1, by rwa [e1], ?_, hτ1, e0.symm, ?_, ?_,
    fun u hu h => ?_⟩
  · rw [e0, ← h0]
    exact arcPoint_zero_lt hρ hk hl hb hδ le_rfl hτ0.1 hτ0.2.le
  · rw [e1]
    exact sub_lt_self _ hη
  · have h1 := mul_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 6) hρ) hδ.1) hτ2) hsθ
    have h2 := mul_pos (bumpRate_pos hk hl hτ0) hcos
    simp only [arcVelocity, PiLp.toLp_apply, Matrix.cons_val_zero]
    linarith
  · rw [e0] at h
    rcases le_total u (1 / 3) with hu' | hu'
    · by_contra hne
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact (arcPoint_zero_lt hρ hk hl hb hδ hu.1 h' hτ0.2.le).ne h
      · exact (arcPoint_zero_lt hρ hk hl hb hδ hτ0.1.le h' hu').ne h.symm
    · exact absurd (h ▸ le_arcPoint_zero hρ hk hl hb hδ hthird ⟨hu', hu.2⟩) hτ.not_ge

/-- **Closing up.**  A path from the angle `b - δ` to the angle `b` of a circle, which enters and
leaves the disc along the radius of the angle `b`, is closed by a simple arc outside the disc. -/
theorem exists_closedUp {r₀ r₁ : ℝ} (hρ : 0 < ρ) (hb : b ∈ Ioo 0 (π / 2)) (hδ : δ ∈ Ioo 0 b)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) {X V : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hX : ContinuousOn X (Icc 0 1)) (hV : ContinuousOn V (Icc 0 1))
    (hXV : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt X (V t) t) (hX0 : X 0 = circlePoint c ρ (b - δ))
    (hX1 : X 1 = circlePoint c ρ b) (hV0 : V 0 = r₀ • (c - X 1)) (hV1 : V 1 = -(r₁ • (c - X 1))) :
    Nonempty (ClosedUp c ρ X V) := by
  have hL : 0 < 2 * π - 1 := by linarith [two_le_pi]
  let k := (2 * π - 1) * r₁ * ρ
  let l := (2 * π - 1) * r₀ * ρ
  have hk : 0 < k := mul_pos (mul_pos hL hr₁) hρ
  have hl : 0 < l := mul_pos (mul_pos hL hr₀) hρ
  let g : ℝ → ℝ := fun t => (t - 1) / (2 * π - 1)
  have hg1 : g 1 = 0 := by simp [g]
  have hg2 : g (2 * π) = 1 := div_self hL.ne'
  have hgd : ∀ t, HasDerivAt g (2 * π - 1)⁻¹ t := fun t =>
    (((hasDerivAt_id t).sub_const 1).div_const (2 * π - 1)).congr_deriv (by simp)
  have hgi : ∀ u, g (1 + (2 * π - 1) * u) = u := fun u => by simp [g, hL.ne']
  have hgj : ∀ t, 1 + (2 * π - 1) * g t = t := fun t => by simp only [g]; field_simp; ring
  have hgm : StrictMono g := fun s t h => div_lt_div_of_pos_right (sub_lt_sub_right h 1) hL
  have hgI : ∀ t ∈ Icc 1 (2 * π), g t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨hg1 ▸ hgm.monotone ht.1, hg2 ▸ hgm.monotone ht.2⟩
  have hYd : ∀ t, HasDerivAt (fun t => arcPoint c ρ b δ k l (g t))
      ((2 * π - 1)⁻¹ • arcVelocity ρ b δ k l (g t)) t := fun t =>
    (hasDerivAt_arcPoint (g t)).scomp t (hgd t)
  have hWc : Continuous fun t => arcVelocity ρ b δ k l (g t) :=
    continuous_arcVelocity.comp (continuous_iff_continuousAt.2 fun t => (hgd t).continuousAt)
  have hW : Continuous fun t => (2 * π - 1)⁻¹ • arcVelocity ρ b δ k l (g t) := by fun_prop
  have hX1' : c - X 1 = -(ρ • !₂[cos b, sin b]) := by rw [hX1, circlePoint]; abel
  have hkr : (2 * π - 1)⁻¹ * k = r₁ * ρ := by simp only [k]; field_simp
  have hlr : (2 * π - 1)⁻¹ * l = r₀ * ρ := by simp only [l]; field_simp
  obtain ⟨pos, vel, hd, hvel, hper, h1, h2⟩ := exists_periodic_of_arcs one_pos
    (by linarith : 1 < 2 * π) hX hV hXV
    (fun t _ => (hYd t).continuousAt.continuousWithinAt) hW.continuousOn (fun t _ => hYd t)
    (show X 1 = arcPoint c ρ b δ k l (g 1) by
      rw [hg1, hX1]
      ext i
      fin_cases i <;> simp [arcPoint, ramp, bump, circlePoint])
    (show V 1 = (2 * π - 1)⁻¹ • arcVelocity ρ b δ k l (g 1) by
      rw [hg1, hV1, hX1', smul_neg, neg_neg, smul_smul, ← hkr]
      ext i
      fin_cases i <;> simp [arcVelocity, bumpRate] <;> ring)
    (show arcPoint c ρ b δ k l (g (2 * π)) = X 0 by
      rw [hg2, hX0]
      ext i
      fin_cases i <;> norm_num [arcPoint, ramp, bump, circlePoint])
    (show (2 * π - 1)⁻¹ • arcVelocity ρ b δ k l (g (2 * π)) = V 0 by
      rw [hg2, hV0, hX1', smul_neg, smul_smul, ← hlr]
      ext i
      fin_cases i <;> norm_num [arcVelocity, bumpRate] <;> ring)
  obtain ⟨τ, F, hF, hF1, hF0, hτ, hτ0, hτ1, hτv, hτu⟩ := exists_level (c := c) hρ hk hl hb hδ
  obtain ⟨hne, ψ, hψ, hψd⟩ := exists_isAngleOn_arcVelocity hρ hk hl hb hδ
  have hτm : 1 + (2 * π - 1) * τ ∈ Ioo 1 (2 * π) :=
    ⟨by linarith [mul_pos hL hτ.1], by linarith [mul_lt_mul_of_pos_left hτ.2 hL]⟩
  have hp : ∀ t ∈ Icc 1 (2 * π), pos t = arcPoint c ρ b δ k l (g t) := fun t ht => (h2 t ht).1
  have hv : ∀ t ∈ Icc 1 (2 * π), vel t = (2 * π - 1)⁻¹ • arcVelocity ρ b δ k l (g t) :=
    fun t ht => (h2 t ht).2
  have hτm' := Ioo_subset_Icc_self hτm
  exact ⟨{
    pos := pos
    vel := vel
    foot := F
    top := 1 + (2 * π - 1) * τ
    hasDerivAt := hd
    continuous_vel := hvel
    periodic := hper
    eq_arc := h1
    injOn := fun s hs t ht h => by
      rw [hp s hs, hp t ht] at h
      exact hgm.injective (injOn_arcPoint hρ hb hδ (hgI s hs) (hgI t ht) h)
    notMem_disc := fun t ht => by
      rw [hp t (Ioo_subset_Icc_self ht)]
      exact arcPoint_notMem hρ hk hl hb hδ ⟨hg1 ▸ hgm ht.1, hg2 ▸ hgm ht.2⟩
    vel_ne_zero := fun t ht => by
      rw [hv t ht]
      exact smul_ne_zero (inv_ne_zero hL.ne') (hne _ (hgI t ht))
    le_fst := fun t ht => by
      rw [hp t ht, hX1]
      refine le_trans (le_of_eq ?_) (le_arcPoint_zero hρ hk hl hb hδ (left_mem_Icc.2 zero_le_one)
        (hgI t ht))
      simp [circlePoint, ramp]
    foot_notMem_disc := hF
    lt_foot_snd := hF1
    lt_foot_fst := hX1 ▸ hF0
    top_mem := hτm
    top_fst := by rw [hp _ hτm', hgi, hτ0]
    lt_top := by rwa [hp _ hτm', hgi]
    vel_top := by
      rw [hv _ hτm', hgi]
      exact mul_pos (inv_pos.2 hL) hτv
    eq_top := fun t ht h => by
      rw [hp t ht] at h
      rw [← hτu _ (hgI t ht) h, hgj]
    exists_angle := by
      refine ⟨fun t => ψ (g t), ⟨?_, fun t ht => ?_⟩, ?_⟩
      · exact hψ.1.comp (fun t _ => (hgd t).continuousAt.continuousWithinAt) hgI
      · rw [hv t ht, norm_smul, norm_inv, norm_of_nonneg hL.le, mul_smul]
        exact congrArg ((2 * π - 1)⁻¹ • ·) (hψ.2 _ (hgI t ht))
      · simp only [hg1, hg2, hψd] }⟩

end FurtherTheory.GoldmanTuraev

end
