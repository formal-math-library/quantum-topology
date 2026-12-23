/-
A diffeomorphism of space which bends the axis of the unit ball around its centre.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.RibbonGraph.MovingPoints
import Canon.RibbonGraph.InManifold
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Bending the axis of the ball

The unit ball has a band along its `z`-axis, with a coupon around the centre.  A diffeomorphism of
space, fixed near the unit sphere and outside, moves the coupon and the part of the band above it
around the origin: the coupon then lies on the southern half of the axis, and the band turns around
the origin, on the side of positive `x`, to the northern half.

## Main definitions

* `FurtherNotions.SurfaceGluing.columnRadius`: the distance from the origin as a function of the height
  in a column.
* `FurtherNotions.SurfaceGluing.bent`: the new place of a point near the axis.

## Main results

* `FurtherNotions.SurfaceGluing.exists_bending`: the diffeomorphism.
-/

open RibbonGraphB Set Filter
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherNotions.SurfaceGluing

/-- The distance from the origin of the points of height `t` in a column of the ball. -/
def columnRadius (t : ℝ) : ℝ :=
  (5 + 4 * t) / 32

/-! ### The bent axis -/

/-- The height in the column of the new place of the point `z` of the axis. -/
def armHeight (z : ℝ) : ℝ :=
  7 / 32 + (z - 1 / 2) ^ 2 / 2

/-- Its distance from the origin. -/
def armRadius (z : ℝ) : ℝ :=
  columnRadius (armHeight z)

/-- Its angle with the southern half of the axis. -/
def armAngle (z : ℝ) : ℝ :=
  π * smoothStep (3 / 8) (5 / 8) z

theorem armRadius_eq (z : ℝ) : armRadius z = 47 / 256 + (z - 1 / 2) ^ 2 / 16 := by
  unfold armRadius columnRadius armHeight
  ring

theorem armRadius_pos (z : ℝ) : 0 < armRadius z := by
  rw [armRadius_eq]
  positivity

theorem hasDerivAt_armRadius (z : ℝ) : HasDerivAt armRadius ((z - 1 / 2) / 8) z := by
  have h := (((hasDerivAt_id z).sub_const (1 / 2)).pow 2).div_const 16
  refine ((h.const_add (47 / 256)).congr_of_eventuallyEq
    (Eventually.of_forall armRadius_eq)).congr_deriv ?_
  simp
  ring

theorem armRadius_le {z : ℝ} (hz : z ∈ Icc (-(9 / 10) : ℝ) (9 / 10)) : armRadius z ≤ 2 / 5 := by
  rw [armRadius_eq]
  nlinarith [hz.1, hz.2]

theorem armAngle_of_le {z : ℝ} (hz : z ≤ 3 / 8) : armAngle z = 0 := by
  rw [armAngle, smoothStep_of_le (by norm_num) hz, mul_zero]

theorem armAngle_of_ge {z : ℝ} (hz : 5 / 8 ≤ z) : armAngle z = π := by
  rw [armAngle, smoothStep_of_ge (by norm_num) hz, mul_one]

/-- The turn is half done at `1 / 2`. -/
theorem armAngle_half : armAngle (1 / 2) = π / 2 := by
  have h := smoothStep_midpoint (a := 3 / 8) (b := 5 / 8) (by norm_num)
  norm_num at h
  rw [armAngle, h]
  ring

theorem monotone_armAngle : Monotone armAngle := fun _ _ h =>
  mul_le_mul_of_nonneg_left (monotone_smoothStep (by norm_num) h) Real.pi_pos.le

theorem armAngle_mem (z : ℝ) : armAngle z ∈ Icc 0 π :=
  ⟨mul_nonneg Real.pi_pos.le (smoothStep_nonneg _ _ _),
    mul_le_of_le_one_right Real.pi_pos.le (smoothStep_le_one _ _ _)⟩

/-- Before half of the turn the point is below the origin, after it above. -/
theorem half_sub_mul_cos_pos {z : ℝ} (hz : z ≠ 1 / 2) :
    0 < (1 / 2 - z) * Real.cos (armAngle z) := by
  have hπ := Real.pi_pos
  have hmono := strictMonoOn_smoothStep (a := 3 / 8) (b := 5 / 8) (by norm_num)
  have hmid : smoothStep (3 / 8) (5 / 8) (1 / 2) = 1 / 2 := by
    have h := smoothStep_midpoint (a := 3 / 8) (b := 5 / 8) (by norm_num)
    norm_num at h ⊢
    exact h
  rcases lt_or_gt_of_ne hz with h | h
  · refine mul_pos (by linarith) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    · linarith [(armAngle_mem z).1]
    · have h1 : smoothStep (3 / 8) (5 / 8) z < 1 / 2 := by
        rcases le_or_gt z (3 / 8) with h' | h'
        · rw [smoothStep_of_le (by norm_num) h']
          norm_num
        · rw [← hmid]
          exact hmono ⟨h'.le, by linarith⟩ ⟨by norm_num, by norm_num⟩ h
      rw [armAngle]
      nlinarith
  · refine mul_pos_of_neg_of_neg (by linarith) (Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_)
    · have h1 : 1 / 2 < smoothStep (3 / 8) (5 / 8) z := by
        rcases le_or_gt (5 / 8) z with h' | h'
        · rw [smoothStep_of_ge (by norm_num) h']
          norm_num
        · rw [← hmid]
          exact hmono ⟨by norm_num, by norm_num⟩ ⟨by linarith, h'.le⟩ h
      rw [armAngle]
      nlinarith
    · linarith [(armAngle_mem z).2]

theorem contDiff_armRadius : ContDiff ℝ ∞ armRadius := by
  rw [funext armRadius_eq]
  fun_prop

theorem contDiff_armAngle : ContDiff ℝ ∞ armAngle :=
  contDiff_const.mul (contDiff_smoothStep _ _)

/-- The bent axis rises throughout. -/
theorem exists_hasDerivAt_rise (z : ℝ) :
    ∃ m > 0, HasDerivAt (fun z => -(armRadius z * Real.cos (armAngle z))) m z := by
  have hπ := Real.pi_pos
  have hr := armRadius_pos z
  have ht : HasDerivAt armAngle (π * deriv (smoothStep (3 / 8) (5 / 8)) z) z :=
    ((contDiff_smoothStep _ _).differentiable (by simp) z).hasDerivAt.const_mul π
  refine ⟨_, ?_, ((hasDerivAt_armRadius z).mul ht.cos).neg⟩
  have h0 := deriv_smoothStep_nonneg (a := 3 / 8) (b := 5 / 8) (by norm_num) z
  have hsin := Real.sin_nonneg_of_mem_Icc (armAngle_mem z)
  rw [show -((z - 1 / 2) / 8 * Real.cos (armAngle z) +
      armRadius z * (-Real.sin (armAngle z) * (π * deriv (smoothStep (3 / 8) (5 / 8)) z))) =
      (1 / 2 - z) * Real.cos (armAngle z) / 8 +
        armRadius z * (π * (Real.sin (armAngle z) * deriv (smoothStep (3 / 8) (5 / 8)) z)) by ring]
  by_cases hz : z = 1 / 2
  · subst hz
    have h1 := deriv_smoothStep_pos (a := 3 / 8) (b := 5 / 8) (t := 1 / 2) (by norm_num)
      ⟨by norm_num, by norm_num⟩
    rw [armAngle_half]
    simp only [Real.sin_pi_div_two, Real.cos_pi_div_two]
    positivity
  · have h1 := half_sub_mul_cos_pos hz
    positivity

/-! ### The motion -/

/-- The part of the axis which moves all the way. -/
def hold (z : ℝ) : ℝ :=
  smoothStep (-(9 / 10)) (-(2 / 5)) z * (1 - smoothStep (3 / 4) (9 / 10) z)

theorem hold_of_mem {z : ℝ} (hz : z ∈ Icc (-(2 / 5) : ℝ) (3 / 4)) : hold z = 1 := by
  rw [hold, smoothStep_of_ge (by norm_num) hz.1, smoothStep_of_le (by norm_num) hz.2]
  norm_num

theorem hold_of_le_abs {z : ℝ} (hz : 9 / 10 ≤ |z|) : hold z = 0 := by
  rcases le_abs.1 hz with h | h
  · rw [hold, smoothStep_of_ge (a := 3 / 4) (by norm_num) h, sub_self, mul_zero]
  · rw [hold, smoothStep_of_le (a := -(9 / 10)) (by norm_num) (by linarith), zero_mul]

theorem hold_mem (z : ℝ) : hold z ∈ Icc (0 : ℝ) 1 := by
  have h1 := smoothStep_nonneg (-(9 / 10)) (-(2 / 5)) z
  have h2 := smoothStep_le_one (-(9 / 10)) (-(2 / 5)) z
  have h3 := smoothStep_nonneg (3 / 4) (9 / 10) z
  have h4 := smoothStep_le_one (3 / 4) (9 / 10) z
  exact ⟨mul_nonneg h1 (by linarith), mul_le_one₀ h2 (by linarith) (by linarith)⟩

theorem contDiff_hold : ContDiff ℝ ∞ hold :=
  (contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _))

/-- The new place of a point near the axis. -/
def bent (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (armRadius p.2.2 * (Real.sin (armAngle p.2.2) + Real.sin (π * p.1)), p.2.1,
    armRadius p.2.2 * (1 - Real.cos (π * p.1) - Real.cos (armAngle p.2.2)))

/-- The motion, at time `s`. -/
def bend (s : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  p + (s * hold p.2.2) • (bent p - p)

theorem contDiff_bent : ContDiff ℝ ∞ bent := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => armRadius p.2.2 :=
    contDiff_armRadius.comp contDiff_snd.snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => armAngle p.2.2 :=
    contDiff_armAngle.comp contDiff_snd.snd
  unfold bent
  fun_prop

theorem contDiff_bend : ContDiff ℝ ∞ (Function.uncurry bend) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => hold q.2.2.2 :=
    contDiff_hold.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => bent q.2 := contDiff_bent.comp contDiff_snd
  exact contDiff_snd.add ((contDiff_fst.mul h1).smul (h2.sub contDiff_snd))

/-- The height of a point of the axis increases with the point at all times. -/
theorem exists_hasDerivAt_height {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    ∃ m > 0, HasDerivAt (fun z => (bend s (0, 0, z)).2.2) m z := by
  obtain ⟨m, hm, hd⟩ := exists_hasDerivAt_rise z
  set A := smoothStep (-(9 / 10)) (-(2 / 5))
  set B := smoothStep (3 / 4) (9 / 10)
  set P := -(armRadius z * Real.cos (armAngle z)) with hP
  have hA : HasDerivAt A (deriv A z) z :=
    ((contDiff_smoothStep _ _).differentiable (by simp) z).hasDerivAt
  have hB : HasDerivAt B (deriv B z) z :=
    ((contDiff_smoothStep _ _).differentiable (by simp) z).hasDerivAt
  have hA0 : 0 ≤ deriv A z * (P - z) := by
    rcases lt_or_ge z (-(9 / 10)) with h | h
    · rw [deriv_smoothStep_of_lt (by norm_num) h, zero_mul]
    · rcases lt_or_ge (-(2 / 5)) z with h' | h'
      · rw [deriv_smoothStep_of_gt (by norm_num) h', zero_mul]
      · refine mul_nonneg (deriv_smoothStep_nonneg (by norm_num) _) ?_
        have := armRadius_le (z := z) ⟨h, by linarith⟩
        rw [hP, armAngle_of_le (by linarith), Real.cos_zero]
        linarith
  have hB0 : 0 ≤ deriv B z * (z - P) := by
    rcases lt_or_ge z (3 / 4) with h | h
    · rw [deriv_smoothStep_of_lt (by norm_num) h, zero_mul]
    · rcases lt_or_ge (9 / 10) z with h' | h'
      · rw [deriv_smoothStep_of_gt (by norm_num) h', zero_mul]
      · refine mul_nonneg (deriv_smoothStep_nonneg (by norm_num) _) ?_
        have := armRadius_le (z := z) ⟨by linarith, h'⟩
        rw [hP, armAngle_of_ge (by linarith), Real.cos_pi]
        linarith
  have h := (hasDerivAt_id z).add (((hA.mul (hB.const_sub 1)).const_mul s).mul
    (hd.sub (hasDerivAt_id z)))
  refine ⟨_, ?_, (h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_))⟩
  · have h1 := hold_mem z
    have h2 : A z * (1 - B z) = hold z := rfl
    have h3 : s * hold z ≤ 1 := mul_le_one₀ hs.2 h1.1 h1.2
    have h4 : 0 ≤ 1 - B z := by linarith [smoothStep_le_one (3 / 4) (9 / 10) z]
    have h5 : 0 ≤ A z := smoothStep_nonneg _ _ _
    have h6 : 0 < (1 - s * hold z) + s * hold z * m := by
      rcases eq_or_lt_of_le (mul_nonneg hs.1 h1.1) with h | h
      · rw [← h]
        norm_num
      · have := mul_pos h hm
        linarith
    have h7 : 0 ≤ s * ((1 - B z) * (deriv A z * (P - z)) + A z * (deriv B z * (z - P))) :=
      mul_nonneg hs.1 (add_nonneg (mul_nonneg h4 hA0) (mul_nonneg h5 hB0))
    refine (add_pos_of_pos_of_nonneg h6 h7).trans_eq ?_
    simp only [Pi.sub_apply, Pi.mul_apply, id, ← h2, hP]
    ring
  · simp [bend, bent, hold, A, B]

/-! ### The differential -/

theorem bend_apply (s x y z : ℝ) : bend s (x, y, z) =
    (x + s * hold z * (armRadius z * (Real.sin (armAngle z) + Real.sin (π * x)) - x), y,
      z + s * hold z *
        (armRadius z * (1 - Real.cos (π * x) - Real.cos (armAngle z)) - z)) := by
  simp [bend, bent]

/-- On the coupon the motion has a simple form. -/
theorem bend_coupon (s x : ℝ) {z : ℝ} (hz : z ∈ Icc (-(2 / 5) : ℝ) (3 / 8)) : bend s (x, 0, z) =
    ((1 - s) * x + s * (armRadius z * Real.sin (π * x)), 0,
      (1 - s) * z - s * (armRadius z * Real.cos (π * x))) := by
  rw [bend_apply, hold_of_mem ⟨hz.1, hz.2.trans (by norm_num)⟩, armAngle_of_le hz.2, Real.sin_zero,
    Real.cos_zero]
  refine Prod.ext ?_ (Prod.ext rfl ?_) <;> ring_nf

theorem differentiable_bend (s : ℝ) : Differentiable ℝ (bend s) :=
  (contDiff_bend.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

theorem fderiv_bend_fst (s x y z : ℝ) : fderiv ℝ (bend s) (x, y, z) (1, 0, 0) =
    (1 + s * hold z * (armRadius z * (Real.cos (π * x) * π) - 1), 0,
      s * hold z * (armRadius z * (Real.sin (π * x) * π))) := by
  have hl : HasDerivAt (fun u : ℝ => ((u, y, z) : ℝ × ℝ × ℝ)) (1, 0, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x _)
  have h := HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => ((u, y, z) : ℝ × ℝ × ℝ)) x
    (differentiable_bend s (x, y, z)).hasFDerivAt hl
  have hp : HasDerivAt (fun u : ℝ => π * u) π x := by
    simpa using (hasDerivAt_id x).const_mul π
  have h1 : HasDerivAt (fun u => bend s (u, y, z))
      (1 + s * hold z * (armRadius z * (Real.cos (π * x) * π) - 1), 0,
        s * hold z * (armRadius z * (Real.sin (π * x) * π))) x := by
    have e1 := (hasDerivAt_id x).add (((((hp.sin).const_add (Real.sin (armAngle z))).const_mul
      (armRadius z)).sub (hasDerivAt_id x)).const_mul (s * hold z))
    have e2 := ((((((hp.cos).const_sub 1).sub_const (Real.cos (armAngle z))).const_mul
      (armRadius z)).sub_const z).const_mul (s * hold z)).const_add z
    refine ((e1.prodMk ((hasDerivAt_const x y).prodMk e2)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => bend_apply s u y z)).congr_deriv ?_
    simp
  exact h.unique h1

theorem fderiv_bend_snd (s x y z : ℝ) :
    fderiv ℝ (bend s) (x, y, z) (0, 1, 0) = (0, 1, 0) := by
  have hl : HasDerivAt (fun u : ℝ => ((x, u, z) : ℝ × ℝ × ℝ)) (0, 1, 0) y :=
    (hasDerivAt_const y _).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y _))
  have h := HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => ((x, u, z) : ℝ × ℝ × ℝ)) y
    (differentiable_bend s (x, y, z)).hasFDerivAt hl
  exact h.unique (((hasDerivAt_const y _).prodMk ((hasDerivAt_id y).prodMk
    (hasDerivAt_const y _))).congr_of_eventuallyEq
      (Eventually.of_forall fun u => bend_apply s x u z))

/-- A linear map of space which keeps the middle coordinate is bijective if the determinant of the
other two is positive. -/
theorem bijective_of_det_pos {L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ} (h2 : L (0, 1, 0) = (0, 1, 0))
    (h1 : (L (1, 0, 0)).2.1 = 0) (h3 : (L (0, 0, 1)).2.1 = 0)
    (hdet : 0 < (L (1, 0, 0)).1 * (L (0, 0, 1)).2.2 - (L (1, 0, 0)).2.2 * (L (0, 0, 1)).1) :
    Function.Bijective L := by
  have hi : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
    have hv' : v = v.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + v.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        v.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hv', map_add, map_add, map_smul, map_smul, map_smul, h2] at hv
    have e1 := congrArg (fun p : ℝ × ℝ × ℝ => p.1) hv
    have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hv
    have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hv
    simp [h1, h3] at e1 e2 e3
    have k1 : v.1 * ((L (1, 0, 0)).1 * (L (0, 0, 1)).2.2 -
        (L (1, 0, 0)).2.2 * (L (0, 0, 1)).1) = 0 := by
      linear_combination (L (0, 0, 1)).2.2 * e1 - (L (0, 0, 1)).1 * e3
    have k3 : v.2.2 * ((L (1, 0, 0)).1 * (L (0, 0, 1)).2.2 -
        (L (1, 0, 0)).2.2 * (L (0, 0, 1)).1) = 0 := by
      linear_combination (L (1, 0, 0)).1 * e3 - (L (1, 0, 0)).2.2 * e1
    exact Prod.ext ((mul_eq_zero.1 k1).resolve_right hdet.ne')
      (Prod.ext e2 ((mul_eq_zero.1 k3).resolve_right hdet.ne'))
  exact ⟨hi, LinearMap.surjective_of_injective (f := L.toLinearMap) hi⟩

theorem hasDerivAt_bend_axis (s x y z : ℝ) :
    HasDerivAt (fun u => bend s (x, y, u)) (fderiv ℝ (bend s) (x, y, z) (0, 0, 1)) z :=
  HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => ((x, y, u) : ℝ × ℝ × ℝ)) z
    (differentiable_bend s (x, y, z)).hasFDerivAt
    ((hasDerivAt_const z x).prodMk ((hasDerivAt_const z y).prodMk (hasDerivAt_id z)))

theorem fderiv_bend_thd (s x y z : ℝ) : (fderiv ℝ (bend s) (x, y, z) (0, 0, 1)).2.1 = 0 :=
  (show HasDerivAt (fun u => (bend s (x, y, u)).2.1) _ z from
    (hasDerivAt_bend_axis s x y z).snd.fst).unique ((hasDerivAt_const z y).congr_of_eventuallyEq
      (Eventually.of_forall fun u => congrArg (fun p => p.2.1) (bend_apply s x y u)))

/-- On the axis the differential of the motion is bijective. -/
theorem bijective_fderiv_bend_axis {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    Function.Bijective (fderiv ℝ (bend s) (0, 0, z)) := by
  obtain ⟨m, hm, hd⟩ := exists_hasDerivAt_height hs z
  have h1 := hold_mem z
  have h3 : s * hold z ≤ 1 := mul_le_one₀ hs.2 h1.1 h1.2
  refine bijective_of_det_pos (fderiv_bend_snd s 0 0 z) (by rw [fderiv_bend_fst])
    (fderiv_bend_thd s 0 0 z) ?_
  rw [(show HasDerivAt (fun u => (bend s (0, 0, u)).2.2) _ z from
    (hasDerivAt_bend_axis s 0 0 z).snd.snd).unique hd, fderiv_bend_fst]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero]
  refine mul_pos ?_ hm
  have h4 : 0 < armRadius z * π := mul_pos (armRadius_pos z) Real.pi_pos
  rcases eq_or_lt_of_le (mul_nonneg hs.1 h1.1) with h | h
  · rw [← h]
    norm_num
  · have := mul_pos h h4
    nlinarith

theorem cos_coupon_pos {x : ℝ} (hx : |x| ≤ 1 / 32) : 0 < Real.cos (π * x) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

/-- On the coupon the differential of the motion is bijective. -/
theorem bijective_fderiv_bend_coupon {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x z : ℝ} (hx : |x| ≤ 1 / 32)
    (hz : |z| ≤ 1 / 4) : Function.Bijective (fderiv ℝ (bend s) (x, 0, z)) := by
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  have hr := armRadius_pos z
  have hc := cos_coupon_pos hx
  refine bijective_of_det_pos (fderiv_bend_snd s x 0 z) (by rw [fderiv_bend_fst])
    (fderiv_bend_thd s x 0 z) ?_
  have hd : HasDerivAt (fun u => bend s (x, 0, u))
      (s * ((z - 1 / 2) / 8 * Real.sin (π * x)), 0,
        (1 - s) - s * ((z - 1 / 2) / 8 * Real.cos (π * x))) z := by
    have e1 := (((hasDerivAt_armRadius z).mul_const (Real.sin (π * x))).const_mul s).const_add
      ((1 - s) * x)
    have e2 := ((hasDerivAt_id z).const_mul (1 - s)).sub
      (((hasDerivAt_armRadius z).mul_const (Real.cos (π * x))).const_mul s)
    refine
      ((e1.prodMk ((hasDerivAt_const z (0 : ℝ)).prodMk e2)).congr_of_eventuallyEq ?_).congr_deriv
      (by simp)
    filter_upwards [Icc_mem_nhds (show -(2 / 5) < z by linarith) (show z < 3 / 8 by linarith)]
      with u hu using bend_coupon s x hu
  rw [(hasDerivAt_bend_axis s x 0 z).unique hd, fderiv_bend_fst,
    hold_of_mem ⟨by linarith, by linarith⟩, mul_one]
  have key : (1 + s * (armRadius z * (Real.cos (π * x) * π) - 1)) *
      ((1 - s) - s * ((z - 1 / 2) / 8 * Real.cos (π * x))) -
      s * (armRadius z * (Real.sin (π * x) * π)) * (s * ((z - 1 / 2) / 8 * Real.sin (π * x))) =
      (1 - s) ^ 2 + (1 - s) * (s * (Real.cos (π * x) * (armRadius z * π + (1 / 2 - z) / 8))) +
        s ^ 2 * (armRadius z * (π * ((1 / 2 - z) / 8))) := by
    linear_combination s ^ 2 * armRadius z * π * ((1 / 2 - z) / 8) * Real.sin_sq_add_cos_sq (π * x)
  rw [key]
  have hz' : 0 < 1 / 2 - z := by linarith
  have h0 : 0 ≤ 1 - s := by linarith [hs.2]
  have h1 : 0 ≤ (1 - s) * (s * (Real.cos (π * x) * (armRadius z * π + (1 / 2 - z) / 8))) := by
    have := hs.1
    positivity
  rcases eq_or_lt_of_le hs.1 with h | h
  · rw [← h]
    norm_num
  · have := Real.pi_pos
    positivity

/-! ### Different points stay apart -/

theorem strictMono_height {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    StrictMono fun z => (bend s (0, 0, z)).2.2 :=
  strictMono_of_hasDerivAt_pos (fun z => (exists_hasDerivAt_height hs z).choose_spec.2)
    fun z => (exists_hasDerivAt_height hs z).choose_spec.1

theorem armRadius_lt {z z' : ℝ} (h : z < z') (hz' : z' ≤ 1 / 2) : armRadius z' < armRadius z := by
  rw [armRadius_eq, armRadius_eq]
  nlinarith

/-- The distance of a moved point of the coupon from the axis. -/
theorem abs_coupon {s r x : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 < r) (hx : |x| ≤ 1 / 32) :
    |(1 - s) * x + s * (r * Real.sin (π * x))| = (1 - s) * |x| + s * (r * Real.sin (π * |x|)) := by
  have hπ := Real.pi_pos
  have key : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 / 32 → 0 ≤ (1 - s) * x + s * (r * Real.sin (π * x)) :=
    fun {x} h0 h1 => by
      have h2 := Real.sin_nonneg_of_nonneg_of_le_pi (x := π * x) (by positivity) (by nlinarith)
      have h3 := hs.1
      have h4 : 0 ≤ 1 - s := by linarith [hs.2]
      positivity
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    exact abs_of_nonneg (key h hx)
  · rw [abs_of_nonpos h] at hx ⊢
    have h1 := key (neg_nonneg.2 h) hx
    have h2 : (1 - s) * x + s * (r * Real.sin (π * x)) =
        -((1 - s) * -x + s * (r * Real.sin (π * -x))) := by
      rw [mul_neg π, Real.sin_neg]
      ring
    rw [h2, abs_neg, abs_of_nonneg h1]

/-- Two points of the coupon with the same place are equal. -/
theorem eq_of_bend_coupon {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x x' z z' : ℝ} (hx : |x| ≤ 1 / 32)
    (hx' : |x'| ≤ 1 / 32) (hz : |z| ≤ 1 / 4) (hz' : |z'| ≤ 1 / 4)
    (h : bend s (x, 0, z) = bend s (x', 0, z')) : x = x' ∧ z = z' := by
  have hπ := Real.pi_pos
  have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
  have key : ∀ {x x' z z' : ℝ}, |x| ≤ 1 / 32 → |x'| ≤ 1 / 32 → |z| ≤ 1 / 4 → |z'| ≤ 1 / 4 →
      bend s (x, 0, z) = bend s (x', 0, z') → ¬ z < z' := by
    intro x x' z z' hx hx' hz hz' h hlt
    obtain ⟨hz1, hz2⟩ := abs_le.1 hz
    obtain ⟨hz1', hz2'⟩ := abs_le.1 hz'
    rw [bend_coupon s x ⟨by linarith, by linarith⟩, bend_coupon s x' ⟨by linarith, by linarith⟩,
      Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, -, h2⟩ := h
    have hr := armRadius_lt hlt (by linarith)
    have hr0 := armRadius_pos z'
    have hs0 : 0 < s := by
      refine lt_of_le_of_ne hs.1 fun h0 => ?_
      rw [← h0] at h2
      linarith
    have hc := cos_coupon_pos hx
    have hc' := cos_coupon_pos hx'
    have h3 : armRadius z * Real.cos (π * x) ≤ armRadius z' * Real.cos (π * x') := by
      have : s * (armRadius z * Real.cos (π * x)) ≤ s * (armRadius z' * Real.cos (π * x')) := by
        nlinarith
      exact le_of_mul_le_mul_left this hs0
    have h4 : Real.cos (π * x) < Real.cos (π * x') := by
      have : armRadius z * Real.cos (π * x) < armRadius z * Real.cos (π * x') :=
        h3.trans_lt (mul_lt_mul_of_pos_right hr hc')
      exact lt_of_mul_lt_mul_left this (armRadius_pos z).le
    have h5 : |x'| < |x| := by
      by_contra hle
      push Not at hle
      rw [← Real.cos_abs (π * x), ← Real.cos_abs (π * x'), abs_mul, abs_mul, abs_of_pos hπ] at h4
      exact absurd (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith)
        (mul_le_mul_of_nonneg_left hle hπ.le)) (not_le.2 h4)
    have h6 := congrArg abs h1
    rw [abs_coupon hs (armRadius_pos z) hx, abs_coupon hs hr0 hx'] at h6
    have h7 : Real.sin (π * |x'|) < Real.sin (π * |x|) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith [abs_nonneg x']) (by nlinarith)
        (mul_lt_mul_of_pos_left h5 hπ)
    have h8 : 0 ≤ Real.sin (π * |x'|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    have h9 : armRadius z' * Real.sin (π * |x'|) < armRadius z * Real.sin (π * |x|) :=
      (mul_le_mul_of_nonneg_right hr.le h8).trans_lt (mul_lt_mul_of_pos_left h7 (armRadius_pos z))
    have h10 := mul_lt_mul_of_pos_left h9 hs0
    have h11 := mul_le_mul_of_nonneg_left h5.le hs1
    linarith
  obtain rfl : z = z' := le_antisymm (not_lt.1 (key hx' hx hz' hz h.symm))
    (not_lt.1 (key hx hx' hz hz' h))
  refine ⟨?_, rfl⟩
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  rw [bend_coupon s x ⟨by linarith, by linarith⟩, bend_coupon s x' ⟨by linarith, by linarith⟩] at h
  have hmono : StrictMonoOn (fun x => (1 - s) * x + s * (armRadius z * Real.sin (π * x)))
      {x | |x| ≤ 1 / 32} := by
    intro a ha b hb hab
    obtain ⟨ha1, ha2⟩ := abs_le.1 (show |a| ≤ 1 / 32 from ha)
    obtain ⟨hb1, hb2⟩ := abs_le.1 (show |b| ≤ 1 / 32 from hb)
    have h1 : Real.sin (π * a) < Real.sin (π * b) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith) (by nlinarith)
        (mul_lt_mul_of_pos_left hab hπ)
    have h2 := mul_lt_mul_of_pos_left h1 (armRadius_pos z)
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · simp only [← h0]
      linarith
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hab.le hs1)
        (mul_lt_mul_of_pos_left h2 h0)
  exact hmono.injOn hx hx' (congrArg Prod.fst h)

/-- The coupon stays further away from the origin than the part of the axis that turns. -/
theorem armRadius_le_coupon {x z : ℝ} (hx : |x| ≤ 1 / 32) (hz : z ≤ 1 / 4) :
    armRadius (3 / 8) ≤ armRadius z * Real.cos (π * x) := by
  have h1 : 3 / 16 ≤ armRadius z := by
    rw [armRadius_eq]
    nlinarith
  have h2 : 1 - 1 / 200 ≤ Real.cos (π * x) := by
    have h3 := Real.one_sub_sq_div_two_le_cos (x := π * x)
    have h4 : (π * x) ^ 2 ≤ (1 / 10) ^ 2 := by
      rw [← sq_abs, abs_mul, abs_of_pos Real.pi_pos]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      nlinarith [Real.pi_lt_d2, Real.pi_pos, abs_nonneg x]
    linarith
  refine le_trans ?_ (mul_le_mul h1 h2 (by norm_num) (armRadius_pos z).le)
  rw [armRadius_eq]
  norm_num

/-- A point of the coupon and one of the axis with the same place are equal. -/
theorem eq_of_bend_axis {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x z z' : ℝ} (hx : |x| ≤ 1 / 32)
    (hz : |z| ≤ 1 / 4) (h : bend s (x, 0, z) = bend s (0, 0, z')) : x = 0 ∧ z = z' := by
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
  by_cases hx0 : x = 0
  · subst hx0
    exact ⟨rfl, (strictMono_height hs).injective (congrArg (fun p => p.2.2) h)⟩
  exfalso
  have hc := bend_coupon s x (z := z) ⟨by linarith, by linarith⟩
  rcases le_or_gt z' (3 / 8) with h' | h'
  · have h1 := congrArg Prod.fst h
    rw [hc, bend_apply, armAngle_of_le h'] at h1
    dsimp only at h1
    have h2 := abs_coupon hs (armRadius_pos z) hx
    have h3 : 0 < |x| := abs_pos.2 hx0
    have h4 : 0 < Real.sin (π * |x|) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [Real.pi_pos])
    have h5 : 0 < (1 - s) * |x| + s * (armRadius z * Real.sin (π * |x|)) := by
      have h6 := mul_pos (armRadius_pos z) h4
      rcases eq_or_lt_of_le hs.1 with h0 | h0
      · rw [← h0]
        linarith
      · have := mul_pos h0 h6
        have := mul_nonneg hs1 h3.le
        linarith
    rw [← h2, h1] at h5
    simp at h5
  · have h1 := strictMono_height hs h'
    have h2 : (bend s (0, 0, z')).2.2 = (1 - s) * z - s * (armRadius z * Real.cos (π * x)) := by
      rw [← h, hc]
    have h3 : (bend s (0, 0, 3 / 8)).2.2 = (1 - s) * (3 / 8) - s * armRadius (3 / 8) := by
      rw [bend_coupon s 0 ⟨by norm_num, le_rfl⟩]
      simp
    dsimp only at h1
    rw [h2, h3] at h1
    have h4 := mul_le_mul_of_nonneg_left (armRadius_le_coupon hx hz2) hs.1
    have h5 := mul_le_mul_of_nonneg_left (show z ≤ 3 / 8 by linarith) hs1
    linarith

/-! ### The diffeomorphism -/

/-- The axis, without small pieces at its ends, and the coupon. -/
def bendSet : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 = 0 ∧ p.2.1 = 0 ∧ |p.2.2| ≤ 24 / 25} ∪ {p | |p.1| ≤ 1 / 32 ∧ p.2.1 = 0 ∧ |p.2.2| ≤ 1 / 4}

theorem isCompact_bendSet : IsCompact bendSet := by
  have hb : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine hb.of_isClosed_subset (IsClosed.union ?_ ?_) ?_
  · exact (isClosed_eq continuous_fst continuous_const).inter
      ((isClosed_eq continuous_snd.fst continuous_const).inter
        (isClosed_le continuous_snd.snd.abs continuous_const))
  · exact (isClosed_le continuous_fst.abs continuous_const).inter
      ((isClosed_eq continuous_snd.fst continuous_const).inter
        (isClosed_le continuous_snd.snd.abs continuous_const))
  · rintro ⟨x, y, z⟩ (⟨rfl, rfl, h⟩ | ⟨h', rfl, h⟩)
    · obtain ⟨h1, h2⟩ := abs_le.1 h
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by linarith, by linarith⟩
    · obtain ⟨h1, h2⟩ := abs_le.1 h
      obtain ⟨h3, h4⟩ := abs_le.1 h'
      exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩, by linarith, by linarith⟩

theorem injOn_bend {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : InjOn (bend s) bendSet := by
  rintro ⟨x, y, z⟩ (⟨rfl, rfl, hz⟩ | ⟨hx, rfl, hz⟩) ⟨x', y', z'⟩
    (⟨rfl, rfl, hz'⟩ | ⟨hx', rfl, hz'⟩) h
  · rw [(strictMono_height hs).injective (congrArg (fun p => p.2.2) h)]
  · obtain ⟨rfl, rfl⟩ := eq_of_bend_axis hs hx' hz' h.symm
    rfl
  · obtain ⟨rfl, rfl⟩ := eq_of_bend_axis hs hx hz h
    rfl
  · obtain ⟨rfl, rfl⟩ := eq_of_bend_coupon hs hx hx' hz hz' h
    rfl

/-- The motion stays away from the unit sphere. -/
theorem bend_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ × ℝ} (hp : p ∈ bendSet)
    (hz : |p.2.2| ≤ 9 / 10) :
    (bend s p).1 ^ 2 + (bend s p).2.1 ^ 2 + (bend s p).2.2 ^ 2 < (19 / 20) ^ 2 := by
  have h1 := hold_mem p.2.2
  have ha0 : 0 ≤ s * hold p.2.2 := mul_nonneg hs.1 h1.1
  have ha1 : s * hold p.2.2 ≤ 1 := mul_le_one₀ hs.2 h1.1 h1.2
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  have hr := armRadius_le (z := p.2.2) ⟨hz1, hz2⟩
  have hr0 := armRadius_pos p.2.2
  have hr2 : armRadius p.2.2 ^ 2 ≤ (2 / 5) ^ 2 := pow_le_pow_left₀ hr0.le hr 2
  have hconv : ∀ {a u v : ℝ}, 0 ≤ a → a ≤ 1 → (u + a * (v - u)) ^ 2 ≤ (1 - a) * u ^ 2 + a * v ^ 2 :=
    fun {a u v} h0 h1 => by
      nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (u - v))]
  have e1 := hconv (u := p.1) (v := (bent p).1) ha0 ha1
  have e2 := hconv (u := p.2.1) (v := (bent p).2.1) ha0 ha1
  have e3 := hconv (u := p.2.2) (v := (bent p).2.2) ha0 ha1
  have hp2 : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 9 / 10 := by
    rcases hp with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · rw [h1, h2]
      nlinarith
    · have := abs_le.1 h1
      rw [h2]
      nlinarith
  have hb2 : (bent p).1 ^ 2 + (bent p).2.1 ^ 2 + (bent p).2.2 ^ 2 ≤ 9 / 10 := by
    have : (bent p).1 ^ 2 + (bent p).2.1 ^ 2 + (bent p).2.2 ^ 2 = armRadius p.2.2 ^ 2 := by
      rcases hp with ⟨h1, h2, -⟩ | ⟨h1, h2, h3⟩
      · simp only [bent, h1, h2, mul_zero, Real.sin_zero, Real.cos_zero, add_zero, sub_self,
          zero_sub]
        linear_combination armRadius p.2.2 ^ 2 * Real.sin_sq_add_cos_sq (armAngle p.2.2)
      · simp only [bent, h2, armAngle_of_le (show p.2.2 ≤ 3 / 8 by linarith [(abs_le.1 h3).2]),
          Real.sin_zero, Real.cos_zero, zero_add]
        linear_combination armRadius p.2.2 ^ 2 * Real.sin_sq_add_cos_sq (π * p.1)
    rw [this]
    linarith
  have e : (bend s p).1 = p.1 + s * hold p.2.2 * ((bent p).1 - p.1) ∧
      (bend s p).2.1 = p.2.1 + s * hold p.2.2 * ((bent p).2.1 - p.2.1) ∧
      (bend s p).2.2 = p.2.2 + s * hold p.2.2 * ((bent p).2.2 - p.2.2) := ⟨rfl, rfl, rfl⟩
  rw [e.1, e.2.1, e.2.2]
  nlinarith

/-- **The axis is bent**: near it the diffeomorphism is the motion at time `1`, and so on the
coupon. -/
theorem exists_bending :
    ∃ Φ : (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      ((Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) Φ) ∧
      (∀ p, (19 / 20) ^ 2 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 → Φ p = p) ∧
      (∀ z, Φ =ᶠ[𝓝 (0, 0, z)] bend 1) ∧
      ∀ x z, |x| ≤ 1 / 32 → |z| ≤ 1 / 4 →
        Φ (x, 0, z) = (armRadius z * Real.sin (π * x), 0, -(armRadius z * Real.cos (π * x))) := by
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hev⟩ := Manifold.exists_supportedFamily_extending
    (O := {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < (19 / 20) ^ 2})
    (V := {p : ℝ × ℝ × ℝ | 9 / 10 < |p.2.2|}) isCompact_bendSet isOpen_univ (subset_univ _)
    contDiff_bend.contDiffOn (fun p _ => by simp [bend])
    (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt continuous_const continuous_snd.snd.abs)
    (fun s p hp => by rw [bend, hold_of_le_abs hp.1.le, mul_zero, zero_smul, add_zero])
    (fun s hs => injOn_bend hs) (fun s hs => by
      rintro ⟨x, y, z⟩ (⟨rfl, rfl, -⟩ | ⟨hx, rfl, hz⟩)
      · exact bijective_fderiv_bend_axis hs z
      · exact bijective_fderiv_bend_coupon hs hx hz)
    fun s hs p hp => (le_or_gt |p.2.2| (9 / 10)).imp (bend_mem hs hp) id
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  refine ⟨{ toEquiv := ⟨Θ 1, Θ' 1, fun x => (hinv 1 x).1, fun x => (hinv 1 x).2⟩
            contMDiff_toFun := contMDiff_iff_contDiff.2 (hΘ.contDiff 1)
            contMDiff_invFun := contMDiff_iff_contDiff.2 (hΘ'.contDiff 1) },
    fun x => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hΘ.det_fderiv_pos 1 x),
    fun p hp => hΘ.eq_of_notMem 1 (not_lt.2 hp), fun z => ?_, fun x z hx hz => ?_⟩
  · show Θ 1 =ᶠ[𝓝 (0, 0, z)] bend 1
    rcases le_or_gt |z| (24 / 25) with h | h
    · filter_upwards [hev.filter_mono (nhds_le_nhdsSet (show ((0, 0, z) : ℝ × ℝ × ℝ) ∈ bendSet from
        Or.inl ⟨rfl, rfl, h⟩))] with p hp
      rw [hp 1, hτ1]
    · have hO : IsOpen {p : ℝ × ℝ × ℝ | 24 / 25 < |p.2.2|} :=
        isOpen_lt continuous_const continuous_snd.snd.abs
      filter_upwards [hO.mem_nhds h] with p hp
      have hp : 24 / 25 < |p.2.2| := hp
      rw [bend, hold_of_le_abs (by linarith), mul_zero, zero_smul, add_zero]
      refine hΘ.eq_of_notMem 1 fun h' => ?_
      have h' : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < (19 / 20) ^ 2 := h'
      nlinarith [sq_abs p.2.2, abs_nonneg p.2.2]
  · show Θ 1 _ = _
    rw [hev.self_of_nhdsSet (x, 0, z) (Or.inr ⟨hx, rfl, hz⟩) 1, hτ1,
      bend_coupon 1 x ⟨by linarith [(abs_le.1 hz).1], by linarith [(abs_le.1 hz).2]⟩]
    simp

end FurtherNotions.SurfaceGluing

end
