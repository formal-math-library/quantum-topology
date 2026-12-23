/-
A lane about the knot of a one bridge braid on the surface of genus two.
-/
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Strip
import Canon.Lemmas.FloerLinks.Greene.Sporadic.NearLine
import Canon.Lemmas.FloerLinks.Greene.Sporadic.SeamRoot

/-!
# The lane along the braid

`lanePoint w a n (T, r)` is the point at the distance `r` from the braid over the turn `T`: away
from the tunnel its meridian angle is `braidAngle w a n T - r`, across the middle of the tunnel
its signed root of the hole function is that of the braid moved by `r`, and between the two the
two shifts of the angle are blended.

## Main results

* `lanePoint_eq`: away from the tunnel the lane in the coordinates of the surface.
* `lanePoint_zero`: its middle line is the knot; `LaneStrip` shows that a strip about it is a
  chart of the surface.
-/

open Set Filter Manifold3 Manifold3.TunnelOne
open scoped Topology ContDiff

noncomputable section

namespace FloerLinks.Greene.Sporadic

open SolidTorusBraid
open Knot.SphereTunnel (S3)

/-! ### Derivatives on the surface -/

/-- The derivative of the coordinate along the axis in the angle. -/
theorem hasDerivAt_axial (b : ℝ) :
    HasDerivAt axial (-(2 * meridRadius b * meridHalf * Real.sin b *
      (offset + slope * holeCentre ^ 2)) / denom (meridRadius b ^ 2) ^ 2) b := by
  have hR : HasDerivAt meridRadius (meridHalf * -Real.sin b) b :=
    (((Real.hasDerivAt_cos b).const_add 1).const_mul meridHalf).const_add innerRadius
  have hsq := hR.pow 2
  refine ((hsq.sub_const (holeCentre ^ 2)).div ((hsq.const_mul slope).add_const offset)
    (denom_meridRadius_pos b).ne').congr_deriv ?_
  simp only [denom, Pi.pow_apply]
  push_cast
  ring

/-- Off the hole the velocity of the surface in the angle does not vanish. -/
theorem exists_deriv_surface {b x : ℝ} (h : 0 < holeFn b x) :
    ∃ v, v ≠ 0 ∧ HasDerivAt (fun c => (surfaceHeight c x, axial c)) v b := by
  have hg : DifferentiableAt ℝ (fun c => √(heightFactor c x) * √(holeFn c x)) b := by
    refine DifferentiableAt.mul (DifferentiableAt.comp
      (g := fun p : ℝ × ℝ => √(heightFactor p.1 p.2))
      (f := fun c => (c, x)) b (contDiff_sqrt_heightFactor.differentiable (by simp) _)
      (differentiableAt_id.prodMk (differentiableAt_const _))) ?_
    refine DifferentiableAt.sqrt ?_ h.ne'
    unfold holeFn meridRadius
    fun_prop
  have hh : HasDerivAt (fun c => surfaceHeight c x) (Real.cos b * (√(heightFactor b x) *
      √(holeFn b x)) + Real.sin b * deriv (fun c => √(heightFactor c x) * √(holeFn c x)) b) b :=
    ((Real.hasDerivAt_sin b).mul hg.hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun c => by simp [surfaceHeight, mul_assoc])
  refine ⟨_, fun h0 => ?_, hh.prodMk (hasDerivAt_axial b)⟩
  obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 h0
  by_cases hs : Real.sin b = 0
  · rw [hs, zero_mul, add_zero, mul_eq_zero] at h1
    have hc : Real.cos b ≠ 0 := fun hc => by
      have := Real.sin_sq_add_cos_sq b
      rw [hs, hc] at this
      norm_num at this
    have := Real.sqrt_pos.2 (heightFactor_pos b x)
    have := Real.sqrt_pos.2 h
    rcases h1 with h1 | h1
    · exact hc h1
    · exact absurd h1 (by positivity)
  · rw [div_eq_zero_iff, neg_eq_zero] at h2
    rcases h2 with h2 | h2
    · simp only [mul_eq_zero, hs, meridHalf_pos.ne', (meridRadius_pos b).ne',
        offset_bounds.2.1.ne', or_false] at h2
      norm_num at h2
    · exact pow_ne_zero 2 (denom_meridRadius_pos b).ne' h2

/-! ### The lane -/

variable (w : ℕ) (a : ℤ) (n : ℕ)

/-- The turns from the nearest passage over the tunnel. -/
def laneOffset (T : ℝ) : ℝ := T - w * round (T / w)

/-- The cut-off of the blend: `1` within `1/48` of the passage, `0` beyond `1/24`. -/
def laneCut (x : ℝ) : ℝ := Real.smoothTransition (768 * (1 / 576 - x ^ 2))

/-- The shift of the angle `r` away from the braid, `x` turns from the passage. -/
def laneShift (p : ℝ × ℝ) : ℝ :=
  laneCut p.1 * ((if 0 ≤ p.1 then 1 else -1) *
      (seamAngle - rootAngle (p.1, rootBase p.1 + p.2))) +
    (1 - laneCut p.1) * -p.2

/-- The meridian angle of the lane off the passage. -/
def laneAngle (p : ℝ × ℝ) : ℝ :=
  braidAngle w a n (braidPlace w p.1) + laneShift (laneOffset w p.1, p.2)

/-- The height and the coordinate along the axis of the lane. -/
def laneVector (p : ℝ × ℝ) : ℝ × ℝ :=
  if |laneOffset w p.1| ≤ 1 / 48 then
    rootVector (laneOffset w p.1, rootBase (laneOffset w p.1) + p.2)
  else (surfaceHeight (laneAngle w a n p) p.1, axial (laneAngle w a n p))

/-- The point of the lane at the distance `r` from the braid after `T` turns. -/
def lanePoint (p : ℝ × ℝ) : S3 :=
  ⟨doubledPoint (laneVector w a n p) (Real.pi * p.1), doubledPoint_mem _ _⟩

variable {w a n}

/-- The coordinates of a point of the lane. -/
theorem lanePoint_val (p : ℝ × ℝ) :
    (lanePoint w a n p : EuclideanSpace ℝ (Fin 4)) =
      doubledPoint (laneVector w a n p) (Real.pi * p.1) := rfl

/-- Next to the passage the cut-off is `1`. -/
theorem laneCut_eq_one {x : ℝ} (h : |x| ≤ 1 / 48) : laneCut x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have := pow_le_pow_left₀ (abs_nonneg x) h 2
  rw [sq_abs] at this
  linarith

/-- Away from the passage the cut-off is `0`. -/
theorem laneCut_eq_zero {x : ℝ} (h : 1 / 24 ≤ |x|) : laneCut x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have := pow_le_pow_left₀ (by norm_num) h 2
  rw [sq_abs] at this
  linarith

/-- The cut-off is smooth. -/
theorem contDiff_laneCut : ContDiff ℝ ∞ laneCut :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The root along the braid is smooth. -/
theorem contDiff_rootBase : ContDiff ℝ ∞ rootBase :=
  contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

/-- Away from the passage the angle decreases with the distance. -/
theorem laneShift_of_le {x : ℝ} (h : 1 / 24 ≤ |x|) (r : ℝ) : laneShift (x, r) = -r := by
  rw [laneShift, laneCut_eq_zero h]; simp

/-- On the middle line the angle is not shifted. -/
theorem laneShift_zero (x : ℝ) : laneShift (x, 0) = 0 := by
  rcases le_or_gt (1 / 24) |x| with h | h
  · rw [laneShift_of_le h, neg_zero]
  · simp [laneShift, (rootBase_spec (show |x| ≤ 1 / 16 by linarith)).2]

/-- The turns from the passage are at most the distance to any passage. -/
theorem abs_laneOffset_le (hw : 0 < w) (T : ℝ) (k : ℤ) : |laneOffset w T| ≤ |T - w * k| := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have key : ∀ z : ℤ, |T - w * z| = w * |T / w - z| := fun z => by
    rw [← abs_of_pos hw', ← abs_mul, abs_of_pos hw', mul_sub, mul_div_cancel₀ _ hw'.ne']
  rw [laneOffset, key, key]
  exact mul_le_mul_of_nonneg_left (round_le _ k) hw'.le

/-- Within half a period of a passage the offset is measured from it. -/
theorem laneOffset_eq (hw : 0 < w) {T : ℝ} {k : ℤ} (h : |T - w * k| < w / 2) :
    laneOffset w T = T - w * k := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hr : round (T / (w : ℝ)) = k := by
    rw [round_eq, Int.floor_eq_iff]
    have e : T / (w : ℝ) + 1 / 2 = (T + w / 2) / w := by field_simp
    rw [e, le_div_iff₀ hw', div_lt_iff₀ hw']
    constructor <;> linarith
  rw [laneOffset, hr]

/-- The offset repeats after a period. -/
theorem laneOffset_add_period (hw : 0 < w) (T : ℝ) :
    laneOffset w (T + w) = laneOffset w T := by
  have hw' : (w : ℝ) ≠ 0 := by positivity
  rw [laneOffset, laneOffset, add_div, div_self hw', round_add_one]
  push_cast
  ring

/-- The place along the segment repeats after a period. -/
theorem braidPlace_add_period (hw : 0 < w) (T : ℝ) : braidPlace w (T + w) = braidPlace w T := by
  have hw' : (w : ℝ) ≠ 0 := by positivity
  rw [braidPlace, braidPlace, add_div, div_self hw', Int.floor_add_one]
  push_cast
  ring

/-- The height and axial coordinate of the lane repeat after a period. -/
theorem laneVector_add_period (hw : 0 < w) (p : ℝ × ℝ) :
    laneVector w a n (p.1 + w, p.2) = laneVector w a n p := by
  simp only [laneVector, laneAngle, laneOffset_add_period hw, braidPlace_add_period hw]
  rw [show p.1 + (w : ℝ) = p.1 + ((w : ℤ) : ℝ) by push_cast; ring, surfaceHeight_add_intCast]

/-- **The lane is periodic.** -/
theorem lanePoint_add_period (hw : 0 < w) (p : ℝ × ℝ) :
    lanePoint w a n (p.1 + w, p.2) = lanePoint w a n p := by
  refine Subtype.ext ?_
  rw [lanePoint_val, lanePoint_val, laneVector_add_period hw, doubledPoint, doubledPoint,
    doubledVec, doubledVec,
    show 2 * (Real.pi * (p.1 + w)) = 2 * (Real.pi * p.1) + w * (2 * Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- Across the passage the lane is given by the root. -/
theorem laneVector_root (hw : 0 < w) {T r : ℝ} {k : ℤ} (h : |T - w * k| ≤ 1 / 48) :
    laneVector w a n (T, r) = rootVector (T - w * k, rootBase (T - w * k) + r) := by
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  rw [laneVector]
  simp only [laneOffset_eq hw (show |T - w * k| < w / 2 by linarith)]
  rw [if_pos h]

/-- The angle of the braid next to a passage. -/
theorem braidAngle_near (hw : 0 < w) (hn : 0 < n) {T : ℝ} {k : ℤ} (h : |T - w * k| ≤ 1 / 3) :
    ∃ m : ℤ, braidAngle w a n (braidPlace w T) =
      (if 0 ≤ T - w * k then -1 else 1) * seamAngle + 2 * Real.pi * m := by
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  obtain ⟨h1, h2⟩ := abs_le.1 h
  split <;> rename_i hs
  · refine ⟨0, ?_⟩
    rw [braidPlace_eq hw (k := k) (by linarith) (by linarith),
      braidAngle_flat (i := 0) (by rw [Int.cast_zero, sub_zero, abs_of_nonneg hs]; linarith),
      crossingAngle_zero]
    simp
  · refine ⟨longitudeTurns w a n, ?_⟩
    rw [braidPlace_eq hw (k := k - 1) (by push_cast; linarith) (by push_cast; linarith),
      braidAngle_flat (i := (w : ℤ)) (by
        push_cast
        rw [abs_le]
        constructor <;> linarith), crossingAngle_last hw hn, one_mul]

/-- **Off the passage the lane is given by the angle**, also where it is given by the root, when
the root has the sign of the offset. -/
theorem laneVector_chart (hw : 0 < w) (hn : 0 < n) {T r : ℝ}
    (h : |laneOffset w T| ≤ 1 / 48 →
      (laneOffset w T, rootBase (laneOffset w T) + r) ∈ rootZone ∧
        0 < laneOffset w T * (rootBase (laneOffset w T) + r)) :
    laneVector w a n (T, r) =
      (surfaceHeight (laneAngle w a n (T, r)) T, axial (laneAngle w a n (T, r))) := by
  rw [laneVector]
  split
  swap
  · rfl
  rename_i hx
  obtain ⟨hz, hs⟩ := h hx
  simp only at hx ⊢
  set k := round (T / (w : ℝ))
  have hxe : laneOffset w T = T - w * k := rfl
  set x := laneOffset w T
  obtain ⟨m, hm⟩ := braidAngle_near (a := a) hw hn
    (show |T - w * k| ≤ 1 / 3 by rw [← hxe]; linarith)
  rw [← hxe] at hm
  set q := rootBase x + r
  have hA : laneAngle w a n (T, r) =
      (if 0 ≤ x then -1 else 1) * rootAngle (x, q) + 2 * Real.pi * m := by
    show braidAngle w a n (braidPlace w T) + laneShift (x, r) = _
    rw [hm, laneShift, laneCut_eq_one hx]
    split <;> ring
  have hc : Real.cos (laneAngle w a n (T, r)) = Real.cos (rootAngle (x, q)) := by
    rw [hA, mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi]
    split <;> simp
  refine Prod.ext ?_ (axial_congr hc).symm
  rw [rootVector_fst hz]
  show _ = surfaceHeight _ T
  rw [hA, show T = x + ((w * k : ℤ) : ℝ) by push_cast; linarith [hxe], surfaceHeight_add_intCast,
    surfaceHeight, surfaceHeight, surfaceHeight, mul_comm (2 * Real.pi),
    Real.sin_add_int_mul_two_pi]
  have hcm : ∀ s : ℝ, Real.cos (s + m * (2 * Real.pi)) = Real.cos s := fun s =>
    Real.cos_add_int_mul_two_pi _ _
  simp only [holeFn_congr (hcm _), heightFactor_congr (hcm _)]
  rcases lt_or_gt_of_ne (fun e : x = 0 => by rw [e, zero_mul] at hs; exact lt_irrefl _ hs) with
    hx0 | hx0
  · rw [if_neg (show ¬ 0 ≤ q from fun hq => hs.not_ge (mul_nonpos_of_nonpos_of_nonneg hx0.le hq)),
      if_neg hx0.not_ge, one_mul]
  · rw [if_pos (show 0 ≤ q from le_of_not_gt fun hq =>
      hs.not_gt (mul_neg_of_pos_of_neg hx0 hq)), if_pos hx0.le, neg_one_mul]

/-- **The middle line is the braid.** -/
theorem laneVector_zero (hw : 0 < w) (hn : 0 < n) (T : ℝ) :
    laneVector w a n (T, 0) = braidVector w a n T := by
  rw [laneVector]
  split <;> rename_i h <;> simp only at h ⊢
  · rw [add_zero, rootVector_rootBase (by linarith),
      braidVector_seam hw hn (k := round (T / (w : ℝ))) (lt_of_le_of_lt h (by norm_num))]
    rfl
  · rw [laneAngle, laneShift_zero, add_zero, braidVector]
    refine Prod.ext ?_ rfl
    show surfaceHeight _ T = surfaceHeight _ (braidPlace w T)
    rw [show braidPlace w T = T + ((-(w * ⌊T / (w : ℝ)⌋) : ℤ) : ℝ) by
      rw [braidPlace]; push_cast; ring, surfaceHeight_add_intCast]

/-- The middle line is the knot. -/
theorem lanePoint_zero (hw : 0 < w) (hn : 0 < n) (T : ℝ) :
    lanePoint w a n (T, 0) = braidKnot hw hn a 0 (2 * Real.pi * T / w) := by
  have hw' : (w : ℝ) ≠ 0 := by positivity
  refine Subtype.ext ?_
  show doubledPoint (laneVector w a n (T, 0)) (Real.pi * T) =
    windingPoint w (braidVector w a n (w * (2 * Real.pi * T / w) / (2 * Real.pi))) _
  rw [windingPoint, laneVector_zero hw hn,
    show (w : ℝ) * (2 * Real.pi * T / w) / (2 * Real.pi) = T by field_simp,
    show (w : ℝ) * (2 * Real.pi * T / w) / 2 = Real.pi * T by field_simp]

/-- **Away from the tunnel the lane in the coordinates of the surface.** -/
theorem lanePoint_eq (hw : 0 < w) {T : ℝ} (h0 : 1 / 12 ≤ T) (h1 : T ≤ w - 1 / 12) (r : ℝ) :
    lanePoint w a n (T, r) = surfacePoint (braidAngle w a n T - r) T := by
  have hx : 1 / 12 ≤ |laneOffset w T| := by
    rw [laneOffset]
    rcases le_or_gt (round (T / (w : ℝ))) 0 with hk | hk
    · have : (round (T / (w : ℝ)) : ℝ) ≤ 0 := by exact_mod_cast hk
      have : (w : ℝ) * round (T / (w : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg w) this
      exact le_trans (by linarith) (le_abs_self _)
    · have : (1 : ℝ) ≤ round (T / (w : ℝ)) := by exact_mod_cast hk
      have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) w)
      exact le_trans (by linarith) (neg_le_abs _)
  have hA : laneAngle w a n (T, r) = braidAngle w a n T - r := by
    show braidAngle w a n (braidPlace w T) + laneShift (laneOffset w T, r) = _
    rw [laneShift_of_le (by linarith), braidPlace_eq hw (k := 0) (by push_cast; linarith)
      (by push_cast; linarith)]
    simp [sub_eq_add_neg]
  refine Subtype.ext ?_
  show doubledPoint (laneVector w a n (T, r)) _ = surfaceUnit _ _
  rw [laneVector, if_neg (by simp only; linarith), hA, surfaceUnit_eq_doubledPoint]

end FloerLinks.Greene.Sporadic
