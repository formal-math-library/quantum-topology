/-
A full turn of a framing across a disc in a handlebody.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.AxisMix
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Twist.Chart

/-!
# The turn across a disc

In three-space the cylinder of radius one around the third axis is the surface, and between the
heights `-1` and `1` the normal of the surface, read in a frame, is a field of directions along the
cylinder which is nowhere the first coordinate vector or its opposite. Across the disc inside the
cylinder the frame makes a full turn about an axis and turns back about its first vector. On the
cylinder the axis is the normal, inside it moves to the first vector, and outside to its opposite.

## Main definitions

* `FurtherProofs.KuperbergFramed.twistAxis`: the axis of the turn.
* `FurtherProofs.KuperbergFramed.twistTurn`: the turn.

## Main results

* `FurtherProofs.KuperbergFramed.IsRimField.continuousAt_twistTurn`: the turn is continuous.
* `FurtherProofs.KuperbergFramed.IsRimField.hasLocalNumber_twistTurn`: its number.
-/

open Set Filter Module Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology Quaternion

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- Along the cylinder of radius one, between the heights `-1` and `1`, the field `N` consists of
unit vectors other than the first coordinate vector and its opposite. -/
structure IsRimField (N : VecThree → VecThree) : Prop where
  continuousAt : ∀ x, ‖planeCoord x‖ = 1 → |x 2| ≤ 1 → ContinuousAt N x
  norm_eq : ∀ x, ‖planeCoord x‖ = 1 → |x 2| ≤ 1 → ‖N x‖ = 1
  sq_ne : ∀ x, ‖planeCoord x‖ = 1 → |x 2| ≤ 1 → N x 0 ^ 2 ≠ 1

/-- The point of the cylinder in the direction of the point `x` from the axis, at a height between
`-1` and `1`. -/
def rimPoint (x : VecThree) : VecThree :=
  !₂[x 0 / ‖planeCoord x‖, x 1 / ‖planeCoord x‖, max (-1) (min 1 (x 2))]

/-- The way from the normal to the first coordinate vector, or to its opposite. -/
def twistMix (s : ℝ) (x : VecThree) : ℝ := max (-1) (min 1 (5 * (1 - ‖planeCoord x‖) - s))

/-- **The axis of the turn.** For the parameter `s = 0` it is the normal on the cylinder. For
`s = 1` it is the opposite of the first coordinate vector outside the cylinder, and for `s = -1` it
is this vector inside. -/
def twistAxis (N : VecThree → VecThree) (s : ℝ) (x : VecThree) : VecThree :=
  axisMix (twistMix s x) (N (rimPoint x))

/-- **The turn across the disc.** -/
def twistTurn (N : VecThree → VecThree) (σ : ℤ) (s : ℝ) (x : VecThree) : ℍ[ℝ] :=
  screw (σ * rampAngle (x 2)) (twistAxis N s x)

variable {N : VecThree → VecThree} {s : ℝ} {σ : ℤ} {x : VecThree}

/-- The point is on the cylinder. -/
theorem norm_planeCoord_rimPoint (hx : planeCoord x ≠ 0) : ‖planeCoord (rimPoint x)‖ = 1 := by
  have h1 : planeCoord (rimPoint x) = planeCoord x / (‖planeCoord x‖ : ℝ) := by
    apply Complex.ext
    · rw [Complex.div_ofReal_re]
      rfl
    · rw [Complex.div_ofReal_im]
      rfl
  rw [h1, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hx)]

/-- The height of the point. -/
theorem abs_rimPoint_two_le (x : VecThree) : |rimPoint x 2| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The points of the cylinder at these heights. -/
theorem rimPoint_eq (hx : ‖planeCoord x‖ = 1) (hx2 : |x 2| ≤ 1) : rimPoint x = x := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx2
  ext i
  fin_cases i <;> simp [rimPoint, hx, min_eq_right h2, max_eq_right h1]

/-- The point depends continuously on the given one. -/
theorem continuousAt_rimPoint (hx : planeCoord x ≠ 0) : ContinuousAt rimPoint x := by
  have hm : ContinuousAt (fun x : VecThree => ‖planeCoord x‖) x :=
    planeCoord.continuous.norm.continuousAt
  refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
  fin_cases i
  · exact ContinuousAt.div (by fun_prop) hm (norm_ne_zero_iff.2 hx)
  · exact ContinuousAt.div (by fun_prop) hm (norm_ne_zero_iff.2 hx)
  · exact (continuous_const.max (continuous_const.min (by fun_prop))).continuousAt

/-- Near the third axis the whole way is gone. -/
theorem twistMix_of_le (hs : s ≤ 3 / 2) (hx : ‖planeCoord x‖ ≤ 1 / 2) : twistMix s x = 1 := by
  rw [twistMix, min_eq_left (by linarith), max_eq_right (by norm_num)]

/-- Far from the cylinder the whole way is gone. -/
theorem twistMix_of_ge (hs : -(3 / 2) ≤ s) (hx : 3 / 2 ≤ ‖planeCoord x‖) : twistMix s x = -1 :=
  max_eq_left (min_le_of_right_le (by linarith))

/-- On the cylinder. -/
theorem twistMix_of_eq (hs : |s| ≤ 1) (hx : ‖planeCoord x‖ = 1) : twistMix s x = -s := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  rw [twistMix, hx, sub_self, mul_zero, zero_sub, min_eq_right (by linarith),
    max_eq_right (by linarith)]

/-- Outside the cylinder. -/
theorem twistMix_one (hx : 1 ≤ ‖planeCoord x‖) : twistMix 1 x = -1 :=
  max_eq_left (min_le_of_right_le (by linarith))

/-- Inside the cylinder. -/
theorem twistMix_neg_one (hx : ‖planeCoord x‖ ≤ 1) : twistMix (-1) x = 1 := by
  rw [twistMix, min_eq_left (by linarith), max_eq_right (by norm_num)]

namespace IsRimField

variable (hN : IsRimField N)

include hN

/-- **The axis is a unit vector.** -/
theorem norm_twistAxis (hs : |s| ≤ 3 / 2) (x : VecThree) : ‖twistAxis N s x‖ = 1 := by
  by_cases hx : planeCoord x = 0
  · rw [twistAxis, twistMix_of_le (abs_le.1 hs).2 (by simp [hx]), axisMix_one]
    simp
  · exact norm_axisMix (hN.norm_eq _ (norm_planeCoord_rimPoint hx) (abs_rimPoint_two_le x))
      (hN.sq_ne _ (norm_planeCoord_rimPoint hx) (abs_rimPoint_two_le x))

/-- The turn consists of unit quaternions. -/
theorem normSq_twistTurn (hs : |s| ≤ 3 / 2) (σ : ℤ) (x : VecThree) :
    Quaternion.normSq (twistTurn N σ s x) = 1 :=
  normSq_screw (hN.norm_twistAxis hs x) _

/-- **The axis depends continuously** on the parameter and the point. -/
theorem continuousAt_twistAxis (hs : |s| < 3 / 2) (x : VecThree) :
    ContinuousAt (fun q : ℝ × VecThree => twistAxis N q.1 q.2) (s, x) := by
  have hmix : Continuous fun q : ℝ × VecThree => twistMix q.1 q.2 := by
    have := planeCoord.continuous
    unfold twistMix
    fun_prop
  by_cases hx : planeCoord x = 0
  · have h1 : ∀ᶠ q : ℝ × VecThree in 𝓝 (s, x), q.1 < 3 / 2 :=
      (continuousAt_fst (p := (s, x))).eventually_lt_const (abs_lt.1 hs).2
    have h2 : ∀ᶠ q : ℝ × VecThree in 𝓝 (s, x), ‖planeCoord q.2‖ < 1 / 2 :=
      (planeCoord.continuous.comp continuous_snd).norm.continuousAt.eventually_lt_const
        (by simp [hx])
    refine (continuousAt_const (y := EuclideanSpace.single 0 (1 : ℝ))).congr ((h1.and h2).mono
      fun q hq => ?_)
    change _ = twistAxis N q.1 q.2
    rw [twistAxis, twistMix_of_le hq.1.le hq.2.le, axisMix_one]
  · have h1 := norm_planeCoord_rimPoint hx
    have h2 := abs_rimPoint_two_le x
    have h3 : ContinuousAt (fun q : ℝ × VecThree => rimPoint q.2) (s, x) :=
      ContinuousAt.comp (f := Prod.snd) (continuousAt_rimPoint hx) continuousAt_snd
    exact continuousAt_axisMix hmix.continuousAt (ContinuousAt.comp (g := N)
      (f := fun q : ℝ × VecThree => rimPoint q.2) (hN.continuousAt _ h1 h2) h3)
      (hN.norm_eq _ h1 h2) (hN.sq_ne _ h1 h2)

/-- **The turn depends continuously** on the parameter and the point. -/
theorem continuousAt_twistTurn (hs : |s| < 3 / 2) (σ : ℤ) (x : VecThree) :
    ContinuousAt (fun q : ℝ × VecThree => twistTurn N σ q.1 q.2) (s, x) := by
  have h1 : Continuous fun q : ℝ × VecThree => σ * rampAngle (q.2 2) := by
    unfold rampAngle
    fun_prop
  exact ContinuousAt.comp (g := fun q : ℝ × VecThree => screw q.1 q.2)
    (f := fun q : ℝ × VecThree => (σ * rampAngle (q.2 2), twistAxis N q.1 q.2))
    (continuous_screw continuous_fst continuous_snd).continuousAt
    (h1.continuousAt.prodMk (hN.continuousAt_twistAxis hs x))

/-- On the cylinder the axis of the turn is the normal. -/
theorem twistAxis_eq (hx : ‖planeCoord x‖ = 1) (hx2 : |x 2| ≤ 1) : twistAxis N 0 x = N x := by
  rw [twistAxis, twistMix_of_eq (by simp) hx, neg_zero, rimPoint_eq hx hx2,
    axisMix_zero (hN.norm_eq x hx hx2)]

/-- The axis is the first coordinate vector or its opposite at the ends of the way only. -/
theorem twistMix_eq_of_apply_zero {c : ℝ} (hc : c ^ 2 = 1) (hx : planeCoord x ≠ 0)
    (h : twistAxis N s x 0 = c) : twistMix s x = c :=
  eq_of_axisMix_apply_zero (hN.norm_eq _ (norm_planeCoord_rimPoint hx) (abs_rimPoint_two_le x))
    (hN.sq_ne _ (norm_planeCoord_rimPoint hx) (abs_rimPoint_two_le x)) hc h

/-- **The number of the turn.** -/
theorem hasLocalNumber_twistTurn (hσ : σ = 1 ∨ σ = -1) {w : ℤ}
    (hw : HasWinding (fun z => lastTwo (N (planePoint z))) w) :
    HasLocalNumber (fun x => rotor (twistTurn N σ 0 x)) (4 * (σ * w)) := by
  have h0 : |(0 : ℝ)| < 3 / 2 := by norm_num
  have hramp : Continuous rampAngle := by
    unfold rampAngle
    fun_prop
  refine hasLocalNumber_signed_turn hσ hramp (fun s hs => rampAngle_of_le hs)
    (fun s hs => rampAngle_of_ge hs) (continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (g := fun q : ℝ × VecThree => twistAxis N q.1 q.2) (f := fun x => (0, x))
        (hN.continuousAt_twistAxis h0 x) (Continuous.prodMk_right 0).continuousAt)
    (hN.norm_twistAxis h0.le) (fun x hx h1 => ?_) (fun x hx h1 => ?_) le_rfl
    (fun x hx => by rw [twistAxis, twistMix_of_ge (by norm_num) (by linarith), axisMix_neg_one])
    (hw.congr fun z hz => ?_)
  · by_cases hx0 : planeCoord x = 0
    · rw [twistAxis, twistMix_of_le (by norm_num) (by simp [hx0]), axisMix_one] at h1
      norm_num at h1
    · have h2 := hN.twistMix_eq_of_apply_zero (by norm_num) hx0 h1
      have h3 : 0 ≤ twistMix 0 x :=
        le_max_of_le_right (le_min zero_le_one (by linarith))
      linarith
  · have h2 := hN.twistMix_eq_of_apply_zero (by norm_num)
      (norm_ne_zero_iff.1 (zero_lt_one.trans_le hx).ne') h1
    have h3 : twistMix 0 x ≤ 0 := max_le (by norm_num) (min_le_of_right_le (by linarith))
    linarith
  · have hz1 : ‖planeCoord (planePoint z)‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    rw [hN.twistAxis_eq hz1 (by simp)]

end IsRimField

/-- Far from the disc nothing is turned. -/
theorem twistTurn_eq_one (hs : |s| ≤ 3 / 2) (hx : 3 / 2 ≤ ‖planeCoord x‖ ∨ 1 ≤ |x 2|) :
    twistTurn N σ s x = 1 := by
  rcases hx with hx | hx
  · rw [twistTurn, twistAxis, twistMix_of_ge (abs_le.1 hs).1 hx, axisMix_neg_one, screw_neg_single]
  · refine screw_of_sin_eq_zero ?_ _
    rcases le_abs'.1 hx with h1 | h1
    · rw [rampAngle_of_le h1, mul_zero, Real.sin_zero]
    · rw [rampAngle_of_ge h1, Real.sin_int_mul_pi]

end FurtherProofs.KuperbergFramed

end
