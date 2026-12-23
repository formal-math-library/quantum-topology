/-
A round coupon with a fan of legs, in the plane of the centres.
-/
import Canon.Lemmas.FurtherNotions.KirbyStack.PlaneCoupon
import Canon.Lemmas.FurtherNotions.KirbyValue.Cube
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardCable
import Canon.Lemmas.RibbonGraph.ZigzagInjective

/-!
# A round coupon with a fan of legs

In the picture of a standard 1-handle the coupon of a foot is a square whose bases are arcs of a
circle, and its legs leave it radially and then run vertically.  The round bases can be made level,
while the legs are cut off or prolonged along the rays.

## Main definitions

* `FurtherNotions.KirbyStack.Column`: the place of a foot in a slab.
* `FurtherNotions.KirbyStack.Column.stage`: the drawing of the foot, with bases between round and level
  ones.

## Main results

* `FurtherNotions.KirbyStack.Column.IsEnds.isGood_stage`: every stage is a ribbon diagram.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open FurtherNotions.RelativeHandlebody (spread)
open Real (sin cos)
open scoped ContDiff Topology Real

universe v u

noncomputable section

namespace FurtherNotions.KirbyStack

/-! ### The bases of a round coupon -/

/-- The angle of the point `x` of a base of a round coupon, measured from the vertical. -/
def angle (x : ℝ) : ℝ :=
  (2 * x - 1) * (π / 4)

/-- A smooth function that is the tangent of the angle near the unit interval. -/
def slope (x : ℝ) : ℝ :=
  sin (angle x) / ((1 - Real.smoothTransition ((2 * x - 1) ^ 2 - 2)) * cos (angle x) +
    Real.smoothTransition ((2 * x - 1) ^ 2 - 2))

/-- The angle of a point of the base is a smooth function. -/
theorem contDiff_angle : ContDiff ℝ ∞ angle :=
  ((contDiff_const.mul contDiff_id).sub contDiff_const).mul contDiff_const

/-- The angle has the derivative `π / 2`. -/
theorem hasDerivAt_angle (x : ℝ) : HasDerivAt angle (π / 2) x :=
  ((((hasDerivAt_id x).const_mul 2).sub_const 1).mul_const (π / 4)).congr_deriv (by ring)

/-- The cosine of the angle is positive if `(2 * x - 1) ^ 2 < 4`. -/
theorem cos_angle_pos {x : ℝ} (h : (2 * x - 1) ^ 2 < 4) : 0 < cos (angle x) := by
  have hπ := Real.pi_pos
  have h1 : |2 * x - 1| < 2 := abs_lt_of_sq_lt_sq (by linarith) two_pos.le
  obtain ⟨h2, h3⟩ := abs_lt.1 h1
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> rw [angle] <;> nlinarith

/-- For a point `x` of the unit interval the square of `2 * x - 1` is less than `2`. -/
theorem sq_lt_of_mem {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : (2 * x - 1) ^ 2 < 2 := by
  nlinarith [h.1, h.2]

/-- The denominator of the slope is positive. -/
theorem slope_den_pos (x : ℝ) :
    0 < (1 - Real.smoothTransition ((2 * x - 1) ^ 2 - 2)) * cos (angle x) +
      Real.smoothTransition ((2 * x - 1) ^ 2 - 2) := by
  have h0 := Real.smoothTransition.nonneg ((2 * x - 1) ^ 2 - 2)
  have h1 := Real.smoothTransition.le_one ((2 * x - 1) ^ 2 - 2)
  rcases lt_or_ge ((2 * x - 1) ^ 2) 3 with h | h
  · have hc := cos_angle_pos (by linarith : (2 * x - 1) ^ 2 < 4)
    have h2 := Real.smoothTransition.lt_one_of_lt_one (by linarith : (2 * x - 1) ^ 2 - 2 < 1)
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hc) h0
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num

/-- The slope is a smooth function. -/
theorem contDiff_slope : ContDiff ℝ ∞ slope := by
  have h : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition ((2 * x - 1) ^ 2 - 2) :=
    Real.smoothTransition.contDiff.comp
      ((((contDiff_const.mul contDiff_id).sub contDiff_const).pow 2).sub contDiff_const)
  exact (Real.contDiff_sin.comp contDiff_angle).div
    (((contDiff_const.sub h).mul (Real.contDiff_cos.comp contDiff_angle)).add h)
    fun x => (slope_den_pos x).ne'

/-- Near the unit interval the slope is the tangent of the angle. -/
theorem slope_eq {x : ℝ} (h : (2 * x - 1) ^ 2 ≤ 2) : slope x = Real.tan (angle x) := by
  rw [slope, Real.smoothTransition.zero_of_nonpos (by linarith), Real.tan_eq_sin_div_cos]
  ring

/-- The derivative of the slope on the unit interval. -/
theorem hasDerivAt_slope {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt slope (π / 2 / cos (angle x) ^ 2) x := by
  have hc := cos_angle_pos (by linarith [sq_lt_of_mem h] : (2 * x - 1) ^ 2 < 4)
  have h1 := (Real.hasDerivAt_tan hc.ne').comp x (hasDerivAt_angle x)
  refine (h1.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  have h2 : ContinuousAt (fun x : ℝ => (2 * x - 1) ^ 2) x := by fun_prop
  filter_upwards [h2.preimage_mem_nhds (Iio_mem_nhds (sq_lt_of_mem h))] with y hy
  exact slope_eq (le_of_lt hy)

/-- The map of the line to the unit interval is strictly increasing. -/
theorem strictMono_toUnitInterval : StrictMono toUnitInterval := fun x y h => by
  have := div_lt_div_of_pos_right (Real.arctan_strictMono h) Real.pi_pos
  simpa [toUnitInterval] using this

/-! ### The drawing of a foot -/

/-- The place of a foot of radius `1 / 8` in a slab: its horizontal coordinate, and its distances
from the bottom and the top of the slab. -/
structure Column where
  /-- The horizontal coordinate of the foot. -/
  place : ℝ
  /-- The distances from the bottom (`false`) and the top (`true`) of the slab. -/
  reach : Bool → ℝ
  lt_reach : ∀ top, 3 / 8 < reach top

namespace Column

variable (K : Column)

/-- The height of the slab. -/
def size : ℝ :=
  K.reach false + K.reach true

/-- The height of the slab is positive. -/
theorem size_pos : 0 < K.size := by
  have h1 := K.lt_reach false
  have h2 := K.lt_reach true
  rw [size]
  linarith

variable {C : Type u} {X Y : FreeMonoidalCategory (C × Bool)} (y : Leg X Y → ℝ) (l r u v : ℝ)

/-- The place of a leg far from the foot, measured from the foot, when the leg ends over the point
`y p` of the unit interval. -/
def offset (p : Leg X Y) : ℝ :=
  RelativeHandlebody.ofUnitInterval (y p) - K.place

/-- The vertical distance between the foot and the base at which a leg starts. -/
def start (p : Leg X Y) : ℝ :=
  ((1 - u) * cos (Real.arctan (8 * K.offset y p / 3)) + u) / 8

/-- The vertical distance between the foot and a point of a leg. -/
def dist (p : Leg X Y) (s : ℝ) : ℝ :=
  K.start y u p + (K.reach (side p) - K.start y u p) * if side p then s else 1 - s

/-- The drawing of the foot.  For `u = 0` its bases are round, for `u = 1` they are level.  For
`v = 0` the legs leave it radially, for `v = 1` they are vertical and the base is the interval from
`l` to `r`. -/
def stage : PlaneCoupon X Y where
  place p s := (1 - v) * toUnitInterval (K.place + K.offset y p * spread (K.dist y u p s)) + v * y p
  height p s := (K.reach false + outward (side p) * K.dist y u p s) / K.size
  across x := (1 - v) * toUnitInterval (K.place + ((1 - u) * sin (angle x) + u * slope x) / 8) +
    v * (l + (r - l) * x)
  half x := ((1 - u) * cos (angle x) + u) / 8 / K.size
  middle := K.reach false / K.size

variable {y l r u v}

/-- The vertical distance from the foot at which a leg starts is positive and at most `1 / 8`. -/
theorem start_mem (hu : u ∈ Icc (0 : ℝ) 1) (p : Leg X Y) : K.start y u p ∈ Ioc (0 : ℝ) (1 / 8) := by
  have h1 := Real.cos_arctan_pos (8 * K.offset y p / 3)
  have h2 := Real.cos_le_one (Real.arctan (8 * K.offset y p / 3))
  obtain ⟨h3, h4⟩ := hu
  rw [start]
  constructor
  · rcases h3.eq_or_lt with rfl | h3
    · norm_num
      exact h1
    · have := mul_nonneg (sub_nonneg.2 h4) h1.le
      linarith
  · nlinarith

/-- The points of a leg are at least as far from the foot as its start. -/
theorem start_le_dist (hu : u ∈ Icc (0 : ℝ) 1) (p : Leg X Y) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    K.start y u p ≤ K.dist y u p s ∧ K.dist y u p s ≤ K.reach (side p) ∧
      (K.dist y u p s = K.start y u p → s = level !(side p)) := by
  have h1 := (K.start_mem (y := y) hu p).2
  have h2 := K.lt_reach (side p)
  have h3 : 0 < K.reach (side p) - K.start y u p := by linarith
  rw [dist]
  generalize side p = b at h2 h3 ⊢
  cases b
  · simp only [Bool.false_eq_true, if_false, Bool.not_false, level, if_true]
    refine ⟨by nlinarith [hs.2], by nlinarith [hs.1], fun h => ?_⟩
    have h4 := (mul_eq_zero.1 (add_eq_left.1 h)).resolve_left h3.ne'
    linarith
  · simp only [if_true, Bool.not_true, level, Bool.false_eq_true, if_false]
    refine ⟨by nlinarith [hs.1], by nlinarith [hs.2], fun h => ?_⟩
    exact (mul_eq_zero.1 (add_eq_left.1 h)).resolve_left h3.ne'

/-- A leg ends at a face of the slab, and its other end lies on the base of the coupon. -/
theorem dist_level (p : Leg X Y) : K.dist y u p (level (side p)) = K.reach (side p) ∧
    K.dist y u p (level !(side p)) = K.start y u p := by
  rcases p with j | j <;> simp [dist, level]

/-- The vertical distance between the foot and a point of a leg is a smooth function. -/
theorem contDiff_dist (p : Leg X Y) : ContDiff ℝ ∞ (K.dist y u p) := by
  cases p
  · exact contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_id))
  · exact contDiff_const.add (contDiff_const.mul contDiff_id)

/-- The derivative of the vertical distance between the foot and a point of a leg. -/
theorem hasDerivAt_dist (p : Leg X Y) (s : ℝ) : HasDerivAt (K.dist y u p)
    (outward (side p) * (K.reach (side p) - K.start y u p)) s := by
  cases p
  · exact ((((hasDerivAt_id s).const_sub 1).const_mul _).const_add _).congr_deriv (by
      simp [outward])
  · exact (((hasDerivAt_id s).const_mul _).const_add _).congr_deriv (by simp [outward])

/-- The derivative of the height of a leg. -/
theorem hasDerivAt_height (p : Leg X Y) (s : ℝ) : HasDerivAt ((K.stage y l r u v).height p)
    ((K.reach (side p) - K.start y u p) / K.size) s :=
  ((((K.hasDerivAt_dist (y := y) (u := u) p s).const_mul _).const_add _).div_const _).congr_deriv
    (by rw [← mul_assoc, outward_mul_self, one_mul])

/-- The derivative of the horizontal coordinate of the square. -/
theorem hasDerivAt_across {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (K.stage y l r u v).across ((1 - v) * (1 / (1 + (K.place +
      ((1 - u) * sin (angle x) + u * slope x) / 8) ^ 2) / π *
        (((1 - u) * (cos (angle x) * (π / 2)) + u * (π / 2 / cos (angle x) ^ 2)) / 8)) +
          v * (r - l)) x := by
  have h1 : HasDerivAt (fun x => K.place + ((1 - u) * sin (angle x) + u * slope x) / 8)
      (((1 - u) * (cos (angle x) * (π / 2)) + u * (π / 2 / cos (angle x) ^ 2)) / 8) x :=
    ((((hasDerivAt_angle x).sin.const_mul (1 - u)).add
      ((hasDerivAt_slope hx).const_mul u)).div_const 8).const_add K.place
  have h2 : HasDerivAt (fun x => l + (r - l) * x) (r - l) x :=
    (((hasDerivAt_id x).const_mul (r - l)).const_add l).congr_deriv (mul_one _)
  exact (((hasDerivAt_toUnitInterval _).comp x h1).const_mul (1 - v)).add (h2.const_mul v)

/-- A point between two points of an interval, in a fixed ratio, lies in the interval. -/
theorem mix_mem {a b : ℝ} {x x' : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hx : x ∈ Ioo a b)
    (hx' : x' ∈ Ioo a b) : (1 - v) * x + v * x' ∈ Ioo a b := by
  obtain ⟨h1, h2⟩ := hv
  rcases h1.eq_or_lt with rfl | h1
  · simpa using hx
  · constructor
    · nlinarith [mul_le_mul_of_nonneg_left hx.1.le (sub_nonneg.2 h2),
        mul_lt_mul_of_pos_left hx'.1 h1]
    · nlinarith [mul_le_mul_of_nonneg_left hx.2.le (sub_nonneg.2 h2),
        mul_lt_mul_of_pos_left hx'.2 h1]

/-- The map of the line to the unit interval has its values strictly between zero and one. -/
theorem toUnitInterval_mem (x : ℝ) : toUnitInterval x ∈ Ioo (0 : ℝ) 1 :=
  range_toUnitInterval.subset (mem_range_self x)

/-- The places where the legs end, at the bottom and at the top of the slab. -/
structure IsEnds (y : Leg X Y → ℝ) (l r : ℝ) : Prop where
  mem : ∀ p, y p ∈ Ioo l r
  offset_lt : ∀ p, |K.offset y p| < 3 / 8
  strictMono_inl : StrictMono fun j => y (Sum.inl j)
  strictMono_inr : StrictMono fun j => y (Sum.inr j)
  left_pos : 0 < l
  lt : l < r
  right_lt : r < 1

variable {K}

/-- The legs end over points strictly between zero and one. -/
theorem IsEnds.mem_unit (hy : K.IsEnds y l r) (p : Leg X Y) : y p ∈ Ioo (0 : ℝ) 1 :=
  ⟨hy.left_pos.trans (hy.mem p).1, (hy.mem p).2.trans hy.right_lt⟩

/-- The place of a leg far from the foot is the point over which it ends. -/
theorem IsEnds.toUnitInterval_offset (hy : K.IsEnds y l r) (p : Leg X Y) :
    toUnitInterval (K.place + K.offset y p) = y p := by
  rw [offset, add_sub_cancel, RelativeHandlebody.toUnitInterval_ofUnitInterval (hy.mem_unit p)]

/-- The places of the legs far from the foot are in the order of the points over which they end. -/
theorem IsEnds.offset_lt_offset (hy : K.IsEnds y l r) {p p' : Leg X Y} (h : y p < y p') :
    K.offset y p < K.offset y p' := by
  rw [← hy.toUnitInterval_offset p, ← hy.toUnitInterval_offset p'] at h
  linarith [strictMono_toUnitInterval.lt_iff_lt.1 h]

/-- Legs on one side keep their order at every distance from the foot. -/
theorem IsEnds.place_lt (hy : K.IsEnds y l r) (hv : v ∈ Icc (0 : ℝ) 1) {p p' : Leg X Y}
    (h : y p < y p') {d : ℝ} (hd : 0 < d) :
    (1 - v) * toUnitInterval (K.place + K.offset y p * spread d) + v * y p <
      (1 - v) * toUnitInterval (K.place + K.offset y p' * spread d) + v * y p' :=
  combo_lt_combo hv (strictMono_toUnitInterval (by
    have := mul_lt_mul_of_pos_right (hy.offset_lt_offset h) (RelativeHandlebody.spread_pos hd)
    linarith)) h

/-- At every stage the horizontal coordinate of the coupon increases along its base. -/
theorem IsEnds.deriv_across_pos (hy : K.IsEnds y l r) (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < deriv (K.stage y l r u v).across x := by
  have hπ := Real.pi_pos
  have h1 := cos_angle_pos (by linarith [sq_lt_of_mem hx] : (2 * x - 1) ^ 2 < 4)
  rw [(K.hasDerivAt_across hx).deriv]
  have h2 : 0 < ((1 - u) * (cos (angle x) * (π / 2)) + u * (π / 2 / cos (angle x) ^ 2)) / 8 := by
    have h3 : 0 < cos (angle x) * (π / 2) := by positivity
    have h4 : 0 < π / 2 / cos (angle x) ^ 2 := by positivity
    have := mix_mem hu (show cos (angle x) * (π / 2) ∈ Ioo 0 (cos (angle x) * (π / 2) +
      π / 2 / cos (angle x) ^ 2) from ⟨h3, by linarith⟩) (show π / 2 / cos (angle x) ^ 2 ∈
        Ioo 0 (cos (angle x) * (π / 2) + π / 2 / cos (angle x) ^ 2) from ⟨h4, by linarith⟩)
    linarith [this.1]
  refine (mix_mem hv (b := _ + _) ⟨?_, lt_add_of_pos_right _ (sub_pos.2 hy.lt)⟩
    ⟨sub_pos.2 hy.lt, lt_add_of_pos_left _ ?_⟩).1 <;> positivity

/-- A stage is a ribbon diagram if its legs start at its bases and do not meet the square again. -/
theorem IsEnds.isGood_stage (hy : K.IsEnds y l r) (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (hatt : ∃ x : Leg X Y → ℝ, (∀ p, x p ∈ Ioo (0 : ℝ) 1) ∧
      StrictMono (fun j => x (Sum.inl j)) ∧ StrictMono (fun j => x (Sum.inr j)) ∧
      ∀ p, (K.stage y l r u v).place p (level !(side p)) = (K.stage y l r u v).across (x p) ∧
        K.start y u p = ((1 - u) * cos (angle (x p)) + u) / 8 ∧
        outward (side p) * (deriv ((K.stage y l r u v).place p) (level !(side p)) *
          deriv (K.stage y l r u v).half (x p)) ≤ 0)
    (heq : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
      (K.stage y l r u v).place p s = (K.stage y l r u v).across x →
      K.dist y u p s ≤ ((1 - u) * cos (angle x) + u) / 8 → s = level !(side p)) :
    (K.stage y l r u v).IsGood (fun j => y (Sum.inl j)) fun j => y (Sum.inr j) := by
  have hπ := Real.pi_pos
  have hsize := K.size_pos
  have hcos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < cos (angle x) := fun x hx =>
    cos_angle_pos (by linarith [sq_lt_of_mem hx])
  have hhalf : ∀ x ∈ Icc (0 : ℝ) 1, 0 < ((1 - u) * cos (angle x) + u) / 8 ∧
      ((1 - u) * cos (angle x) + u) / 8 ≤ 1 / 8 := fun x hx => by
    have h1 := hcos x hx
    have h2 := Real.cos_le_one (angle x)
    rcases hu.1.eq_or_lt with rfl | h3
    · constructor <;> linarith
    · constructor <;> nlinarith [hu.2]
  have hacross := fun x hx => hy.deriv_across_pos (x := x) hu hv hx
  have hdist := fun p => K.dist_level (y := y) (u := u) p
  obtain ⟨x, hx, hxA, hxB, hatt⟩ := hatt
  refine {
    contDiff_place := fun p => (contDiff_const.mul (contDiff_toUnitInterval.comp
      (contDiff_const.add (contDiff_const.mul (RelativeHandlebody.contDiff_spread.comp
        (K.contDiff_dist p)))))).add contDiff_const
    contDiff_height := fun p =>
      (contDiff_const.add (contDiff_const.mul (K.contDiff_dist p))).div_const _
    contDiff_across := (contDiff_const.mul (contDiff_toUnitInterval.comp (contDiff_const.add
      (((contDiff_const.mul (Real.contDiff_sin.comp contDiff_angle)).add
        (contDiff_const.mul contDiff_slope)).div_const _)))).add
          (contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_id)))
    contDiff_half := (((contDiff_const.mul (Real.contDiff_cos.comp contDiff_angle)).add
      contDiff_const).div_const _).div_const _
    deriv_across_pos := hacross
    half_pos := fun x hx => div_pos (hhalf x hx).1 hsize
    across_mem := fun x hx => mix_mem hv (toUnitInterval_mem _)
      ⟨by nlinarith [hx.1, hy.lt, hy.left_pos], by nlinarith [hx.2, hy.lt, hy.right_lt]⟩
    half_lt := fun x hx => ?_
    deriv_height_pos := fun p s _ => ?_
    place_mem := fun p s _ => mix_mem hv (toUnitInterval_mem _) (hy.mem_unit p)
    height_free := fun p => ?_
    height_side := fun p s hs => ?_
    eq_of_curve_eq := fun p p' hpp s hs s' hs' e1 e2 => ?_
    exists_attached := ⟨x, hx, hxA, hxB, fun p => ?_⟩
    eq_level := fun p s hs x hx e h => heq p s hs x hx e ?_
    place_free := fun p => ?_ }
  · have h1 := (hhalf x hx).2
    have h2 := K.lt_reach false
    have h3 := K.lt_reach true
    refine ⟨div_lt_div_of_pos_right (by linarith) hsize, ?_⟩
    show K.reach false / K.size + _ / K.size < 1
    rw [← add_div, div_lt_one hsize, size]
    linarith
  · rw [(K.hasDerivAt_height p s).deriv]
    have h1 := (K.start_mem (y := y) hu p).2
    have h2 := K.lt_reach (side p)
    exact div_pos (by linarith) hsize
  · show (_ + _ * K.dist y u p (level (side p))) / K.size = _
    rw [(hdist p).1]
    cases side p
    · simp [outward, level]
    · simp only [outward, level, if_true, one_mul]
      exact div_self hsize.ne'
  · show 0 < outward (side p) * ((_ + _) / K.size - K.reach false / K.size)
    rw [← sub_div, add_sub_cancel_left, ← mul_div_assoc, ← mul_assoc, outward_mul_self, one_mul]
    exact div_pos ((K.start_mem hu p).1.trans_le (K.start_le_dist hu p hs).1) hsize
  · have h1 : K.dist y u p s = K.dist y u p' s' := by
      have h2 := (div_left_inj' hsize.ne').1 e2
      rw [← hpp] at h2
      have h3 := add_left_cancel h2
      have h4 := congrArg (outward (side p) * ·) h3
      simpa only [← mul_assoc, outward_mul_self, one_mul] using h4
    have hd : 0 < K.dist y u p s := (K.start_mem hu p).1.trans_le (K.start_le_dist hu p hs).1
    have h3 : y p = y p' := by
      rcases lt_trichotomy (y p) (y p') with h | h | h
      · refine absurd ?_ (hy.place_lt hv h hd).ne
        conv_rhs => rw [h1]
        exact e1
      · exact h
      · refine absurd ?_ (hy.place_lt hv h hd).ne'
        conv_rhs => rw [h1]
        exact e1
    rcases p with j | j <;> rcases p' with j' | j'
    · rw [hy.strictMono_inl.injective h3]
    · exact absurd hpp (by simp [side])
    · exact absurd hpp (by simp [side])
    · rw [hy.strictMono_inr.injective h3]
  · obtain ⟨h1, h2, h3⟩ := hatt p
    refine ⟨h1, ?_, h3.trans_lt (mul_pos ?_ (hacross _ (Ioo_subset_Icc_self (hx p))))⟩
    · show (_ + _ * K.dist y u p (level !(side p))) / K.size = _ / _ + _ * (_ / _)
      rw [(hdist p).2, h2, add_div, mul_div_assoc]
    · rw [(K.hasDerivAt_height p _).deriv]
      have h1 := (K.start_mem (y := y) hu p).2
      have h2 := K.lt_reach (side p)
      exact div_pos (by linarith) hsize
  · have h1 : 0 ≤ K.dist y u p s := ((K.start_mem hu p).1.trans_le (K.start_le_dist hu p hs).1).le
    have h2 : |(K.stage y l r u v).height p s - (K.stage y l r u v).middle| =
        K.dist y u p s / K.size := by
      show |(_ + _) / K.size - K.reach false / K.size| = _
      rw [← sub_div, add_sub_cancel_left, abs_div, abs_mul, abs_of_nonneg h1, abs_of_pos hsize]
      cases side p <;> simp [outward]
    rw [h2] at h
    exact (div_le_div_iff_of_pos_right hsize).1 h
  · have h1 : ∀ᶠ s in 𝓝 (level (side p)), 3 / 8 < K.dist y u p s :=
      (K.contDiff_dist p).continuous.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds ((K.lt_reach _).trans_eq (hdist p).1.symm))
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1] with s hs
    have h2 : (K.stage y l r u v).place p s = y p := by
      show (1 - v) * toUnitInterval (_ + _ * spread _) + v * y p = y p
      rw [RelativeHandlebody.spread_of_ge (le_of_lt hs), mul_one, hy.toUnitInterval_offset]
      ring
    rw [h2]
    cases p <;> rfl

/-! ### The two families -/

/-- The slope of a leg at the foot. -/
def legSlope (K : Column) (y : Leg X Y → ℝ) (p : Leg X Y) : ℝ :=
  8 * K.offset y p / 3

/-- The slope of a leg at the foot is less than one in absolute value. -/
theorem IsEnds.abs_legSlope_lt (hy : K.IsEnds y l r) (p : Leg X Y) : |K.legSlope y p| < 1 := by
  have h := abs_lt.1 (hy.offset_lt p)
  rw [legSlope, abs_lt]
  constructor <;> linarith [h.1, h.2]

/-- The point of the base where a leg with a given slope starts. -/
def legPoint (m : ℝ) : ℝ :=
  1 / 2 + 2 / π * Real.arctan m

/-- A leg with the slope `m` starts at the angle whose tangent is `m`. -/
theorem angle_legPoint (m : ℝ) : angle (legPoint m) = Real.arctan m := by
  have := Real.pi_pos.ne'
  rw [angle, legPoint]
  field_simp
  ring

/-- A leg with a larger slope starts further to the right. -/
theorem strictMono_legPoint : StrictMono legPoint := fun m m' h => by
  have h1 := Real.arctan_strictMono h
  have h2 : 0 < 2 / π := by positivity
  exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left h1 h2)

/-- A leg whose slope is less than one in absolute value starts at an inner point of the base. -/
theorem legPoint_mem {m : ℝ} (h : |m| < 1) : legPoint m ∈ Ioo (0 : ℝ) 1 := by
  have hπ := Real.pi_pos.ne'
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have e1 : legPoint 1 = 1 := by
    rw [legPoint, Real.arctan_one]
    field_simp
    norm_num
  have e0 : legPoint (-1) = 0 := by
    rw [legPoint, Real.arctan_neg, Real.arctan_one]
    field_simp
    norm_num
  exact ⟨e0 ▸ strictMono_legPoint h1, e1 ▸ strictMono_legPoint h2⟩

/-- **The round bases become level** while the legs stay on their rays. -/
theorem IsEnds.isGood_stage_zero (hy : K.IsEnds y l r) (hu : u ∈ Icc (0 : ℝ) 1) :
    (K.stage y l r u 0).IsGood (fun j => y (Sum.inl j)) fun j => y (Sum.inr j) := by
  have hπ := Real.pi_pos
  have hslope : ∀ {p p' : Leg X Y}, y p < y p' → K.legSlope y p < K.legSlope y p' := fun h => by
    have := hy.offset_lt_offset h
    rw [legSlope, legSlope]
    linarith
  have hspread : ∀ {p : Leg X Y} {d : ℝ}, d ≤ 1 / 4 →
      K.offset y p * spread d = K.legSlope y p * d := fun h => by
    rw [RelativeHandlebody.spread_of_le h, legSlope]
    ring
  have hsin : ∀ m, sin (Real.arctan m) = m * cos (Real.arctan m) := fun m => by
    rw [Real.sin_arctan, Real.cos_arctan]
    ring
  refine hy.isGood_stage hu (left_mem_Icc.2 zero_le_one) ⟨fun p => legPoint (K.legSlope y p),
    fun p => legPoint_mem (hy.abs_legSlope_lt p),
    fun i j h => strictMono_legPoint (hslope (hy.strictMono_inl h)),
    fun i j h => strictMono_legPoint (hslope (hy.strictMono_inr h)), fun p => ⟨?_, ?_, ?_⟩⟩ ?_
  · have h1 := (K.start_mem (y := y) hu p).2
    have h2 := sq_lt_of_mem (Ioo_subset_Icc_self (legPoint_mem (hy.abs_legSlope_lt p)))
    show (1 - 0) * toUnitInterval (_ + _ * spread (K.dist y u p (level !(side p)))) + 0 * _ =
      (1 - 0) * toUnitInterval _ + 0 * _
    rw [(K.dist_level p).2, hspread (by linarith), slope_eq h2.le, angle_legPoint, Real.tan_arctan,
      hsin, start, legSlope]
    ring_nf
  · rw [angle_legPoint, start, legSlope]
  · have h1 := (K.start_mem (y := y) hu p).2
    have h2 := K.lt_reach (side p)
    have h3 : HasDerivAt ((K.stage y l r u 0).place p) (1 / (1 + (K.place + K.legSlope y p *
        K.start y u p) ^ 2) / π * (K.legSlope y p *
          (outward (side p) * (K.reach (side p) - K.start y u p)))) (level !(side p)) := by
      have h4 := ((K.hasDerivAt_dist (y := y) (u := u) p (level !(side p))).const_mul
        (K.legSlope y p)).const_add K.place
      have h5 := (hasDerivAt_toUnitInterval _).comp (level !(side p)) h4
      rw [(K.dist_level p).2] at h5
      refine h5.congr_of_eventuallyEq ?_
      have h6 : ∀ᶠ s in 𝓝 (level !(side p)), K.dist y u p s < 1 / 4 :=
        (K.contDiff_dist p).continuous.continuousAt.preimage_mem_nhds
          (Iio_mem_nhds ((K.dist_level p).2.trans_lt (by linarith)))
      filter_upwards [h6] with s hs
      show (1 - 0) * toUnitInterval (_ + _ * spread _) + 0 * _ = _
      rw [hspread (le_of_lt hs), sub_zero, one_mul, zero_mul, add_zero]
      rfl
    have h4 : HasDerivAt (K.stage y l r u 0).half
        ((1 - u) * (-sin (angle (legPoint (K.legSlope y p))) * (π / 2)) / 8 / K.size)
          (legPoint (K.legSlope y p)) :=
      ((((hasDerivAt_angle _).cos.const_mul (1 - u)).add_const u).div_const 8).div_const K.size
    rw [h3.deriv, h4.deriv, angle_legPoint, hsin]
    have hsize := K.size_pos
    have hc := Real.cos_arctan_pos (K.legSlope y p)
    have e : outward (side p) * (1 / (1 + (K.place + K.legSlope y p * K.start y u p) ^ 2) / π *
        (K.legSlope y p * (outward (side p) * (K.reach (side p) - K.start y u p))) *
          ((1 - u) * (-(K.legSlope y p * cos (Real.arctan (K.legSlope y p))) * (π / 2)) / 8 /
            K.size)) = -((outward (side p) * outward (side p)) * (K.legSlope y p ^ 2 * (1 - u) *
              (1 / (1 + (K.place + K.legSlope y p * K.start y u p) ^ 2) / π *
                (K.reach (side p) - K.start y u p) * cos (Real.arctan (K.legSlope y p)) *
                  (π / 2) / 8 / K.size))) := by ring
    rw [e, outward_mul_self, one_mul, neg_nonpos]
    have h5 : 0 < K.reach (side p) - K.start y u p := by linarith
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.2 hu.2)) (by positivity)
  · intro p s hs x hx e h
    have h0 := sq_lt_of_mem hx
    have hcx := cos_angle_pos (by linarith : (2 * x - 1) ^ 2 < 4)
    have hcx1 := Real.cos_le_one (angle x)
    have hc := Real.cos_arctan_pos (K.legSlope y p)
    obtain ⟨h1, -, h3⟩ := K.start_le_dist (y := y) hu p hs
    refine h3 (h1.antisymm' (not_lt.1 fun hlt => ?_))
    set d := K.dist y u p s with hd
    set m := K.legSlope y p with hm
    have h4 : d ≤ 1 / 8 := h.trans (by nlinarith [hu.1, hu.2])
    -- the two points have the same place
    have e1 : m * d = ((1 - u) * sin (angle x) + u * Real.tan (angle x)) / 8 := by
      change (1 - 0) * toUnitInterval (_ + _ * spread d) + 0 * _ =
        (1 - 0) * toUnitInterval _ + 0 * _ at e
      rw [hspread (by linarith), slope_eq h0.le, sub_zero, one_mul, one_mul, zero_mul, zero_mul,
        add_zero, add_zero] at e
      exact add_left_cancel (toUnitInterval_injective e)
    have e2 : K.start y u p = ((1 - u) * cos (Real.arctan m) + u) / 8 := by rw [start, hm, legSlope]
    have hb : cos (Real.arctan m) ^ 2 * (1 + m ^ 2) = 1 := by
      rw [Real.cos_sq_arctan, one_div_mul_cancel]
      positivity
    set a := cos (angle x)
    set b := cos (Real.arctan m)
    have ha := Real.sin_sq_add_cos_sq (angle x)
    have hab : b < a := by
      have h5 : (1 - u) * b < (1 - u) * a := by linarith
      exact lt_of_mul_lt_mul_left h5 (sub_nonneg.2 hu.2)
    have hab2 : b ^ 2 < a ^ 2 := pow_lt_pow_left₀ hab hc.le two_ne_zero
    have h6 : |sin (angle x)| ≤ |m * b| := sq_le_sq.1 (by nlinarith)
    have h7 : |Real.tan (angle x)| ≤ |m| := by
      refine sq_le_sq.1 ?_
      rw [Real.tan_eq_sin_div_cos, div_pow, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg m]
    have h8 : |m| * d ≤ |m| * K.start y u p := by
      have h9 : |m| * d = |((1 - u) * sin (angle x) + u * Real.tan (angle x)) / 8| := by
        rw [← e1, abs_mul, abs_of_pos ((K.start_mem hu p).1.trans_le h1)]
      have h10 := abs_add_le ((1 - u) * sin (angle x)) (u * Real.tan (angle x))
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2), abs_of_nonneg hu.1] at h10
      rw [abs_mul, abs_of_pos hc] at h6
      rw [h9, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), e2]
      have h11 := mul_le_mul_of_nonneg_left h6 (sub_nonneg.2 hu.2)
      have h12 := mul_le_mul_of_nonneg_left h7 hu.1
      linarith
    have h13 : m = 0 := by
      by_contra hm0
      exact (le_of_mul_le_mul_left h8 (abs_pos.2 hm0)).not_gt hlt
    rw [h13] at hb
    nlinarith

/-- **The legs become vertical**, and the level base an interval. -/
theorem IsEnds.isGood_stage_one (hy : K.IsEnds y l r) (hv : v ∈ Icc (0 : ℝ) 1) :
    (K.stage y l r 1 v).IsGood (fun j => y (Sum.inl j)) fun j => y (Sum.inr j) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hstart : ∀ p : Leg X Y, K.start y 1 p = 1 / 8 := fun p => by simp [start]
  have hcont : ContinuousOn (K.stage y l r 1 v).across (Icc 0 1) := fun x hx =>
    (K.hasDerivAt_across hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (K.stage y l r 1 v).across (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont fun x hx =>
      hy.deriv_across_pos h1 hv (interior_subset hx)
  have hplace : ∀ p, (K.stage y l r 1 v).place p (level !(side p)) =
      (1 - v) * toUnitInterval (K.place + K.offset y p * spread (1 / 8)) + v * y p := fun p => by
    show (1 - v) * toUnitInterval (_ + _ * spread (K.dist y 1 p (level !(side p)))) + _ = _
    rw [(K.dist_level p).2, hstart]
  have hends : (K.stage y l r 1 v).across 0 = (1 - v) * toUnitInterval (K.place - 1 / 8) + v * l ∧
      (K.stage y l r 1 v).across 1 = (1 - v) * toUnitInterval (K.place + 1 / 8) + v * r := by
    have e1 : slope 1 = 1 := by
      rw [slope_eq (by norm_num), angle, show (2 * 1 - 1) * (π / 4) = π / 4 by ring,
        Real.tan_pi_div_four]
    have e0 : slope 0 = -1 := by
      rw [slope_eq (by norm_num), angle, show (2 * 0 - 1) * (π / 4) = -(π / 4) by ring,
        Real.tan_neg, Real.tan_pi_div_four]
    constructor
    · show (1 - v) * toUnitInterval (_ + (_ + 1 * slope 0) / 8) + _ = _
      rw [e0]
      ring_nf
    · show (1 - v) * toUnitInterval (_ + (_ + 1 * slope 1) / 8) + _ = _
      rw [e1]
      ring_nf
  have hex : ∀ p, ∃ x ∈ Ioo (0 : ℝ) 1,
      (K.stage y l r 1 v).across x = (K.stage y l r 1 v).place p (level !(side p)) := fun p => by
    refine intermediate_value_Ioo zero_le_one hcont ?_
    obtain ⟨h2, h3⟩ := abs_lt.1 (hy.abs_legSlope_lt p)
    have h4 : K.offset y p * spread (1 / 8) = K.legSlope y p / 8 := by
      rw [RelativeHandlebody.spread_of_le (by norm_num), legSlope]
      ring
    rw [hends.1, hends.2, hplace, h4]
    exact ⟨combo_lt_combo hv (strictMono_toUnitInterval (by linarith)) (hy.mem p).1,
      combo_lt_combo hv (strictMono_toUnitInterval (by linarith)) (hy.mem p).2⟩
  choose x hx hxp using hex
  have hlt : ∀ {p p' : Leg X Y}, y p < y p' → x p < x p' := fun h => by
    refine (hmono.lt_iff_lt (Ioo_subset_Icc_self (hx _)) (Ioo_subset_Icc_self (hx _))).1 ?_
    rw [hxp, hxp, hplace, hplace]
    exact hy.place_lt hv h (by norm_num)
  refine hy.isGood_stage h1 hv ⟨x, hx, fun i j h => hlt (hy.strictMono_inl h),
    fun i j h => hlt (hy.strictMono_inr h), fun p => ⟨(hxp p).symm, by simp [start], ?_⟩⟩ ?_
  · have e : (K.stage y l r 1 v).half = fun _ => 1 / 8 / K.size := by
      funext x
      simp [stage]
    rw [e, deriv_const, mul_zero, mul_zero]
  · intro p s hs x hx _ h
    obtain ⟨h2, -, h3⟩ := K.start_le_dist (y := y) h1 p hs
    refine h3 (h2.antisymm' ?_)
    rw [hstart]
    simpa using h

end Column

end FurtherNotions.KirbyStack

end
