/-
Coordinates of a box round a foot in which the coupon is a rectangle.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.ShellFrames
import Canon.Lemmas.RibbonGraph.Det3
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# A box round a foot

The coupon in a foot of a 1-handle is bounded by vertical lines and by arcs of a circle.  A box
round it has coordinates in which it is a rectangle.  They change only the heights, and they do not
change them above, below and beside the coupon.

## Main definitions

* `FurtherNotions.RelativeHandlebody.boxHeight`: the height of a point.
* `FurtherNotions.RelativeHandlebody.footBoxPoint`: the point with given coordinates.
* `FurtherNotions.RelativeHandlebody.footBox`: the box in the cube of a picture.

## Main results

* `FurtherNotions.RelativeHandlebody.det3_fderiv_footBox_pos`: the coordinates preserve the orientation.
* `FurtherNotions.RelativeHandlebody.contDiff_boxCoordinates`: all points of space have coordinates,
  which depend smoothly on the point.
-/

open Set Function RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- A number `u` up to `1 / 2`, and `13 / 25` for large `u`. -/
def cappedSquare (u : ℝ) : ℝ :=
  u + smoothStep (1 / 2) (13 / 25) u * (13 / 25 - u)

/-- The height of the unit circle over the place `x` near the centre, which is continued by a
constant. -/
def arcHeight (x : ℝ) : ℝ :=
  √(1 - cappedSquare (x ^ 2))

/-- The height of the point over the place `x` with the coordinate `z`. -/
def boxHeight (x z : ℝ) : ℝ :=
  z * (arcHeight x + smoothStep 1 (11 / 10) (z ^ 2) * (1 - arcHeight x))

/-- The capped square is a smooth function. -/
theorem contDiff_cappedSquare : ContDiff ℝ ∞ cappedSquare :=
  contDiff_id.add ((contDiff_smoothStep _ _).mul (contDiff_const.sub contDiff_id))

/-- Up to `1 / 2` the capped square is the number itself. -/
theorem cappedSquare_eq_self {u : ℝ} (hu : u ≤ 1 / 2) : cappedSquare u = u := by
  rw [cappedSquare, smoothStep_of_le (by norm_num) hu, zero_mul, add_zero]

/-- From `13 / 25` on the capped square is constant. -/
theorem cappedSquare_eq_const {u : ℝ} (hu : 13 / 25 ≤ u) : cappedSquare u = 13 / 25 := by
  rw [cappedSquare, smoothStep_of_ge (by norm_num) hu]
  ring

/-- The capped square is at most `13 / 25`. -/
theorem cappedSquare_le (u : ℝ) : cappedSquare u ≤ 13 / 25 := by
  rcases le_total (13 / 25) u with hu | hu
  · exact (cappedSquare_eq_const hu).le
  · have := mul_le_mul_of_nonneg_right (smoothStep_le_one (1 / 2) (13 / 25) u) (sub_nonneg.2 hu)
    rw [cappedSquare]
    linarith

/-- The capped square is monotone. -/
theorem monotone_cappedSquare : Monotone cappedSquare := by
  refine monotone_of_deriv_nonneg (contDiff_cappedSquare.differentiable (by simp)) fun u => ?_
  rcases le_or_gt u (13 / 25) with hu | hu
  · have h1 := ((contDiff_smoothStep (1 / 2) (13 / 25)).differentiable (by simp) u).hasDerivAt
    have h2 : HasDerivAt cappedSquare _ u :=
      (hasDerivAt_id u).add (h1.mul ((hasDerivAt_id u).const_sub (13 / 25)))
    rw [h2.deriv]
    have h3 := mul_nonneg (deriv_smoothStep_nonneg (a := 1 / 2) (b := 13 / 25) (by norm_num) u)
      (sub_nonneg.2 hu)
    have h4 := smoothStep_le_one (1 / 2) (13 / 25) u
    linarith
  · have h1 : cappedSquare =ᶠ[nhds u] fun _ => 13 / 25 := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      exact cappedSquare_eq_const (le_of_lt hv)
    rw [h1.deriv_eq, deriv_const]

/-- The capped square is less than one. -/
theorem one_sub_cappedSquare_pos (u : ℝ) : 0 < 1 - cappedSquare u := by
  linarith [cappedSquare_le u]

/-- The height of the arc is a smooth function of the place. -/
theorem contDiff_arcHeight : ContDiff ℝ ∞ arcHeight :=
  ContDiff.sqrt (contDiff_const.sub (contDiff_cappedSquare.comp (contDiff_id.pow 2)))
    fun _ => (one_sub_cappedSquare_pos _).ne'

/-- The height of the arc is positive. -/
theorem arcHeight_pos (x : ℝ) : 0 < arcHeight x :=
  Real.sqrt_pos.2 (one_sub_cappedSquare_pos _)

/-- The height of the arc is at most one. -/
theorem arcHeight_le_one (x : ℝ) : arcHeight x ≤ 1 := by
  have h1 := monotone_cappedSquare (sq_nonneg x)
  rw [cappedSquare_eq_self (u := 0) (by norm_num)] at h1
  exact Real.sqrt_le_one.2 (by linarith)

/-- Near the centre the height of the arc is that of the unit circle. -/
theorem arcHeight_of_sq_le {x : ℝ} (hx : x ^ 2 ≤ 1 / 2) : arcHeight x = √(1 - x ^ 2) := by
  rw [arcHeight, cappedSquare_eq_self hx]

/-- The height of the arc over the centre is one. -/
theorem arcHeight_zero : arcHeight 0 = 1 := by
  rw [arcHeight_of_sq_le (by norm_num)]
  norm_num

/-- Away from the centre the height of the arc is constant. -/
theorem arcHeight_of_le_sq {x : ℝ} (hx : 13 / 25 ≤ x ^ 2) : arcHeight x = √(12 / 25) := by
  rw [arcHeight, cappedSquare_eq_const hx]
  norm_num

/-- The height falls from the middle to the sides. -/
theorem mul_deriv_arcHeight_nonpos (x : ℝ) : x * deriv arcHeight x ≤ 0 := by
  have h1 := (contDiff_cappedSquare.differentiable (by simp) (x ^ 2)).hasDerivAt
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h3 : HasDerivAt arcHeight (-(deriv cappedSquare (x ^ 2) * (2 * x)) / (2 * arcHeight x)) x :=
    ((HasDerivAt.comp (h := fun x : ℝ => x ^ 2) x h1 h2).const_sub 1).sqrt
      (one_sub_cappedSquare_pos (x ^ 2)).ne'
  rw [h3.deriv]
  have h4 : 0 ≤ deriv cappedSquare (x ^ 2) := monotone_cappedSquare.deriv_nonneg
  have h5 := arcHeight_pos x
  have h6 : x * (-(deriv cappedSquare (x ^ 2) * (2 * x)) / (2 * arcHeight x)) =
      -(deriv cappedSquare (x ^ 2) * x ^ 2 / arcHeight x) := by
    field_simp
  rw [h6]
  exact neg_nonpos.2 (by positivity)

/-- Away from the centre the derivative of the height of the arc is zero. -/
theorem deriv_arcHeight_of_lt_sq {x : ℝ} (hx : 13 / 25 < x ^ 2) : deriv arcHeight x = 0 := by
  have h : arcHeight =ᶠ[𝓝 x] fun _ => √(12 / 25) := by
    filter_upwards [(continuous_pow 2).continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact arcHeight_of_le_sq hy.le
  rw [h.deriv_eq, deriv_const]

/-- The height of a point of the box depends smoothly on its place and its coordinate. -/
theorem contDiff_boxHeight : ContDiff ℝ ∞ fun p : ℝ × ℝ => boxHeight p.1 p.2 :=
  contDiff_snd.mul ((contDiff_arcHeight.comp contDiff_fst).add
    (((contDiff_smoothStep _ _).comp (contDiff_snd.pow 2)).mul
      (contDiff_const.sub (contDiff_arcHeight.comp contDiff_fst))))

/-- At the heights of the coupon the coordinate is the ratio of the heights. -/
theorem boxHeight_of_sq_le {z : ℝ} (hz : z ^ 2 ≤ 1) (x : ℝ) :
    boxHeight x z = z * arcHeight x := by
  rw [boxHeight, smoothStep_of_le (by norm_num) hz, zero_mul, add_zero]

/-- Above and below the coupon the coordinate is the height. -/
theorem boxHeight_of_le_sq {z : ℝ} (hz : 11 / 10 ≤ z ^ 2) (x : ℝ) : boxHeight x z = z := by
  rw [boxHeight, smoothStep_of_ge (by norm_num) hz]
  ring

/-- In the middle the coordinate is the height. -/
theorem boxHeight_zero (z : ℝ) : boxHeight 0 z = z := by
  rw [boxHeight, arcHeight_zero]
  ring

/-- The derivative of the height. -/
theorem exists_hasDerivAt_boxHeight {x z : ℝ → ℝ} {x' z' s : ℝ} (hx : HasDerivAt x x' s)
    (hz : HasDerivAt z z' s) : ∃ c > 0, HasDerivAt (fun s => boxHeight (x s) (z s))
      (c * z' + (1 - smoothStep 1 (11 / 10) (z s ^ 2)) * z s * (x' * deriv arcHeight (x s))) s := by
  have h1 := ((contDiff_arcHeight.differentiable (by simp)) (x s)).hasDerivAt.comp s hx
  have h2 := ((contDiff_smoothStep 1 (11 / 10)).differentiable (by simp) (z s ^ 2)).hasDerivAt.comp
    s (hz.pow 2)
  have h3 := hz.mul (h1.add (h2.mul (h1.const_sub 1)))
  have h4 := arcHeight_pos (x s)
  have h5 := sub_nonneg.2 (arcHeight_le_one (x s))
  have h6 := smoothStep_nonneg 1 (11 / 10) (z s ^ 2)
  have h8 := deriv_smoothStep_nonneg (a := 1) (b := 11 / 10) (by norm_num) (z s ^ 2)
  refine ⟨arcHeight (x s) + smoothStep 1 (11 / 10) (z s ^ 2) * (1 - arcHeight (x s)) +
    2 * z s ^ 2 * (deriv (smoothStep 1 (11 / 10)) (z s ^ 2) * (1 - arcHeight (x s))),
    by positivity, h3.congr_deriv ?_⟩
  simp
  ring

/-- The height of a point of the box increases with its coordinate. -/
theorem strictMono_boxHeight (x : ℝ) : StrictMono (boxHeight x) := by
  refine strictMono_of_deriv_pos fun z => ?_
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_boxHeight (hasDerivAt_const z x) (hasDerivAt_id' z)
  rw [h.deriv]
  simpa using hc

/-- A point of the box is at most as high as its coordinate. -/
theorem abs_boxHeight_le (x z : ℝ) : |boxHeight x z| ≤ |z| := by
  have h4 := arcHeight_pos x
  have h5 := arcHeight_le_one x
  have h6 := mul_nonneg (smoothStep_nonneg 1 (11 / 10) (z ^ 2)) (sub_nonneg.2 h5)
  have h7 := mul_le_mul_of_nonneg_right (smoothStep_le_one 1 (11 / 10) (z ^ 2)) (sub_nonneg.2 h5)
  rw [boxHeight, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg z) (abs_le.2 ⟨by linarith, by linarith⟩)

/-! ### The box -/

/-- The point of the box with the coordinates `q`: the depth, the place and the height. -/
def footBoxPoint (q : ℝ × ℝ × ℝ) : Space :=
  !₂[141 / 100 * (2 * q.2.1 - 1), 3 / 20 * (1 - 2 * q.1),
    boxHeight (141 / 100 * (2 * q.2.1 - 1)) (141 / 100 * (2 * q.2.2 - 1))]

/-- The box round the point `p`, enlarged by the factor `r`, in the cube of the picture. -/
def footBox (h : ℝ) (p : Space) (r : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  toCube h (p + r • footBoxPoint q)

/-- The point of the box depends smoothly on its coordinates. -/
theorem contDiff_footBoxPoint : ContDiff ℝ ∞ footBoxPoint := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.mul ((contDiff_const.mul contDiff_snd.fst).sub contDiff_const)
  · exact contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_fst))
  · exact contDiff_boxHeight.comp
      ((contDiff_const.mul ((contDiff_const.mul contDiff_snd.fst).sub contDiff_const)).prodMk
        (contDiff_const.mul ((contDiff_const.mul contDiff_snd.snd).sub contDiff_const)))

/-- The coordinates of a point of the box are unique. -/
theorem injective_footBoxPoint : Injective footBoxPoint := fun q q' e => by
  have e0 : 141 / 100 * (2 * q.2.1 - 1) = 141 / 100 * (2 * q'.2.1 - 1) :=
    congrArg (fun v : Space => v 0) e
  have e1 : 3 / 20 * (1 - 2 * q.1) = 3 / 20 * (1 - 2 * q'.1) := congrArg (fun v : Space => v 1) e
  have e2 : boxHeight (141 / 100 * (2 * q.2.1 - 1)) (141 / 100 * (2 * q.2.2 - 1)) =
    boxHeight (141 / 100 * (2 * q'.2.1 - 1)) (141 / 100 * (2 * q'.2.2 - 1)) :=
    congrArg (fun v : Space => v 2) e
  rw [e0] at e2
  have e3 := (strictMono_boxHeight _).injective e2
  exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))

/-- The box lies in the ball of the foot. -/
theorem norm_footBoxPoint_lt {q : ℝ × ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    ‖footBoxPoint q‖ < 2 := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hq
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4 h5 h6
  have h7 := sq_le_sq.2 (abs_boxHeight_le (141 / 100 * (2 * q.2.1 - 1))
    (141 / 100 * (2 * q.2.2 - 1)))
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' two_pos, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  show (141 / 100 * (2 * q.2.1 - 1)) ^ 2 + (3 / 20 * (1 - 2 * q.1)) ^ 2 +
    boxHeight (141 / 100 * (2 * q.2.1 - 1)) (141 / 100 * (2 * q.2.2 - 1)) ^ 2 < 2 ^ 2
  nlinarith

/-- The box in the cube of the picture depends smoothly on the coordinates. -/
theorem contDiff_footBox (h : ℝ) (p : Space) (r : ℝ) : ContDiff ℝ ∞ (footBox h p r) :=
  (contDiff_toCube h).comp (contDiff_const.add (contDiff_footBoxPoint.const_smul r))

/-- The coordinates of a point of the box in the cube of the picture are unique. -/
theorem injective_footBox {h : ℝ} (hh : 0 < h) (p : Space) {r : ℝ} (hr : r ≠ 0) :
    Injective (footBox h p r) := fun q q' e => by
  have h1 := congrArg (fromCube h) e
  rw [footBox, footBox, fromCube_toCube hh, fromCube_toCube hh, add_right_inj] at h1
  exact injective_footBoxPoint (smul_right_injective _ hr h1)

/-- **The coordinates preserve the orientation.** -/
theorem det3_fderiv_footBox_pos {h : ℝ} (hh : 0 < h) (p : Space) {r : ℝ} (hr : 0 < r)
    (q : ℝ × ℝ × ℝ) : 0 < det3 (fderiv ℝ (footBox h p r) q (1, 0, 0))
      (fderiv ℝ (footBox h p r) q (0, 1, 0)) (fderiv ℝ (footBox h p r) q (0, 0, 1)) := by
  obtain ⟨y, x, t⟩ := q
  have hΦ := ((contDiff_footBox h p r).differentiable (by simp) (y, x, t)).hasFDerivAt
  have hid : ∀ s : ℝ, HasDerivAt (fun s : ℝ => 141 / 100 * (2 * s - 1)) (141 / 50) s := fun s => by
    refine ((((hasDerivAt_id s).const_mul 2).sub_const 1).const_mul (141 / 100)).congr_deriv ?_
    norm_num
  have hid' : HasDerivAt (fun s : ℝ => 3 / 20 * (1 - 2 * s)) (-(3 / 10)) y := by
    refine ((((hasDerivAt_id y).const_mul 2).const_sub 1).const_mul (3 / 20)).congr_deriv ?_
    norm_num
  have hU : ∀ a, ∃ u > 0, HasDerivAt toUnitInterval u a := fun a =>
    ⟨_, by positivity, hasDerivAt_toUnitInterval a⟩
  have e : ∀ y x t, footBox h p r (y, x, t) =
      (toUnitInterval (-(p 1 + r * (3 / 20 * (1 - 2 * y)))),
        toUnitInterval (p 0 + r * (141 / 100 * (2 * x - 1))),
        (p 2 + r * boxHeight (141 / 100 * (2 * x - 1)) (141 / 100 * (2 * t - 1)) + 1) / (h + 2)) :=
    fun _ _ _ => rfl
  have c1 := hΦ.comp_hasDerivAt (f := fun s => (s, x, t)) y
    ((hasDerivAt_id y).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_const y t)))
  have c2 := hΦ.comp_hasDerivAt (f := fun s => (y, s, t)) x
    ((hasDerivAt_const x y).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x t)))
  have c3 := hΦ.comp_hasDerivAt (f := fun s => (y, x, s)) t
    ((hasDerivAt_const t y).prodMk ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)))
  simp only [comp_def, e] at c1 c2 c3
  obtain ⟨u, hu, hu'⟩ := hU (-(p 1 + r * (3 / 20 * (1 - 2 * y))))
  obtain ⟨v, hv, hv'⟩ := hU (p 0 + r * (141 / 100 * (2 * x - 1)))
  obtain ⟨a, -, hab⟩ := exists_hasDerivAt_boxHeight (hid x)
    (hasDerivAt_const x (141 / 100 * (2 * t - 1)))
  obtain ⟨c, hc, hcb⟩ := exists_hasDerivAt_boxHeight
    (hasDerivAt_const t (141 / 100 * (2 * x - 1))) (hid t)
  have g1 : HasDerivAt (fun s => toUnitInterval (-(p 1 + r * (3 / 20 * (1 - 2 * s)))))
      (u * -(r * -(3 / 10))) y :=
    HasDerivAt.comp (h := fun s => -(p 1 + r * (3 / 20 * (1 - 2 * s)))) y hu'
      ((hid'.const_mul r).const_add (p 1)).fun_neg
  have f1 := c1.unique (g1.prodMk ((hasDerivAt_const y _).prodMk (hasDerivAt_const y _)))
  have f2 := c2.unique ((hasDerivAt_const x _).prodMk
    ((hv'.comp x (((hid x).const_mul r).const_add (p 0))).prodMk
      ((((hab.const_mul r).const_add (p 2)).add_const 1).div_const (h + 2))))
  have f3 := c3.unique ((hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk
    ((((hcb.const_mul r).const_add (p 2)).add_const 1).div_const (h + 2))))
  rw [f1, f2, f3]
  have key : 0 < u * (r * (3 / 10)) *
      (v * (r * (141 / 50)) * (r * (c * (141 / 50)) / (h + 2))) := by
    positivity
  refine lt_of_lt_of_eq key ?_
  simp only [det3]
  ring

/-! ### Space in the coordinates of the box -/

/-- Over every place all heights occur. -/
theorem surjective_boxHeight (x : ℝ) : Surjective (boxHeight x) := fun w => by
  have h1 : ∀ z, 2 ≤ |z| → boxHeight x z = z := fun z hz => boxHeight_of_le_sq (by
    rw [← sq_abs]
    nlinarith) x
  have h2 := abs_nonneg w
  have h3 : w ∈ Icc (boxHeight x (-(|w| + 2))) (boxHeight x (|w| + 2)) := by
    rw [h1 _ (by rw [abs_neg, abs_of_pos (by positivity)]; linarith),
      h1 _ (by rw [abs_of_pos (by positivity)]; linarith)]
    constructor <;> linarith [neg_abs_le w, le_abs_self w]
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc (by linarith)
    (contDiff_boxHeight.continuous.comp (by fun_prop : Continuous fun z => (x, z))).continuousOn h3
  exact ⟨z, hz⟩

/-- The coordinates of the box have an invertible differential. -/
theorem bijective_fderiv_footBoxPoint (q : ℝ × ℝ × ℝ) : Bijective (fderiv ℝ footBoxPoint q) := by
  have h1 : fderiv ℝ (footBox 1 0 1) q =
      (fderiv ℝ (toCube 1) (footBoxPoint q)).comp (fderiv ℝ footBoxPoint q) := by
    rw [← fderiv_comp _ ((contDiff_toCube 1).differentiable (by simp) _)
      (contDiff_footBoxPoint.differentiable (by simp) q)]
    congr 1
    funext q
    simp [footBox]
  have hinj : Injective (fderiv ℝ footBoxPoint q) := by
    have h2 := injective_of_det3_pos _ (det3_fderiv_footBox_pos one_pos 0 one_pos q)
    rw [h1] at h2
    exact Injective.of_comp h2
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ footBoxPoint q).toLinearMap) (by simp)).1 hinj⟩

/-- Every point of space has coordinates. -/
theorem surjective_footBoxPoint : Surjective footBoxPoint := fun p => by
  obtain ⟨z, hz⟩ := surjective_boxHeight (p 0) (p 2)
  refine ⟨((1 - 20 / 3 * p 1) / 2, (1 + 100 / 141 * p 0) / 2, (1 + 100 / 141 * z) / 2), ?_⟩
  have e : ∀ z : ℝ, 141 / 100 * (2 * ((1 + 100 / 141 * z) / 2) - 1) = z := fun z => by ring
  ext i
  fin_cases i
  · exact e _
  · show 3 / 20 * (1 - 2 * ((1 - 20 / 3 * p 1) / 2)) = p 1
    ring
  · show boxHeight (141 / 100 * (2 * ((1 + 100 / 141 * p 0) / 2) - 1))
      (141 / 100 * (2 * ((1 + 100 / 141 * z) / 2) - 1)) = p 2
    rw [e, e, hz]

/-- The coordinates of a point of space. -/
def boxCoordinates (p : Space) : ℝ × ℝ × ℝ :=
  surjInv surjective_footBoxPoint p

/-- The point with the coordinates of `p` is `p`. -/
theorem footBoxPoint_boxCoordinates (p : Space) : footBoxPoint (boxCoordinates p) = p :=
  surjInv_eq surjective_footBoxPoint p

/-- The coordinates of the point with the coordinates `q` are `q`. -/
theorem boxCoordinates_footBoxPoint (q : ℝ × ℝ × ℝ) : boxCoordinates (footBoxPoint q) = q :=
  injective_footBoxPoint (footBoxPoint_boxCoordinates _)

/-- The coordinates depend smoothly on the point. -/
theorem contDiff_boxCoordinates : ContDiff ℝ ∞ boxCoordinates :=
  contDiff_iff_contDiffAt.2 fun p => by
    obtain ⟨κ, h2, -, h3⟩ := exists_lift_of_bijective (k := id) (x := p)
      contDiff_footBoxPoint.contDiffAt (bijective_fderiv_footBoxPoint _) contDiffAt_id
      (footBoxPoint_boxCoordinates p).symm
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [h3] with z hz
    exact injective_footBoxPoint ((footBoxPoint_boxCoordinates z).trans hz.symm)

end FurtherNotions.RelativeHandlebody

end
