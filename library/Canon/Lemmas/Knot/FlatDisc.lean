/-
The flat disc in the closed unit ball of `ℝ⁴`: charts adapted to the ball and to the disc.
-/
import Canon.Lemmas.Knot.OpenBookUnknot
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The flat disc in the four-ball

The closed unit disc of the plane `x₂ = x₃ = 0` of `ℝ⁴` lies in the closed unit ball and meets the
unit sphere in a great circle, the image of the standard unknot of `ℝ³`.  This file collects what
is needed to show that it is a smooth, properly embedded disc in the ball:

* `Knot.flatDisc`: the disc;
* `Knot.boundaryChart`: an explicit diffeomorphism from an open half-space of `ℝ⁴` onto an open
  subset of `ℝ⁴` that carries the closed ball to the half-space `y₀ ≥ 0` and the disc to the
  half-plane `y₀ ≥ 0`, `y₂ = y₃ = 0`;
* `Knot.translationChart`: a translation, used at the points of the open ball;
* `Knot.exists_chart_flatDisc`: every point of the disc lies in the source of such a chart;
* `Knot.flatDisc_inter_sphere`: the disc meets the sphere in the great circle `unknot.toSphere`;
* `Knot.flatDiscHomeomorph`, `Knot.isOfType_flatDisc`: the disc is homeomorphic to the closed
  unit disc of the plane, so it is a surface of genus zero with one boundary circle.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The image of the part of a set `s` in the source of a partial homeomorphism is the part of a
set `t` in its target if and only if, on the target, the inverse map takes values in `s` exactly
at the points of `t`. -/
theorem image_source_inter_eq_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (s : Set X) (t : Set Y) :
    e '' (e.source ∩ s) = e.target ∩ t ↔ ∀ y ∈ e.target, (e.symm y ∈ s ↔ y ∈ t) := by
  rw [e.image_source_inter_eq']
  constructor
  · intro h y hy
    have h1 : y ∈ e.target ∩ e.symm ⁻¹' s ↔ y ∈ e.target ∩ t := by rw [h]
    simpa [hy] using h1
  · intro h
    ext y
    constructor
    · rintro ⟨hy, hs⟩
      exact ⟨hy, (h y hy).1 hs⟩
    · rintro ⟨hy, ht⟩
      exact ⟨hy, (h y hy).2 ht⟩

/-- The flat disc: the closed unit disc of the plane `x₂ = x₃ = 0` in `ℝ⁴`. -/
def flatDisc : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1}

/-- Membership in the flat disc, in coordinates. -/
theorem mem_flatDisc {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ flatDisc ↔ x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1 := Iff.rfl

/-- The flat disc lies in the closed unit ball. -/
theorem flatDisc_subset_closedBall : flatDisc ⊆ Metric.closedBall 0 1 := by
  rintro x ⟨h2, h3, h01⟩
  rw [mem_closedBall_zero_iff]
  have h := norm_sq_eq_sum_four x
  rw [h2, h3] at h
  have h0 : (0 : ℝ) ≤ ‖x‖ := norm_nonneg _
  nlinarith

/-- The absolute value of a coordinate of a vector of `ℝ⁴` is at most its norm. -/
theorem abs_coord_le_norm (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  simpa using this

/-- The coordinate functions of `ℝ⁴` are smooth. -/
theorem contDiff_coord_four (i : Fin 4) :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x i := by fun_prop

/-! ### The chart at a point of the boundary circle -/

/-- The map `x ↦ (1 - ‖x‖², -b x₀ + a x₁, x₂, x₃)` of `ℝ⁴`. -/
noncomputable def boundaryChartFun (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[1 - ‖x‖ ^ 2, -b * x 0 + a * x 1, x 2, x 3]

/-- The map `y ↦ (a s - b y₁, b s + a y₁, y₂, y₃)` of `ℝ⁴`, where
`s = √(1 - y₀ - y₁² - y₂² - y₃²)`. -/
noncomputable def boundaryChartInv (a b : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[a * Real.sqrt (1 - y 0 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2) - b * y 1,
    b * Real.sqrt (1 - y 0 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2) + a * y 1, y 2, y 3]

/-- The map `boundaryChartFun` is smooth. -/
theorem contDiff_boundaryChartFun (a b : ℝ) : ContDiff ℝ ∞ (boundaryChartFun a b) := by
  rw [contDiff_euclidean]
  intro i
  have hn : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => ‖x‖ ^ 2 := contDiff_norm_sq ℝ
  fin_cases i
  · exact contDiff_const.sub hn
  · exact (contDiff_const.mul (contDiff_coord_four 0)).add
      (contDiff_const.mul (contDiff_coord_four 1))
  · exact contDiff_coord_four 2
  · exact contDiff_coord_four 3

/-- The map `boundaryChartInv` is smooth where the quantity under the square root is positive. -/
theorem contDiffOn_boundaryChartInv (a b : ℝ) :
    ContDiffOn ℝ ∞ (boundaryChartInv a b)
      {y | 0 < 1 - y 0 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2} := by
  have hr : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) =>
      1 - y 0 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2 := by fun_prop
  have hs : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) =>
      Real.sqrt (1 - y 0 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2))
      {y | 0 < 1 - y 0 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2} :=
    hr.contDiffOn.sqrt fun y hy => ne_of_gt hy
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · exact (contDiffOn_const.mul hs).sub (contDiff_const.mul (contDiff_coord_four 1)).contDiffOn
  · exact (contDiffOn_const.mul hs).add (contDiff_const.mul (contDiff_coord_four 1)).contDiffOn
  · exact (contDiff_coord_four 2).contDiffOn
  · exact (contDiff_coord_four 3).contDiffOn

@[simp] theorem boundaryChartFun_zero (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    boundaryChartFun a b x 0 = 1 - ‖x‖ ^ 2 := rfl

@[simp] theorem boundaryChartFun_one (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    boundaryChartFun a b x 1 = -b * x 0 + a * x 1 := rfl

@[simp] theorem boundaryChartFun_two (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    boundaryChartFun a b x 2 = x 2 := rfl

@[simp] theorem boundaryChartFun_three (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    boundaryChartFun a b x 3 = x 3 := rfl

@[simp] theorem boundaryChartInv_zero (a b : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    boundaryChartInv a b y 0 =
      a * Real.sqrt (1 - y 0 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2) - b * y 1 := rfl

@[simp] theorem boundaryChartInv_one (a b : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    boundaryChartInv a b y 1 =
      b * Real.sqrt (1 - y 0 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2) + a * y 1 := rfl

@[simp] theorem boundaryChartInv_two (a b : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    boundaryChartInv a b y 2 = y 2 := rfl

@[simp] theorem boundaryChartInv_three (a b : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    boundaryChartInv a b y 3 = y 3 := rfl

/-- For a unit vector `(a, b)` of the plane, the quantity under the square root at the image of
`x` is the square of `a x₀ + b x₁`. -/
theorem boundaryChartFun_radicand {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1)
    (x : EuclideanSpace ℝ (Fin 4)) :
    1 - boundaryChartFun a b x 0 - boundaryChartFun a b x 1 ^ 2 - boundaryChartFun a b x 2 ^ 2 -
      boundaryChartFun a b x 3 ^ 2 = (a * x 0 + b * x 1) ^ 2 := by
  simp only [boundaryChartFun_zero, boundaryChartFun_one, boundaryChartFun_two,
    boundaryChartFun_three, norm_sq_eq_sum_four]
  linear_combination (-(x 0) ^ 2 - (x 1) ^ 2) * hab

/-- For a unit vector `(a, b)` of the plane, the squared norm of the inverse chart map at `y` is
`1 - y₀`. -/
theorem norm_sq_boundaryChartInv {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1)
    {y : EuclideanSpace ℝ (Fin 4)} (hy : 0 < 1 - y 0 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2) :
    ‖boundaryChartInv a b y‖ ^ 2 = 1 - y 0 := by
  have hs := Real.sq_sqrt hy.le
  simp only [norm_sq_eq_sum_four, boundaryChartInv_zero, boundaryChartInv_one,
    boundaryChartInv_two, boundaryChartInv_three]
  linear_combination (Real.sqrt (1 - y 0 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2) ^ 2 + y 1 ^ 2) * hab + hs

/-- A chart of `ℝ⁴` near the unit vector `(a, b, 0, 0)`: the map
`x ↦ (1 - ‖x‖², -b x₀ + a x₁, x₂, x₃)` from the open half-space `a x₀ + b x₁ > 0` onto the open
set `y₀ + y₁² + y₂² + y₃² < 1`. -/
noncomputable def boundaryChart (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) where
  toFun := boundaryChartFun a b
  invFun := boundaryChartInv a b
  source := {x | 0 < a * x 0 + b * x 1}
  target := {y | 0 < 1 - y 0 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2}
  map_source' x hx := by
    have hx' : 0 < a * x 0 + b * x 1 := hx
    rw [Set.mem_ofPred_eq, boundaryChartFun_radicand hab]
    positivity
  map_target' y hy := by
    have hy' : 0 < 1 - y 0 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2 := hy
    rw [Set.mem_ofPred_eq, boundaryChartInv_zero, boundaryChartInv_one]
    have hs : 0 < Real.sqrt (1 - y 0 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2) := Real.sqrt_pos.2 hy'
    have : a * (a * Real.sqrt (1 - y 0 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2) - b * y 1) +
        b * (b * Real.sqrt (1 - y 0 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2) + a * y 1) =
        Real.sqrt (1 - y 0 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2) := by
      linear_combination Real.sqrt (1 - y 0 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2) * hab
    rw [this]
    exact hs
  left_inv' x hx := by
    have hx' : 0 < a * x 0 + b * x 1 := hx
    have hr := boundaryChartFun_radicand hab x
    have hs : Real.sqrt (1 - boundaryChartFun a b x 0 - boundaryChartFun a b x 1 ^ 2 -
        boundaryChartFun a b x 2 ^ 2 - boundaryChartFun a b x 3 ^ 2) = a * x 0 + b * x 1 := by
      rw [hr]
      exact Real.sqrt_sq hx'.le
    ext i
    fin_cases i
    · show boundaryChartInv a b (boundaryChartFun a b x) 0 = x 0
      rw [boundaryChartInv_zero, hs, boundaryChartFun_one]
      linear_combination x 0 * hab
    · show boundaryChartInv a b (boundaryChartFun a b x) 1 = x 1
      rw [boundaryChartInv_one, hs, boundaryChartFun_one]
      linear_combination x 1 * hab
    · rfl
    · rfl
  right_inv' y hy := by
    have hy' : 0 < 1 - y 0 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2 := hy
    ext i
    fin_cases i
    · show boundaryChartFun a b (boundaryChartInv a b y) 0 = y 0
      rw [boundaryChartFun_zero, norm_sq_boundaryChartInv hab hy']
      ring
    · show boundaryChartFun a b (boundaryChartInv a b y) 1 = y 1
      rw [boundaryChartFun_one, boundaryChartInv_zero, boundaryChartInv_one]
      linear_combination y 1 * hab
    · rfl
    · rfl
  open_source := by
    have : Continuous fun x : EuclideanSpace ℝ (Fin 4) => a * x 0 + b * x 1 := by fun_prop
    exact isOpen_lt continuous_const this
  open_target := by
    have : Continuous fun y : EuclideanSpace ℝ (Fin 4) =>
        1 - y 0 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2 := by fun_prop
    exact isOpen_lt continuous_const this
  continuousOn_toFun := (contDiff_boundaryChartFun a b).continuous.continuousOn
  continuousOn_invFun := (contDiffOn_boundaryChartInv a b).continuousOn

/-- The source of `boundaryChart` is the open half-space `a x₀ + b x₁ > 0`. -/
theorem boundaryChart_source (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    (boundaryChart a b hab).source = {x | 0 < a * x 0 + b * x 1} := rfl

/-- The target of `boundaryChart` is the open set `y₀ + y₁² + y₂² + y₃² < 1`. -/
theorem boundaryChart_target (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    (boundaryChart a b hab).target = {y | 0 < 1 - y 0 - y 1 ^ 2 - y 2 ^ 2 - y 3 ^ 2} := rfl

/-- The inverse of `boundaryChart` is `boundaryChartInv`. -/
theorem boundaryChart_symm_apply (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1)
    (y : EuclideanSpace ℝ (Fin 4)) : (boundaryChart a b hab).symm y = boundaryChartInv a b y := rfl

/-- The chart `boundaryChart` is smooth on its source. -/
theorem contDiffOn_boundaryChart (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ContDiffOn ℝ ∞ (boundaryChart a b hab) (boundaryChart a b hab).source :=
  (contDiff_boundaryChartFun a b).contDiffOn

/-- The inverse of the chart `boundaryChart` is smooth on its target. -/
theorem contDiffOn_boundaryChart_symm (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ContDiffOn ℝ ∞ (boundaryChart a b hab).symm (boundaryChart a b hab).target :=
  contDiffOn_boundaryChartInv a b

/-- The chart `boundaryChart` carries the closed unit ball to the half-space `y₀ ≥ 0`. -/
theorem boundaryChart_image_closedBall (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    boundaryChart a b hab '' ((boundaryChart a b hab).source ∩ Metric.closedBall 0 1) =
      (boundaryChart a b hab).target ∩ {y | 0 ≤ y 0} := by
  rw [image_source_inter_eq_iff]
  intro y hy
  rw [boundaryChart_target] at hy
  have hn := norm_sq_boundaryChartInv hab hy
  rw [boundaryChart_symm_apply, mem_closedBall_zero_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    have h1 : ‖boundaryChartInv a b y‖ ^ 2 ≤ 1 := by
      have h0 : (0 : ℝ) ≤ ‖boundaryChartInv a b y‖ := norm_nonneg _
      nlinarith
    linarith
  · intro h
    have h0 : (0 : ℝ) ≤ ‖boundaryChartInv a b y‖ := norm_nonneg _
    nlinarith

/-- The chart `boundaryChart` carries the flat disc to the half-plane `y₀ ≥ 0`, `y₂ = y₃ = 0`. -/
theorem boundaryChart_image_flatDisc (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    boundaryChart a b hab '' ((boundaryChart a b hab).source ∩ flatDisc) =
      (boundaryChart a b hab).target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  rw [image_source_inter_eq_iff]
  intro y hy
  rw [boundaryChart_target] at hy
  have hn := norm_sq_boundaryChartInv hab hy
  rw [norm_sq_eq_sum_four] at hn
  rw [boundaryChart_symm_apply]
  simp only [flatDisc, Set.mem_ofPred_eq, boundaryChartInv_two, boundaryChartInv_three]
  constructor
  · rintro ⟨h2, h3, h01⟩
    refine ⟨?_, h2, h3⟩
    rw [boundaryChartInv_two, boundaryChartInv_three, h2, h3] at hn
    linarith
  · rintro ⟨h0, h2, h3⟩
    refine ⟨h2, h3, ?_⟩
    rw [boundaryChartInv_two, boundaryChartInv_three, h2, h3] at hn
    linarith

/-! ### The chart at a point of the open ball -/

/-- The translation `x ↦ x + c` of `ℝ⁴`, as a chart from the open unit ball onto the open unit
ball about `c`. -/
noncomputable def translationChart (c : EuclideanSpace ℝ (Fin 4)) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) where
  toFun x := x + c
  invFun y := y - c
  source := Metric.ball 0 1
  target := Metric.ball c 1
  map_source' x hx := by
    rw [mem_ball_zero_iff] at hx
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
    exact hx
  map_target' y hy := by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [mem_ball_zero_iff]
    exact hy
  left_inv' x _ := add_sub_cancel_right x c
  right_inv' y _ := sub_add_cancel y c
  open_source := Metric.isOpen_ball
  open_target := Metric.isOpen_ball
  continuousOn_toFun := (continuous_id.add continuous_const).continuousOn
  continuousOn_invFun := (continuous_id.sub continuous_const).continuousOn

/-- The inverse of the translation chart is the opposite translation. -/
theorem translationChart_symm_apply (c y : EuclideanSpace ℝ (Fin 4)) :
    (translationChart c).symm y = y - c := rfl

/-- The source of the translation chart is the open unit ball. -/
theorem translationChart_source (c : EuclideanSpace ℝ (Fin 4)) :
    (translationChart c).source = Metric.ball 0 1 := rfl

/-- The target of the translation chart is the open unit ball about `c`. -/
theorem translationChart_target (c : EuclideanSpace ℝ (Fin 4)) :
    (translationChart c).target = Metric.ball c 1 := rfl

/-- The translation chart is smooth. -/
theorem contDiffOn_translationChart (c : EuclideanSpace ℝ (Fin 4)) :
    ContDiffOn ℝ ∞ (translationChart c) (translationChart c).source :=
  (contDiff_id.add contDiff_const).contDiffOn

/-- The inverse of the translation chart is smooth. -/
theorem contDiffOn_translationChart_symm (c : EuclideanSpace ℝ (Fin 4)) :
    ContDiffOn ℝ ∞ (translationChart c).symm (translationChart c).target :=
  (contDiff_id.sub contDiff_const).contDiffOn

/-- The point `(2, 0, 0, 0)` of `ℝ⁴`. -/
noncomputable def twoE0 : EuclideanSpace ℝ (Fin 4) := !₂[2, 0, 0, 0]

/-- Every point of the open unit ball about `(2, 0, 0, 0)` has first coordinate greater than
`1`. -/
theorem one_lt_coord_zero_of_mem_ball {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ Metric.ball twoE0 1) : 1 < y 0 := by
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have h := abs_coord_le_norm (y - twoE0) 0
  have h2 : (y - twoE0) 0 = y 0 - 2 := by simp [twoE0]
  rw [h2] at h
  have := abs_lt.1 (lt_of_le_of_lt h hy)
  linarith [this.1]

/-- The translation by `(2, 0, 0, 0)` carries the open unit ball, which lies in the closed unit
ball, into the half-space `y₀ ≥ 0`. -/
theorem translationChart_image_closedBall :
    translationChart twoE0 '' ((translationChart twoE0).source ∩ Metric.closedBall 0 1) =
      (translationChart twoE0).target ∩ {y | 0 ≤ y 0} := by
  rw [image_source_inter_eq_iff]
  intro y hy
  rw [translationChart_target] at hy
  have h1 := one_lt_coord_zero_of_mem_ball hy
  rw [translationChart_symm_apply, mem_closedBall_zero_iff, Set.mem_ofPred_eq]
  rw [Metric.mem_ball, dist_eq_norm] at hy
  exact ⟨fun _ => zero_le_one.trans h1.le, fun _ => hy.le⟩

/-- The translation by `(2, 0, 0, 0)` carries the part of the flat disc in the open unit ball to
the part of the plane `y₂ = y₃ = 0` in the open unit ball about `(2, 0, 0, 0)`. -/
theorem translationChart_image_flatDisc :
    translationChart twoE0 '' ((translationChart twoE0).source ∩ flatDisc) =
      (translationChart twoE0).target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  rw [image_source_inter_eq_iff]
  intro y hy
  rw [translationChart_target] at hy
  have h1 := one_lt_coord_zero_of_mem_ball hy
  rw [translationChart_symm_apply]
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have h2 : (y - twoE0) 2 = y 2 := by simp [twoE0]
  have h3 : (y - twoE0) 3 = y 3 := by simp [twoE0]
  have hn := norm_sq_eq_sum_four (y - twoE0)
  simp only [flatDisc, Set.mem_ofPred_eq]
  rw [h2, h3]
  constructor
  · rintro ⟨h2', h3', -⟩
    exact ⟨zero_le_one.trans h1.le, h2', h3'⟩
  · rintro ⟨-, h2', h3'⟩
    refine ⟨h2', h3', ?_⟩
    have h0 : (0 : ℝ) ≤ ‖y - twoE0‖ := norm_nonneg _
    nlinarith [sq_nonneg ((y - twoE0) 2), sq_nonneg ((y - twoE0) 3)]

/-! ### The flat disc is a smooth properly embedded disc with boundary the great circle -/

/-- Every point of the flat disc lies in the source of a diffeomorphism between open subsets of
`ℝ⁴` that carries the closed unit ball to the half-space `y₀ ≥ 0` and the disc to the half-plane
`y₀ ≥ 0`, `y₂ = y₃ = 0`. -/
theorem exists_chart_flatDisc {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ flatDisc) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ Metric.closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ flatDisc) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  obtain ⟨h2, h3, h01⟩ := hp
  rcases h01.lt_or_eq with hlt | heq
  · refine ⟨translationChart twoE0, ?_, contDiffOn_translationChart _,
      contDiffOn_translationChart_symm _, translationChart_image_closedBall,
      translationChart_image_flatDisc⟩
    rw [translationChart_source, mem_ball_zero_iff]
    have h := norm_sq_eq_sum_four p
    rw [h2, h3] at h
    have h0 : (0 : ℝ) ≤ ‖p‖ := norm_nonneg _
    nlinarith
  · refine ⟨boundaryChart (p 0) (p 1) heq, ?_, contDiffOn_boundaryChart _ _ heq,
      contDiffOn_boundaryChart_symm _ _ heq, boundaryChart_image_closedBall _ _ heq,
      boundaryChart_image_flatDisc _ _ heq⟩
    rw [boundaryChart_source, Set.mem_ofPred_eq]
    nlinarith

/-- A point of the unit circle of the plane is `(cos t, sin t)` for some `t`. -/
theorem exists_cos_sin_of_sq_add_sq_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ t : ℝ, Real.cos t = a ∧ Real.sin t = b := by
  have hz : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp [h]
  have hne : (⟨a, b⟩ : ℂ) ≠ 0 := by
    intro h0
    rw [h0] at hz
    simp at hz
  refine ⟨Complex.arg ⟨a, b⟩, ?_, ?_⟩
  · rw [Complex.cos_arg hne, hz]
    simp
  · rw [Complex.sin_arg, hz]
    simp

/-- The points of the great circle `unknot.toSphere`, seen in `ℝ⁴`, are the points of the unit
circle of the plane `x₂ = x₃ = 0`. -/
theorem coe_image_carrier_unknot_toSphere :
    (Subtype.val '' unknot.toSphere.carrier : Set (EuclideanSpace ℝ (Fin 4))) =
      {x | x 2 = 0 ∧ x 3 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = 1} := by
  ext x
  simp only [Link.carrier, Set.mem_image, Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨i, t, rfl⟩, rfl⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [OpenBook.unknot_toSphere_apply]
    simp
  · rintro ⟨h2, h3, h01⟩
    obtain ⟨t, hc, hs⟩ := exists_cos_sin_of_sq_add_sq_eq_one h01
    refine ⟨unknot.toSphere 0 t, ⟨0, t, rfl⟩, ?_⟩
    rw [OpenBook.unknot_toSphere_apply]
    ext i
    fin_cases i
    · exact hc
    · exact hs
    · exact h2.symm
    · exact h3.symm

/-- The flat disc meets the unit sphere in the great circle `unknot.toSphere`. -/
theorem flatDisc_inter_sphere :
    flatDisc ∩ Metric.sphere 0 1 = Subtype.val '' unknot.toSphere.carrier := by
  rw [coe_image_carrier_unknot_toSphere]
  ext x
  simp only [flatDisc, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨⟨h2, h3, -⟩, hn⟩
    refine ⟨h2, h3, ?_⟩
    have := norm_sq_eq_sum_four x
    rw [hn, h2, h3] at this
    linarith
  · rintro ⟨h2, h3, h01⟩
    refine ⟨⟨h2, h3, h01.le⟩, ?_⟩
    have h := norm_sq_eq_sum_four x
    rw [h2, h3] at h
    have h4 : ‖x‖ ^ 2 = 1 := by linarith
    have h5 : (0 : ℝ) ≤ ‖x‖ := norm_nonneg _
    nlinarith

/-- The closed unit disc of the Euclidean plane is homeomorphic to the flat disc, by
`(x₀, x₁) ↦ (x₀, x₁, 0, 0)`. -/
noncomputable def flatDiscHomeomorph :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ flatDisc where
  toFun x := ⟨!₂[(x : EuclideanSpace ℝ (Fin 2)) 0, (x : EuclideanSpace ℝ (Fin 2)) 1, 0, 0], by
    have hx : ‖(x : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    have h2 : ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        (x : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    refine ⟨rfl, rfl, ?_⟩
    show (x : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 ≤ 1
    have h0 : (0 : ℝ) ≤ ‖(x : EuclideanSpace ℝ (Fin 2))‖ := norm_nonneg _
    nlinarith⟩
  invFun p := ⟨!₂[(p : EuclideanSpace ℝ (Fin 4)) 0, (p : EuclideanSpace ℝ (Fin 4)) 1], by
    obtain ⟨-, -, h⟩ := p.2
    rw [mem_closedBall_zero_iff]
    have h2 : ‖(!₂[(p : EuclideanSpace ℝ (Fin 4)) 0, (p : EuclideanSpace ℝ (Fin 4)) 1] :
        EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        (p : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      rfl
    have h0 : (0 : ℝ) ≤ ‖(!₂[(p : EuclideanSpace ℝ (Fin 4)) 0, (p : EuclideanSpace ℝ (Fin 4)) 1] :
        EuclideanSpace ℝ (Fin 2))‖ := norm_nonneg _
    nlinarith⟩
  left_inv x := by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  right_inv p := by
    obtain ⟨h2, h3, -⟩ := p.2
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact h2.symm
    · exact h3.symm
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

/-- The flat disc is a surface of genus zero with one boundary circle and no punctures. -/
theorem isOfType_flatDisc : Surface.IsOfType ↥flatDisc 0 1 0 :=
  Surface.isOfType_closedBall_euclidean.of_homeomorph flatDiscHomeomorph

end Knot
