/-
A ball in the cylinder over the three-sphere that meets its boundary in a hemisphere of the top.
-/
import Canon.Lemmas.CassonGordon.SliceCover.ExtendedDisc
import Canon.Lemmas.Knot.Solvable.CapTube
import Canon.Lemmas.Manifold.SphereCone
import Mathlib.Topology.UnitInterval

/-!
# The lens under the top of the cylinder over the sphere

The points `(x, s)` of `S³ × [0, 1]` with `2 (1 - s) ≤ x₀` form a lens below the hemisphere
`x₀ ≥ 0` of the top.  Moving `x` to the left by `4 (1 - s)` carries the lens homeomorphically onto
the closed unit ball of `ℝ⁴`, the hemisphere of the top staying where it is.

## Main definitions and results

* `Knot.SliceLens.shift`, `Knot.SliceLens.lens`: the map of the cylinder and its inverse on the
  ball.
* `Knot.SliceLens.innerChart`: the lens below the top as the open ball of radius two.
* `Knot.SliceLens.outerChart`: the outer half of the lens as a cylinder again.
-/

open Set Metric Topology
open Knot.CappedTube (Sphere₃)
open scoped unitInterval

noncomputable section

namespace Knot.SliceLens

/-- The point of the sphere moved to the left by four times its depth below the top. -/
def shift (q : Sphere₃ × I) : EuclideanSpace ℝ (Fin 4) :=
  !₂[q.1.1 0 - 4 * (1 - q.2), q.1.1 1, q.1.1 2, q.1.1 3]

/-- The height of the hemisphere `x₀ ≥ 0` over the point `(y₁, y₂, y₃)` of the unit ball. -/
def cap (y : EuclideanSpace ℝ (Fin 4)) : ℝ := √(1 - (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2))

theorem continuous_shift : Continuous shift := by
  unfold shift
  fun_prop

theorem continuous_cap : Continuous cap := by
  unfold cap
  fun_prop

/-- The coordinates of a point of the sphere have squares summing to one. -/
theorem sum_sq_eq_one (x : Sphere₃) : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (x : EuclideanSpace ℝ (Fin 4))
  rw [mem_sphere_zero_iff_norm.1 x.2, Fin.sum_univ_four] at h
  linarith

theorem norm_sq_eq (y : EuclideanSpace ℝ (Fin 4)) :
    ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]

theorem norm_le_one_iff (y : EuclideanSpace ℝ (Fin 4)) :
    ‖y‖ ≤ 1 ↔ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 ≤ 1 := by
  rw [← norm_sq_eq, sq_le_one_iff₀ (norm_nonneg _)]

theorem cap_sq {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ ≤ 1) :
    cap y ^ 2 = 1 - (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) :=
  Real.sq_sqrt (by linarith [(norm_le_one_iff y).1 hy, sq_nonneg (y 0)])

theorem abs_le_cap {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ ≤ 1) : |y 0| ≤ cap y :=
  abs_le_of_sq_le_sq (by linarith [(norm_le_one_iff y).1 hy, cap_sq hy]) (Real.sqrt_nonneg _)

theorem cap_le_one (y : EuclideanSpace ℝ (Fin 4)) : cap y ≤ 1 :=
  Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)])

/-- The point of the lens that is moved to a given point of the ball. -/
def lens (y : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) : Sphere₃ × I :=
  (⟨!₂[cap y, y.1 1, y.1 2, y.1 3], by
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      norm_sq_eq]
    show cap y ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2 = 1
    rw [cap_sq (mem_closedBall_zero_iff.1 y.2)]
    ring⟩,
  ⟨1 - (cap y - y.1 0) / 4, by
    have h := abs_le.1 (abs_le_cap (mem_closedBall_zero_iff.1 y.2))
    have h1 := cap_le_one y
    constructor <;> linarith⟩)

theorem continuous_lens : Continuous lens := by
  have h : Continuous fun y : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 => cap y :=
    continuous_cap.comp continuous_subtype_val
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
  · fun_prop
  · fun_prop

/-- The lens is carried onto the ball. -/
theorem shift_lens (y : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) : shift (lens y) = y := by
  refine PiLp.ext fun i => ?_
  fin_cases i
  · show cap y - 4 * (1 - (1 - (cap y - y.1 0) / 4)) = y.1 0
    ring
  all_goals rfl

theorem norm_shift_sq (q : Sphere₃ × I) :
    ‖shift q‖ ^ 2 = 1 - 4 * (1 - q.2) * (2 * q.1.1 0 - 4 * (1 - q.2)) := by
  rw [norm_sq_eq]
  show (q.1.1 0 - 4 * (1 - (q.2 : ℝ))) ^ 2 + q.1.1 1 ^ 2 + q.1.1 2 ^ 2 + q.1.1 3 ^ 2 = _
  linarith [sum_sq_eq_one q.1]

/-- The points of the lens are carried into the ball. -/
theorem norm_shift_le_one {q : Sphere₃ × I} (hq : 2 * (1 - (q.2 : ℝ)) ≤ q.1.1 0) :
    ‖shift q‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_shift_sq]
  have := mul_nonneg (show 0 ≤ 4 * (1 - (q.2 : ℝ)) by linarith [q.2.2.2])
    (show 0 ≤ 2 * q.1.1 0 - 4 * (1 - (q.2 : ℝ)) by linarith)
  linarith

theorem cap_shift {q : Sphere₃ × I} (hq : 0 ≤ q.1.1 0) : cap (shift q) = q.1.1 0 := by
  show √(1 - (q.1.1 1 ^ 2 + q.1.1 2 ^ 2 + q.1.1 3 ^ 2)) = _
  rw [show 1 - (q.1.1 1 ^ 2 + q.1.1 2 ^ 2 + q.1.1 3 ^ 2) = q.1.1 0 ^ 2 by
    linarith [sum_sq_eq_one q.1], Real.sqrt_sq hq]

/-- On the lens the two maps are inverse to each other. -/
theorem lens_shift {q : Sphere₃ × I} (hq : 2 * (1 - (q.2 : ℝ)) ≤ q.1.1 0)
    {y : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y.1 = shift q) : lens y = q := by
  have h0 : 0 ≤ q.1.1 0 := by linarith [q.2.2.2]
  refine Prod.ext (Subtype.ext (PiLp.ext fun i => ?_)) (Subtype.ext ?_)
  · fin_cases i
    · show cap y = q.1.1 0
      rw [hy, cap_shift h0]
    all_goals
      simp [lens, hy, shift]
  · show 1 - (cap y - y.1 0) / 4 = q.2
    rw [hy, cap_shift h0]
    show 1 - (q.1.1 0 - (q.1.1 0 - 4 * (1 - (q.2 : ℝ)))) / 4 = q.2
    ring

/-- The points over the ball lie in the lens. -/
theorem lens_mem (y : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    2 * (1 - ((lens y).2 : ℝ)) ≤ (lens y).1.1 0 := by
  have h := (abs_le.1 (abs_le_cap (mem_closedBall_zero_iff.1 y.2))).1
  show 2 * (1 - (1 - (cap y - y.1 0) / 4)) ≤ cap y
  linarith

theorem norm_lt_one_iff (y : EuclideanSpace ℝ (Fin 4)) :
    ‖y‖ < 1 ↔ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 < 1 := by
  rw [← norm_sq_eq, sq_lt_one_iff₀ (norm_nonneg _)]

theorem abs_lt_cap {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ < 1) : |y 0| < cap y :=
  abs_lt_of_sq_lt_sq (by linarith [(norm_lt_one_iff y).1 hy, cap_sq hy.le]) (Real.sqrt_nonneg _)

/-- Below the top the interior of the lens is carried into the open ball. -/
theorem norm_shift_lt_one {q : Sphere₃ × I} (hq : 2 * (1 - (q.2 : ℝ)) < q.1.1 0)
    (h1 : (q.2 : ℝ) < 1) : ‖shift q‖ < 1 := by
  rw [← sq_lt_one_iff₀ (norm_nonneg _), norm_shift_sq]
  have := mul_pos (show 0 < 4 * (1 - (q.2 : ℝ)) by linarith)
    (show 0 < 2 * q.1.1 0 - 4 * (1 - (q.2 : ℝ)) by linarith)
  linarith

theorem isOpen_interior : IsOpen {q : Sphere₃ × I | 2 * (1 - (q.2 : ℝ)) < q.1.1 0} :=
  isOpen_lt (by fun_prop) (by fun_prop)

/-- The interior of the lens below the top, carried onto the open ball of radius two. -/
def innerChart : OpenPartialHomeomorph (Sphere₃ × I) (EuclideanSpace ℝ (Fin 4)) where
  toFun q := (2 : ℝ) • shift q
  invFun w := lens (CassonGordon.radialRetract ((2 : ℝ)⁻¹ • w))
  source := {q | 2 * (1 - (q.2 : ℝ)) < q.1.1 0 ∧ (q.2 : ℝ) < 1}
  target := ball 0 2
  map_source' q hq := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg zero_le_two]
    linarith [norm_shift_lt_one hq.1 hq.2]
  map_target' w hw := by
    have hw' : ‖(2 : ℝ)⁻¹ • w‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_ball_zero_iff.1 hw]
    have hy : (CassonGordon.radialRetract ((2 : ℝ)⁻¹ • w)).1 = (2 : ℝ)⁻¹ • w :=
      CassonGordon.radialRetract_of_norm_le hw'.le
    set y := CassonGordon.radialRetract ((2 : ℝ)⁻¹ • w)
    have h := abs_lt.1 (abs_lt_cap (hy ▸ hw'))
    constructor
    · show 2 * (1 - (1 - (cap y - y.1 0) / 4)) < cap y
      linarith
    · show 1 - (cap y - y.1 0) / 4 < 1
      linarith
  left_inv' q hq := lens_shift hq.1.le (by
    rw [inv_smul_smul₀ two_ne_zero]
    exact CassonGordon.radialRetract_of_norm_le (norm_shift_lt_one hq.1 hq.2).le)
  right_inv' w hw := by
    have hw' : ‖(2 : ℝ)⁻¹ • w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_ball_zero_iff.1 hw]
    rw [shift_lens, CassonGordon.radialRetract_of_norm_le hw', smul_inv_smul₀ two_ne_zero]
  open_source := isOpen_interior.inter
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  open_target := isOpen_ball
  continuousOn_toFun := continuous_shift.continuousOn.const_smul (2 : ℝ)
  continuousOn_invFun := (continuous_lens.comp
    (CassonGordon.continuous_radialRetract.comp (continuous_const_smul _))).continuousOn

/-- A point of the cylinder as a point of the outer half of the ball. -/
def outerPoint (p : Sphere₃ × I) : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨((1 + (p.2 : ℝ)) / 2) • (p.1 : EuclideanSpace ℝ (Fin 4)), by
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one,
      Real.norm_of_nonneg (by linarith [p.2.2.1])]
    linarith [p.2.2.2]⟩

theorem norm_outerPoint (p : Sphere₃ × I) :
    ‖(outerPoint p : EuclideanSpace ℝ (Fin 4))‖ = (1 + (p.2 : ℝ)) / 2 := by
  show ‖((1 + (p.2 : ℝ)) / 2) • (p.1 : EuclideanSpace ℝ (Fin 4))‖ = _
  rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one,
    Real.norm_of_nonneg (by linarith [p.2.2.1])]

theorem continuous_outerPoint : Continuous outerPoint := by
  unfold outerPoint
  fun_prop

/-- In the interior of the lens only the top is carried to the sphere. -/
theorem norm_shift_eq_one_iff {q : Sphere₃ × I} (hq : 2 * (1 - (q.2 : ℝ)) < q.1.1 0) :
    ‖shift q‖ = 1 ↔ q.2 = 1 := by
  constructor
  · intro h
    by_contra h1
    exact (norm_shift_lt_one hq (lt_of_le_of_ne q.2.2.2 fun h' => h1 (Subtype.ext h'))).ne h
  · intro h
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_shift_sq, h]
    simp

/-- The outer half of the lens, with its lower boundary removed, as a part of the cylinder: the
direction of the shifted point, and twice its norm less one. -/
def outerChart (v : Sphere₃) : OpenPartialHomeomorph (Sphere₃ × I) (Sphere₃ × I) where
  toFun q := (Manifold.SphereCone.radial v (shift q), projIcc 0 1 zero_le_one (2 * ‖shift q‖ - 1))
  invFun p := lens (outerPoint p)
  source := {q | 2 * (1 - (q.2 : ℝ)) < q.1.1 0 ∧ 1 / 2 < ‖shift q‖}
  target := {p | 0 < (p.2 : ℝ) ∧ ((p.2 : ℝ) < 1 ∨ 0 < p.1.1 0)}
  map_source' q hq := by
    have h1 := norm_shift_le_one hq.1.le
    have hp : ((projIcc (0 : ℝ) 1 zero_le_one (2 * ‖shift q‖ - 1) : I) : ℝ) = 2 * ‖shift q‖ - 1 :=
      congrArg Subtype.val (projIcc_of_mem _ ⟨by linarith [hq.2], by linarith⟩)
    refine ⟨by rw [hp]; linarith [hq.2], ?_⟩
    rw [hp]
    rcases h1.lt_or_eq with h | h
    · exact Or.inl (by linarith)
    · refine Or.inr ?_
      have h2 := (norm_shift_eq_one_iff hq.1).1 h
      have h3 : shift q = q.1 := PiLp.ext fun i => by
        fin_cases i <;> simp [shift, h2]
      rw [h3, Manifold.SphereCone.radial_coe]
      have := hq.1
      rw [h2] at this
      simpa using this
  map_target' p hp := by
    have hn := norm_outerPoint p
    refine ⟨?_, by rw [shift_lens, hn]; linarith [hp.1]⟩
    show 2 * (1 - (1 - (cap (outerPoint p) - (outerPoint p).1 0) / 4)) < cap (outerPoint p)
    rcases hp.2 with h | h
    · linarith [(abs_lt.1 (abs_lt_cap (show ‖(outerPoint p).1‖ < 1 by rw [hn]; linarith))).1]
    · have h0 : 0 < (outerPoint p).1 0 := mul_pos (by linarith [hp.1]) h
      have : 0 ≤ cap (outerPoint p) := Real.sqrt_nonneg _
      linarith
  left_inv' q hq := by
    have h1 := norm_shift_le_one hq.1.le
    have hp : ((projIcc (0 : ℝ) 1 zero_le_one (2 * ‖shift q‖ - 1) : I) : ℝ) = 2 * ‖shift q‖ - 1 :=
      congrArg Subtype.val (projIcc_of_mem _ ⟨by linarith [hq.2], by linarith⟩)
    refine lens_shift hq.1.le ?_
    show ((1 + ((projIcc (0 : ℝ) 1 zero_le_one (2 * ‖shift q‖ - 1) : I) : ℝ)) / 2) •
      (Manifold.SphereCone.radial v (shift q) : EuclideanSpace ℝ (Fin 4)) = shift q
    rw [hp, show (1 + (2 * ‖shift q‖ - 1)) / 2 = ‖shift q‖ by ring]
    exact Manifold.SphereCone.norm_smul_radial v (norm_pos_iff.1 (lt_trans (by norm_num) hq.2))
  right_inv' p hp := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show Manifold.SphereCone.radial v (shift (lens (outerPoint p))) = p.1
      rw [shift_lens]
      exact Manifold.SphereCone.radial_smul v (by linarith [hp.1]) p.1
    · show ((projIcc (0 : ℝ) 1 zero_le_one (2 * ‖shift (lens (outerPoint p))‖ - 1) : I) : ℝ) = p.2
      rw [shift_lens, norm_outerPoint, show 2 * ((1 + (p.2 : ℝ)) / 2) - 1 = p.2 by ring,
        projIcc_of_mem _ p.2.2]
  open_source := isOpen_interior.inter (isOpen_lt continuous_const continuous_shift.norm)
  open_target := by
    have h : Continuous fun p : Sphere₃ × I => (p.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have h' : Continuous fun p : Sphere₃ × I => p.1.1 0 := by fun_prop
    exact (isOpen_lt continuous_const h).inter ((isOpen_lt h continuous_const).union
      (isOpen_lt continuous_const h'))
  continuousOn_toFun := ((Manifold.SphereCone.continuousOn_radial v).comp
    continuous_shift.continuousOn fun q hq =>
      norm_pos_iff.1 (lt_trans (by norm_num) hq.2)).prodMk
    (continuous_projIcc.comp
      ((continuous_const.mul continuous_shift.norm).sub continuous_const)).continuousOn
  continuousOn_invFun := (continuous_lens.comp continuous_outerPoint).continuousOn

end Knot.SliceLens
