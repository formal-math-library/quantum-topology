/-
Polar coordinates of the plane and of the half space.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Polar coordinates of the plane and of the half space

A half space of dimension three without its origin is the product of a closed disc with a half
line: a point is given by its distance from the origin and by the stereographic projection of its
direction.  On the boundary plane these are polar coordinates.  The half line is the positive or the
negative one, so that both ends of a band of discs are half spaces without their origins.

## Main definitions

* `UniversalPairing.Disc`: the closed unit disc.
* `UniversalPairing.spherical`: the coordinates of the half space.

## Main results

* `UniversalPairing.isLocalDiffeomorphAt_spherical`: the coordinates of the half space are smooth,
  with smooth inverse, across the boundary plane.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

/-- The closed unit disc. -/
abbrev Disc : Type := closedBall (0 : ℂ) 1

/-- A point of the circle as a point of the rim of the disc. -/
def rimPoint (u : Circle) : Disc := ⟨u, by simp [Circle.norm_coe]⟩

/-- The points of the disc of norm one are those of the rim. -/
theorem exists_rimPoint_eq {z : Disc} (hz : ‖(z : ℂ)‖ = 1) : ∃ u, rimPoint u = z :=
  ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩

/-- The sign of a side. -/
def sideSign (b : Bool) : ℝ := if b then 1 else -1

theorem sideSign_mul_self (b : Bool) : sideSign b * sideSign b = 1 := by
  cases b <;> simp [sideSign]

theorem abs_sideSign (b : Bool) : |sideSign b| = 1 := by
  cases b <;> simp [sideSign]

/-- On its side the distance from the middle is the sign times the height. -/
theorem abs_eq_sideSign_mul {b : Bool} {r : ℝ} (hr : 0 < sideSign b * r) :
    |r| = sideSign b * r := by
  rw [← abs_of_pos hr, abs_mul, abs_sideSign, one_mul]

/-- The last two coordinates of a point of space. -/
def lastTwo (x : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨x 1, x 2⟩

/-- Spherical coordinates: the stereographic projection of the direction, and the distance from the
origin with a sign. -/
def spherical (b : Bool) (x : EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ :=
  ((‖x‖ + x 0)⁻¹ • lastTwo x, sideSign b * ‖x‖)

/-- The point with given spherical coordinates. -/
def sphericalPoint (q : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (|q.2| / (1 + ‖q.1‖ ^ 2)) • !₂[1 - ‖q.1‖ ^ 2, 2 * q.1.re, 2 * q.1.im]

theorem norm_sq_eq_add (x : EuclideanSpace ℝ (Fin 3)) : ‖x‖ ^ 2 = x 0 ^ 2 + ‖lastTwo x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
  simp only [Real.norm_eq_abs, sq_abs, lastTwo]
  ring

/-- The first spherical coordinate has the norm that belongs to the height. -/
theorem one_add_norm_sq_spherical {b : Bool} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : 0 < ‖x‖ + x 0) : (1 + ‖(spherical b x).1‖ ^ 2) * (‖x‖ + x 0) = 2 * ‖x‖ ∧
      (1 - ‖(spherical b x).1‖ ^ 2) * (‖x‖ + x 0) = 2 * x 0 := by
  have h : ‖(spherical b x).1‖ ^ 2 * (‖x‖ + x 0) = ‖x‖ - x 0 := by
    rw [spherical, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg hx.le,
      show ‖lastTwo x‖ ^ 2 = (‖x‖ - x 0) * (‖x‖ + x 0) by linarith [norm_sq_eq_add x]]
    field_simp
  constructor <;> linarith

theorem sphericalPoint_spherical {b : Bool} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : 0 < ‖x‖ + x 0) : sphericalPoint (spherical b x) = x := by
  obtain ⟨h1, h2⟩ := one_add_norm_sq_spherical (b := b) hx
  have hn : 0 < 1 + ‖(spherical b x).1‖ ^ 2 := by positivity
  have hr : |(spherical b x).2| = ‖x‖ := by
    rw [spherical, abs_mul, abs_sideSign, one_mul, abs_norm]
  have hc : |(spherical b x).2| / (1 + ‖(spherical b x).1‖ ^ 2) = (‖x‖ + x 0) / 2 := by
    rw [hr, div_eq_div_iff hn.ne' two_ne_zero]
    linarith
  have hre : ((‖x‖ + x 0)⁻¹ • lastTwo x).re = (‖x‖ + x 0)⁻¹ * x 1 := Complex.smul_re _ _
  have him : ((‖x‖ + x 0)⁻¹ • lastTwo x).im = (‖x‖ + x 0)⁻¹ * x 2 := Complex.smul_im _ _
  ext i
  rw [sphericalPoint, hc]
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    linarith
  · change (‖x‖ + x 0) / 2 * (2 * ((‖x‖ + x 0)⁻¹ • lastTwo x).re) = x 1
    rw [hre]
    field_simp
  · change (‖x‖ + x 0) / 2 * (2 * ((‖x‖ + x 0)⁻¹ • lastTwo x).im) = x 2
    rw [him]
    field_simp

theorem norm_sphericalPoint (q : ℂ × ℝ) : ‖sphericalPoint q‖ = |q.2| := by
  have hn : 0 < 1 + ‖q.1‖ ^ 2 := by positivity
  have h : ‖(!₂[1 - ‖q.1‖ ^ 2, 2 * q.1.re, 2 * q.1.im] : EuclideanSpace ℝ (Fin 3))‖ =
      1 + ‖q.1‖ ^ 2 := by
    rw [← abs_of_pos hn, ← abs_norm, ← sq_eq_sq_iff_abs_eq_abs, norm_sq_eq_add, Complex.sq_norm,
      Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [Matrix.cons_val_zero, lastTwo, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [sphericalPoint, norm_smul, h, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']

theorem sphericalPoint_zero (q : ℂ × ℝ) :
    sphericalPoint q 0 = |q.2| * ((1 - ‖q.1‖ ^ 2) / (1 + ‖q.1‖ ^ 2)) := by
  simp only [sphericalPoint, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
  ring

theorem spherical_sphericalPoint {b : Bool} {q : ℂ × ℝ} (hq : 0 < sideSign b * q.2) :
    0 < ‖sphericalPoint q‖ + sphericalPoint q 0 ∧ spherical b (sphericalPoint q) = q := by
  have hn : 0 < 1 + ‖q.1‖ ^ 2 := by positivity
  have hr : 0 < |q.2| := (abs_eq_sideSign_mul hq).symm ▸ hq
  have h : ‖sphericalPoint q‖ + sphericalPoint q 0 = 2 * |q.2| / (1 + ‖q.1‖ ^ 2) := by
    rw [norm_sphericalPoint, sphericalPoint_zero]
    field_simp
    ring
  refine ⟨h ▸ by positivity, Prod.ext ?_ ?_⟩
  · rw [spherical, h]
    refine Complex.ext ((Complex.smul_re _ _).trans ?_) ((Complex.smul_im _ _).trans ?_)
    · change (2 * |q.2| / (1 + ‖q.1‖ ^ 2))⁻¹ * (|q.2| / (1 + ‖q.1‖ ^ 2) * (2 * q.1.re)) = q.1.re
      field_simp
    · change (2 * |q.2| / (1 + ‖q.1‖ ^ 2))⁻¹ * (|q.2| / (1 + ‖q.1‖ ^ 2) * (2 * q.1.im)) = q.1.im
      field_simp
  · rw [spherical, norm_sphericalPoint, abs_eq_sideSign_mul hq, ← mul_assoc, sideSign_mul_self,
      one_mul]

/-- Spherical coordinates are smooth, with smooth inverse. -/
theorem isLocalDiffeomorphAt_spherical (b : Bool) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : 0 < ‖x‖ + x 0) :
    IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ (spherical b) x := by
  have hne : ∀ y : EuclideanSpace ℝ (Fin 3), 0 < ‖y‖ + y 0 → y ≠ 0 := by
    rintro _ h rfl
    simp at h
  have hlast : ContDiff ℝ ∞ lastTwo := by
    have : lastTwo = fun x => x 1 • (1 : ℂ) + x 2 • Complex.I := funext fun x =>
      Complex.ext (by simp [lastTwo]) (by simp [lastTwo])
    rw [this]
    fun_prop
  exact ⟨{ toFun := spherical b
           invFun := sphericalPoint
           source := {y | 0 < ‖y‖ + y 0}
           target := {q | 0 < sideSign b * q.2}
           map_source' := fun y hy => by
             show 0 < sideSign b * (sideSign b * ‖y‖)
             rw [← mul_assoc, sideSign_mul_self, one_mul]
             exact norm_pos_iff.2 (hne y hy)
           map_target' := fun q hq => (spherical_sphericalPoint hq).1
           left_inv' := fun y hy => sphericalPoint_spherical hy
           right_inv' := fun q hq => (spherical_sphericalPoint hq).2
           open_source := isOpen_lt continuous_const (by fun_prop)
           open_target := isOpen_lt continuous_const (by fun_prop)
           contMDiffOn_toFun := ContDiffOn.contMDiffOn fun y hy => by
             have h1 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖) y :=
               contDiffAt_norm ℝ (hne y hy)
             exact (((h1.add (by fun_prop)).inv (ne_of_gt hy)).smul hlast.contDiffAt |>.prodMk
               (contDiffAt_const.mul h1)).contDiffWithinAt
           contMDiffOn_invFun := ContDiffOn.contMDiffOn fun q hq => by
             have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => |q.2|) q := by
               refine (contDiffAt_const.mul contDiffAt_snd).congr_of_eventuallyEq
                 (f := fun q : ℂ × ℝ => sideSign b * q.2) ?_
               filter_upwards [(isOpen_lt continuous_const (by fun_prop) :
                 IsOpen {q : ℂ × ℝ | 0 < sideSign b * q.2}).mem_nhds hq] with r hr
                 using abs_eq_sideSign_mul hr
             have h2 : ContDiff ℝ ∞ fun q : ℂ × ℝ => ‖q.1‖ ^ 2 :=
               (contDiff_norm_sq ℝ).comp contDiff_fst
             have h3 : ContDiff ℝ ∞ fun q : ℂ × ℝ =>
                 (!₂[1 - ‖q.1‖ ^ 2, 2 * q.1.re, 2 * q.1.im] : EuclideanSpace ℝ (Fin 3)) := by
               refine contDiff_euclidean.2 fun i => ?_
               fin_cases i
               · exact contDiff_const.sub h2
               · exact contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_fst)
               · exact contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_fst)
             exact ((h1.div (contDiffAt_const.add h2.contDiffAt) (by positivity)).smul
               h3.contDiffAt).contDiffWithinAt }, hx, fun _ _ => rfl⟩

end UniversalPairing
