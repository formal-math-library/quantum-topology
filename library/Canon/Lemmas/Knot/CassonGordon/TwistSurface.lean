/-
An explicit surface of genus one made of two plumbed bands.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two plumbed bands on a torus

The torus `(ρ - 2)² + z² = 1`, `ρ` the distance to the third axis, contains the horizontal circle
of radius `2` at height `-1` and the circle of radius `1` about `(2, 0, 0)` in the plane `y = 0`.
The part `(ρ - x)(1 + z) ≤ 4ρ/101` is a neighbourhood of the two circles: two plumbed untwisted
bands.  This file gives the two equations of this set and their gradients on the torus.

## Main results

* `Knot.TwistModel.fderiv_levelFun`, `Knot.TwistModel.fderiv_holeFun`: the two differentials.
* `Knot.TwistModel.exists_tangent`: they are independent along the edge.
-/

open scoped ContDiff Topology
open Real Set Filter

noncomputable section

namespace Knot.TwistModel

/-- The distance to the third axis, smoothed off the torus. -/
def radius (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  √(p 0 ^ 2 + p 1 ^ 2 + smoothTransition (1 / 2 - (p 0 ^ 2 + p 1 ^ 2)) / 2)

theorem radius_radicand_pos (p : EuclideanSpace ℝ (Fin 3)) :
    0 < p 0 ^ 2 + p 1 ^ 2 + smoothTransition (1 / 2 - (p 0 ^ 2 + p 1 ^ 2)) / 2 := by
  have h0 : 0 ≤ p 0 ^ 2 + p 1 ^ 2 := by positivity
  rcases h0.eq_or_lt with h | h
  · have := smoothTransition.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← h, sub_zero]
    linarith
  · linarith [smoothTransition.nonneg (1 / 2 - (p 0 ^ 2 + p 1 ^ 2))]

theorem radius_pos (p : EuclideanSpace ℝ (Fin 3)) : 0 < radius p :=
  sqrt_pos.2 (radius_radicand_pos p)

theorem contDiff_radius : ContDiff ℝ ∞ radius := by
  unfold radius
  refine ContDiff.sqrt ?_ fun p => (radius_radicand_pos p).ne'
  have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 ^ 2 + p 1 ^ 2 := by fun_prop
  exact h0.add ((smoothTransition.contDiff.comp (contDiff_const.sub h0)).div_const 2)

/-- Away from the axis the radius is the distance to the axis. -/
theorem sq_radius {p : EuclideanSpace ℝ (Fin 3)} (h : 1 / 2 ≤ p 0 ^ 2 + p 1 ^ 2) :
    radius p ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [radius, sq_sqrt (radius_radicand_pos p).le,
    smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- A radius at least one is the distance to the axis. -/
theorem half_le_of_one_le_radius {p : EuclideanSpace ℝ (Fin 3)} (h : 1 ≤ radius p) :
    1 / 2 ≤ p 0 ^ 2 + p 1 ^ 2 := by
  by_contra hlt
  have h1 : 1 ≤ radius p ^ 2 := one_le_pow₀ h
  rw [radius, sq_sqrt (radius_radicand_pos p).le] at h1
  linarith [smoothTransition.le_one (1 / 2 - (p 0 ^ 2 + p 1 ^ 2))]

/-- The equation of the torus. -/
def levelFun (p : EuclideanSpace ℝ (Fin 3)) : ℝ := (radius p - 2) ^ 2 + p 2 ^ 2 - 1

/-- The function that cuts the bands out of the torus. -/
def holeFun (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  4 / 101 * radius p - (radius p - p 0) * (1 + p 2)

/-- The two plumbed bands. -/
def surface : Set (EuclideanSpace ℝ (Fin 3)) := {p | levelFun p = 0 ∧ 0 ≤ holeFun p}

theorem contDiff_levelFun : ContDiff ℝ ∞ levelFun :=
  ((contDiff_radius.sub contDiff_const).pow 2).add (by fun_prop) |>.sub contDiff_const

theorem contDiff_holeFun : ContDiff ℝ ∞ holeFun :=
  (contDiff_const.mul contDiff_radius).sub
    ((contDiff_radius.sub (by fun_prop)).mul (by fun_prop))

theorem torus_bounds {p : EuclideanSpace ℝ (Fin 3)} (hp : levelFun p = 0) :
    1 ≤ radius p ∧ radius p ≤ 3 ∧ -1 ≤ p 2 ∧ p 2 ≤ 1 ∧
      radius p ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  simp only [levelFun] at hp
  have h1 : 1 ≤ radius p := by nlinarith
  exact ⟨h1, by nlinarith, by nlinarith, by nlinarith, sq_radius (half_le_of_one_le_radius h1)⟩

/-- The positive unit normal of the bands, towards the inside of the torus. -/
def normal (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-((radius p - 2) * p 0 / radius p), -((radius p - 2) * p 1 / radius p), -p 2]

/-- The gradient of `holeFun` on the torus. -/
def holeGrad (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[4 / 101 * (p 0 / radius p) - (p 0 / radius p - 1) * (1 + p 2),
    4 / 101 * (p 1 / radius p) - p 1 / radius p * (1 + p 2), -(radius p - p 0)]

theorem contDiff_normal : ContDiff ℝ ∞ normal := by
  rw [contDiff_euclidean]
  intro i
  have hr := contDiff_radius
  have hne : ∀ p, radius p ≠ 0 := fun p => (radius_pos p).ne'
  fin_cases i
  · exact (((hr.sub contDiff_const).mul (by fun_prop)).div hr hne).neg
  · exact (((hr.sub contDiff_const).mul (by fun_prop)).div hr hne).neg
  · show ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => -p 2
    fun_prop

theorem norm_normal {p : EuclideanSpace ℝ (Fin 3)} (hp : levelFun p = 0) : ‖normal p‖ = 1 := by
  have hr := (radius_pos p).ne'
  have h2 := (torus_bounds hp).2.2.2.2
  rw [← sq_eq_sq₀ (norm_nonneg _) one_pos.le, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [levelFun] at hp
  simp only [normal, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, norm_neg, Real.norm_eq_abs, sq_abs]
  field_simp
  linear_combination (radius p ^ 2) * hp - (radius p - 2) ^ 2 * h2

theorem hasFDerivAt_radius {p : EuclideanSpace ℝ (Fin 3)} (h : 1 ≤ radius p)
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ radius p v = (p 0 * v 0 + p 1 * v 1) / radius p := by
  have hs := sq_radius (half_le_of_one_le_radius h)
  have hev : ∀ᶠ q in 𝓝 p, radius q ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
    have hc : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 ^ 2 + q 1 ^ 2 := by fun_prop
    filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds (show
      (1 : ℝ) / 2 < p 0 ^ 2 + p 1 ^ 2 by nlinarith))] with q hq using sq_radius hq.le
  have hd : DifferentiableAt ℝ radius p := contDiff_radius.differentiable (by simp) p
  have h0 : ∀ i : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) p := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have key := congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => T v)
    (((hd.hasFDerivAt.pow 2).congr_of_eventuallyEq (EventuallyEq.symm hev)).unique
      (((h0 0).pow 2).add ((h0 1).pow 2)))
  simp at key
  rw [eq_div_iff (radius_pos p).ne']
  linarith

theorem fderiv_levelFun {p : EuclideanSpace ℝ (Fin 3)} (hp : levelFun p = 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ levelFun p v = -2 * inner ℝ (normal p) v := by
  have hd : DifferentiableAt ℝ radius p := contDiff_radius.differentiable (by simp) p
  have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have h : HasFDerivAt levelFun _ p :=
    (((hd.hasFDerivAt.sub_const 2).pow 2).add (h2.pow 2)).sub_const 1
  rw [h.fderiv]
  simp [hasFDerivAt_radius (torus_bounds hp).1, normal, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem fderiv_holeFun {p : EuclideanSpace ℝ (Fin 3)} (hp : levelFun p = 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ holeFun p v = inner ℝ (holeGrad p) v := by
  have hd : DifferentiableAt ℝ radius p := contDiff_radius.differentiable (by simp) p
  have h0 : ∀ i : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) p := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have h : HasFDerivAt holeFun _ p :=
    (hd.hasFDerivAt.const_mul (4 / 101)).sub
      ((hd.hasFDerivAt.sub (h0 0)).mul ((h0 2).const_add 1))
  rw [h.fderiv]
  simp [hasFDerivAt_radius (torus_bounds hp).1, holeGrad, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- Along the edge the two gradients are independent: a direction tangent to the torus leaves the
bands. -/
theorem exists_tangent {p : EuclideanSpace ℝ (Fin 3)} (hp : levelFun p = 0) (hh : holeFun p = 0) :
    ∃ u : EuclideanSpace ℝ (Fin 3), inner ℝ (normal p) u = 0 ∧ 0 < inner ℝ (holeGrad p) u := by
  obtain ⟨h1, -, hz, hz', h2⟩ := torus_bounds hp
  have hr := radius_pos p
  simp only [levelFun] at hp
  simp only [holeFun] at hh
  set r := radius p with hrdef
  refine ⟨-p 1 • !₂[-p 1, p 0, 0] + -(r - 2) • !₂[-p 2 * p 0 / r, -p 2 * p 1 / r, r - 2],
    ?_, ?_⟩
  · simp [normal, PiLp.inner_apply, Fin.sum_univ_three, ← hrdef]
    field_simp
    linear_combination (r - 2) ^ 2 * p 2 * h2
  · have key : inner ℝ (holeGrad p)
        (-p 1 • !₂[-p 1, p 0, 0] + -(r - 2) • !₂[-p 2 * p 0 / r, -p 2 * p 1 / r, r - 2]) =
        p 1 ^ 2 * (1 + p 2) + (r - p 0) * (r - 2) ^ 2 := by
      simp [holeGrad, PiLp.inner_apply, Fin.sum_univ_three, ← hrdef]
      linear_combination (norm := (field_simp; ring)) (r - 2) * p 2 / r * hh -
        (r - 2) * p 2 / r ^ 2 * (4 / 101 - (1 + p 2)) * h2
    rw [key]
    have h1z : 0 < 1 + p 2 := by
      rcases (show 0 ≤ 1 + p 2 by linarith).eq_or_lt with h | h
      · rw [← h] at hh
        nlinarith
      · exact h
    have h2z : 0 < r - p 0 := by
      rcases le_or_gt r (p 0) with h | h
      · nlinarith
      · linarith
    by_contra hle
    have hy : p 1 ^ 2 * (1 + p 2) = 0 := by
      nlinarith [mul_nonneg (sq_nonneg (p 1)) h1z.le, mul_nonneg h2z.le (sq_nonneg (r - 2))]
    have hr2 : (r - p 0) * (r - 2) ^ 2 = 0 := by
      nlinarith [mul_nonneg (sq_nonneg (p 1)) h1z.le, mul_nonneg h2z.le (sq_nonneg (r - 2))]
    have hy0 : p 1 = 0 := by simpa [h1z.ne'] using hy
    have hr0 : r = 2 := by simpa [h2z.ne', sub_eq_zero] using hr2
    rw [hy0] at h2
    rw [hr0] at h2 hh hp
    have : (p 0 - 2) * (p 0 + 2) = 0 := by linear_combination -h2
    have : (p 2 - 1) * (p 2 + 1) = 0 := by linear_combination hp
    rcases mul_eq_zero.1 this with h | h <;> nlinarith

end Knot.TwistModel
