/-
Rotations about the third axis, and the turned knots.
-/
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.Rotation
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.Basic

/-!
# Rotations about the third axis

A rotation about the third axis is an isometry from each knot to the turned knot.

## Main definitions

* `KnotContact.axisTurn a`: the rotation by `a`.
* `KnotContact.KnotIsometry.turn K a`: the isometry from `K` to the turned knot.

## Main results

* `KnotContact.planar_axisTurn`: in the plane a rotation multiplies by `exp (a * I)`.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- The rotation by `a` about the third axis. -/
def axisTurn (a : ℝ) : Space ≃ₗᵢ[ℝ] Space :=
  let f (a : ℝ) : Space →ₗ[ℝ] Space :=
    { toFun v := !₂[Real.cos a * v 0 - Real.sin a * v 1, Real.sin a * v 0 + Real.cos a * v 1, v 2]
      map_add' v w := by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' t v := by
        ext i
        fin_cases i <;> simp <;> ring }
  have h (a b : ℝ) (hab : a + b = 0) : f a ∘ₗ f b = .id := by
    obtain rfl : b = -a := by linarith
    refine LinearMap.ext fun v => ?_
    have := Real.sin_sq_add_cos_sq a
    ext i
    fin_cases i
    · simp [f]
      linear_combination v 0 * this
    · simp [f]
      linear_combination v 1 * this
    · simp [f]
  (LinearEquiv.ofLinearMap (f a) (f (-a)) (h _ _ (by ring)) (h _ _ (by ring))).isometryOfInner
    fun v w => by
      simp [f, PiLp.inner_apply, Fin.sum_univ_three]
      linear_combination (v 0 * w 0 + v 1 * w 1) * Real.sin_sq_add_cos_sq a

theorem axisTurn_apply (a : ℝ) (v : Space) : axisTurn a v =
    !₂[Real.cos a * v 0 - Real.sin a * v 1, Real.sin a * v 0 + Real.cos a * v 1, v 2] :=
  rfl

/-- In the plane a rotation multiplies by a unit complex number. -/
theorem planar_axisTurn (a : ℝ) (v : Space) :
    planar (axisTurn a v) = Complex.exp (a * Complex.I) * planar v := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  refine Complex.ext ?_ ?_ <;> simp [axisTurn_apply, planar, add_comm]

/-- Rotations compose by the sum of the angles. -/
theorem axisTurn_eq_of_exp {a b c : ℝ} (h : Complex.exp (a * Complex.I) =
    Complex.exp (b * Complex.I) * Complex.exp (c * Complex.I)) (v : Space) :
    axisTurn a v = axisTurn b (axisTurn c v) := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] at h1 h2
  ext i
  fin_cases i <;> simp [axisTurn_apply, h1, h2] <;> ring

/-- A rotation keeps the vector product. -/
theorem cross_axisTurn (a : ℝ) (v w : Space) :
    cross (axisTurn a v) (axisTurn a w) = axisTurn a (cross v w) := by
  ext i
  fin_cases i <;> simp [axisTurn_apply, cross, crossProduct] <;> [ring; ring;
    linear_combination (v 0 * w 1 - v 1 * w 0) * Real.sin_sq_add_cos_sq a]

/-- The isometry from a knot to the knot turned by `a` about the third axis. -/
def KnotIsometry.turn (K : SpaceKnot) (a : ℝ) :
    KnotIsometry K (K.mapEquiv (axisTurn a).toContinuousLinearEquiv) where
  map := axisTurn a
  sign := 1
  sign_mul_self := one_mul 1
  map_cross v w := by rw [cross_axisTurn, one_smul]
  slope := 1
  slope_mul_self := one_mul 1
  shift := 0
  map_knot s := by simp

end KnotContact

end
