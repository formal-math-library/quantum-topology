/-
Torus knots on the two solid tori of the Clifford splitting.
-/
import Canon.Knot.Torus
import Canon.Lemmas.Casson.CliffordSplitting
import Canon.Lemmas.Knot.Isotopy

/-!
# Torus knots on the Clifford splitting

The torus knot `T(p, q)` lies in both solid tori of the Clifford splitting, and its angle in the
lower and in the upper one is `t ↦ p t` and `t ↦ q t`.
-/

namespace Knot

open scoped Manifold
open Manifold3 Casson.CliffordSplitting

variable {p q : ℤ} (h : Int.gcd p q = 1)

/-- The coordinates of a point of a torus knot. -/
theorem torusKnot_clifford_coord (t : ℝ) :
    (torusKnot p q h 0 t : EuclideanSpace ℝ (Fin 4)) =
      !₂[(1 / √2) * Real.cos (q * t), (1 / √2) * Real.sin (q * t), (1 / √2) * Real.cos (p * t),
        (1 / √2) * Real.sin (p * t)] := by
  simp [torusKnot, torusLink, torusCurve, torusPoint, h]

/-- A torus knot lies in the lower solid torus. -/
theorem torusKnot_mem_lower (t : ℝ) : torusKnot p q h 0 t ∈ cliffordLowerSide := by
  simp [cliffordLowerSide, torusKnot_clifford_coord h, mul_pow,
    ← mul_add, Real.cos_sq_add_sin_sq]

/-- A torus knot lies in the upper solid torus. -/
theorem torusKnot_mem_upper (t : ℝ) : torusKnot p q h 0 t ∈ cliffordUpperSide := by
  simp [cliffordUpperSide, torusKnot_clifford_coord h, mul_pow,
    ← mul_add, Real.cos_sq_add_sin_sq]

/-- A point of the circle of radius `1/√2`. -/
theorem mk_cos_sin_eq_mul_exp (θ : ℝ) :
    (⟨(1 / √2) * Real.cos θ, (1 / √2) * Real.sin θ⟩ : ℂ) =
      ((1 / √2 : ℝ) : ℂ) * (Circle.exp θ : ℂ) := by
  refine Complex.ext ?_ ?_ <;>
    simp only [Circle.coe_exp, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The direction of the second pair of coordinates along a torus knot. -/
theorem lowerAngle_torusKnot (t : ℝ) :
    cliffordLowerAngle ⟨torusKnot p q h 0 t, torusKnot_mem_lower h t⟩ =
      Circle.exp (p * t) := by
  obtain ⟨_, he⟩ := Circle.eq_unitVector (u := Circle.exp (p * t)) (c := 1 / √2) (by positivity)
    (v := cliffordLowerPair ⟨torusKnot p q h 0 t, torusKnot_mem_lower h t⟩) (by
      rw [← mk_cos_sin_eq_mul_exp]
      simp [cliffordLowerPair, torusKnot_clifford_coord h])
  exact he.symm

/-- The direction of the first pair of coordinates along a torus knot. -/
theorem upperAngle_torusKnot (t : ℝ) :
    upperAngle ⟨torusKnot p q h 0 t, torusKnot_mem_upper h t⟩ = Circle.exp (q * t) := by
  obtain ⟨_, he⟩ := Circle.eq_unitVector (u := Circle.exp (q * t)) (c := 1 / √2) (by positivity)
    (v := cliffordLowerPair
      (cliffordSideSwap ⟨torusKnot p q h 0 t, torusKnot_mem_upper h t⟩)) (by
      rw [← mk_cos_sin_eq_mul_exp]
      simp [cliffordLowerPair, cliffordSideSwap, torusKnot_clifford_coord h])
  exact he.symm

end Knot
