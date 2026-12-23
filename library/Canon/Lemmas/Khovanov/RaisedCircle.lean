import Canon.Topology.Knot.Khovanov.Diagram
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A circle lifted to height one

We build a crossingless plane diagram with a single component and nonzero heights: the
counterclockwise unit circle, placed at height `1` above the projection plane. This example tells
a diagram apart from its mirror image in that plane, and also from the same curve with its
direction reversed.
-/

namespace Khovanov.PlaneDiagram

open Real

/-- If the angles `2πa` and `2πb` agree in both cosine and sine, then `a` and `b` differ by an
integer. -/
theorem exists_int_of_cos_sin_two_pi
    {a b : ℝ}
    (hcos : cos (2 * π * a) =
      cos (2 * π * b))
    (hsin : sin (2 * π * a) =
      sin (2 * π * b)) :
    ∃ m : ℤ, b = a + m := by
  -- the difference of the two angles has cosine `1`
  have hdiff : Real.cos (2 * π * b - 2 * π * a) = 1 := by
    rw [Real.cos_sub, hcos, hsin]
    linear_combination Real.sin_sq_add_cos_sq (2 * π * b)
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 hdiff
  refine ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
  linear_combination (-1 : ℝ) * hm

/-- Differentiating the parametrised unit circle `x ↦ (cos 2πx, sin 2πx)` gives the vector
`2π (-sin 2πx, cos 2πx)`. -/
theorem hasDerivAt_cos_sin_two_pi
    (x : ℝ) : HasDerivAt
      (fun v : ℝ => (cos (2 * π * v), sin (2 * π * v)))
      (-sin (2 * π * x) * (2 * π),
        cos (2 * π * x) * (2 * π))
      x := by
  have hangle : HasDerivAt (fun v : ℝ => 2 * π * v) (2 * π) x :=
    ((hasDerivAt_id' x).const_mul (2 * π)).congr_deriv (mul_one _)
  have hfst := hangle.cos
  have hsnd := hangle.sin
  exact hfst.prodMk hsnd

/-- The plane diagram without crossings whose only component is the unit circle at height `1`,
parametrised by `t ↦ ((cos 2πt, sin 2πt), 1)`. -/
noncomputable def raisedCircle :
    PlaneDiagram where
  n := 1
  toFun _ u := ((cos (2 * π * u), sin (2 * π * u)), 1)
  smooth _ := by fun_prop
  periodic _ u := by simp only [mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]
  eq _ _ _ _ heq := ⟨Subsingleton.elim _ _,
    exists_int_of_cos_sin_two_pi (congrArg (·.1.1) heq) (congrArg (·.1.2) heq)⟩
  deriv_ne_zero _ u := by
    change deriv (fun v : ℝ => (cos (2 * π * v), sin (2 * π * v))) u ≠ 0
    rw [(hasDerivAt_cos_sin_two_pi u).deriv]
    intro hzero
    have hx : -sin (2 * π * u) * (2 * π) = 0 := by
      simpa only [Prod.fst_zero] using congrArg Prod.fst hzero
    have hy : cos (2 * π * u) * (2 * π) = 0 := by
      simpa only [Prod.snd_zero] using congrArg Prod.snd hzero
    -- the squared speed is `(2π)²`, which cannot vanish
    have hspeed : (2 * π) ^ 2 = 0 := by
      linear_combination (-sin (2 * π * u) * (2 * π)) * hx + (cos (2 * π * u) * (2 * π)) * hy
        - (2 * π) ^ 2 * Real.sin_sq_add_cos_sq (2 * π * u)
    exact pow_ne_zero 2 Real.two_pi_pos.ne' hspeed
  no_triple _ _ _ _ _ _ hplane _ := Or.inl (Prod.ext hplane rfl)
  transverse _ _ _ _ hplane hdist := absurd (Prod.ext hplane rfl) hdist
  finite := Set.finite_empty.subset fun _ ⟨_, _, _, _, hp, hq, hdist⟩ =>
    hdist (Prod.ext (hp.trans hq.symm) rfl)

/-- The explicit formula for the points of the raised circle. -/
theorem raisedCircle_toFun
    (j : Fin raisedCircle.n)
    (x : ℝ) : raisedCircle.toFun j x =
      ((cos (2 * π * x), sin (2 * π * x)), 1) := by
  rfl

end Khovanov.PlaneDiagram
