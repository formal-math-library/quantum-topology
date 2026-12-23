import Canon.Lemmas.SingularHomology.LoopChain

/-!
# The direction of the loop simplex

The homeomorphism of the standard one-simplex with the unit interval reads the coordinate at vertex
`1`, so the loop simplex runs counterclockwise from vertex `0` to vertex `1`, as the faces of the
annulus between two closed curves do.
-/

namespace FurtherNotions

/-- The loop simplex at the point with barycentric coordinates `(1 - t, t)` is `exp (2 π i t)`. -/
theorem loopSimplex_apply_one (x : stdSimplex ℝ (Fin 2)) :
    Circle.loopSimplex x = Circle.exp (2 * Real.pi * x 1) :=
  rfl

/-- A quarter of the way from vertex `0` to vertex `1` the loop simplex is at `i`, not at `-i`. -/
theorem loopSimplex_quarter (x : stdSimplex ℝ (Fin 2)) (hx : x 1 = 1 / 4) :
    (Circle.loopSimplex x : ℂ) = Complex.I := by
  rw [loopSimplex_apply_one, hx, Circle.coe_exp,
    show ((2 * Real.pi * (1 / 4) : ℝ) : ℂ) = Real.pi / 2 by push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

end FurtherNotions
