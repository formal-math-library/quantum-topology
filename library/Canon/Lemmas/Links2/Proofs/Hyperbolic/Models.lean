import Canon.Lemmas.Links2.Proofs.Hyperbolic.ConvexHull

/-!
# The two official models of the upper half-space

The library has hyperbolic 3-space as `UpperHalfSpace`, with points `(x, y, t)` of `ℝ³`, and as
`Hyperbolic.UpperHalfSpace`, with points `(z, t)` of `ℂ × ℝ`.  The identity of the coordinates,
`HyperbolicHull.toPair`, keeps the hyperbolic distance.

## Main result

* `hyperbolicDist_toPair`: the two models are isometric.
-/

namespace Published2.Links.HyperbolicHull

/-- The horizontal coordinate. -/
theorem toPair_z (p : UpperHalfSpace) : (toPair p).z = ⟨p.1 0, p.1 1⟩ := rfl

/-- The height. -/
theorem toPair_t (p : UpperHalfSpace) : (toPair p).t = p.1 2 := rfl

/-- **The two models are isometric**: the identity of the coordinates keeps the distance. -/
theorem hyperbolicDist_toPair (p q : UpperHalfSpace) :
    Hyperbolic.UpperHalfSpace.hyperbolicDist (toPair p) (toPair q) =
      UpperHalfSpace.hyperbolicDist p q := by
  rw [← HalfSpace.dist_metricSpaceAux_toOtherEquiv, ← HalfSpace.dist_metricSpaceAux_point]
  rfl

end Published2.Links.HyperbolicHull
