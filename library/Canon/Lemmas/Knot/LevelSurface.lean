/-
Surfaces in `ℝ³ × ℝ` under the level `1` that meet this level in a knot.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Knot.LevelChart
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Level surfaces over a knot

A slice surface of a knot lies in the unit ball of `ℝ⁴`.  After an inversion at a point of the
unit sphere the ball becomes a half-space, and the surface becomes a compact surface in
`ℝ³ × ℝ` under the level `1` whose top is a knot of `ℝ³` at the level `1`.  This file holds the
predicate for such surfaces; the second coordinate is the height.

## Main definitions

* `Knot.IsLevelSurface F k`: the compact subset `F` of `ℝ³ × ℝ` is a smooth surface under the
  level `1`, at positive heights, that meets the level `1` exactly in the knot `k`, transversally.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The subset `F` of `ℝ³ × ℝ` is a *level surface* over the knot `k` of `ℝ³`: it is compact,
every point of `F` has a level chart of `F` below the level `1` (`Knot.IsLevelChart`: a
diffeomorphism `φ` from an open subset of `ℝ³ × ℝ` onto an open subset of `ℝ⁴` that carries the
points of height at most `1` in its domain onto the part of the half-space `y₀ ≥ 0` in its
range, and the part of `F` in its domain onto the part of the half-plane `y₀ ≥ 0`,
`y₂ = y₃ = 0` in its range), all heights on `F` are positive, and the points of `F` at the height
`1` are the points `(k t, 1)` of the knot `k`. -/
structure IsLevelSurface (F : Set (EuclideanSpace ℝ (Fin 3) × ℝ))
    (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) : Prop where
  /-- The surface is compact. -/
  isCompact : IsCompact F
  /-- Every point of the surface has a level chart below the level `1`. -/
  chart : ∀ p ∈ F, ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3) × ℝ)
      (EuclideanSpace ℝ (Fin 4)), IsLevelChart F 1 φ ∧ p ∈ φ.source
  /-- All heights on the surface are positive. -/
  pos : ∀ x ∈ F, 0 < x.2
  /-- The points of the surface at the height `1` are the points of the knot. -/
  top : F ∩ {x | x.2 = 1} = Set.range fun t => (k 0 t, (1 : ℝ))

end Knot
