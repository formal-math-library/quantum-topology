/-
The closed four-manifold of a triangle of surgeries, cut along a level: a sum along a circle, and
reflections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Isotopy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.LatitudeCoord
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Sum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Level
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Monomial

/-!
# Parts of the four-manifold of a triangle

The closed four-manifold of a triangle of surgeries, cut along a level, is the sum of the projective
plane and the cylinder over this level along a circle of latitude.  It has reflections in the two
lines of the plane which do not meet the level.

## Main definitions

* `FurtherProofs.InstantonKnot.Circuit.IsLevelSum`: the coordinates of the two sides of the sum.
* `FurtherProofs.InstantonKnot.Circuit.IsReflection`: reflections in a line.
-/

open scoped Manifold ContDiff
open Set Manifold Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

variable {Y Y' : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  {τ : Circle × ℂ → Y} (hτ : IsTube τ) (χ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y' ∞) (k : Fin 3)
  (c : ℝ → Circle) {M : Type*} [TopologicalSpace M] (a : M → Circuit hτ)

/-- The map `a` carries the two sides of the sum `S` to the closed four-manifold without the level
`k`.  On the side of the plane the homogeneous coordinates are exchanged and multiplied by positive
numbers, which depend on their parts only and are constant off the tube.  On the side of the
cylinder the points of the tube move along the rays from its core, as far as their distances from
the core and the time say, and far out the coordinates are those over the circle. -/
structure IsLevelSum (S : CircleSum Y' ProjectivePlane M (latitudeMap (1 / 2)) Real.pi) : Prop where
  exists_apply_inner : ∃ s : (Fin 3 → ℝ) → Fin 3 → ℝ, ∀ p ∈ S.inner.source, ∃ q : planePart,
    a (S.inner p) = plane hτ q ∧ q = monomial (Equiv.subLeft (k + 2)) (s fun j => share j p) p
  exists_apply_inner_eq : ∃ s : Fin 3 → ℝ, ∀ p ∉ latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ S.radius 2},
    ∃ q : planePart, a (S.inner p) = plane hτ q ∧ q = monomial (Equiv.subLeft (k + 2)) s p
  apply_outer_mem {q : ℝ × Y'} : q ∈ S.outer.source →
    a (S.outer q) ∈ range (outer hτ) ∪ height hτ ⁻¹' arc k
  exists_apply_outer : ∃ l : ℝ × ℝ → ℝ, (∀ x, 0 < l x) ∧ ∀ t z w,
    (t, S.tube (z, w)) ∈ S.outer.source → levelMap hτ χ S.tube k (a (S.outer (t, S.tube (z, w)))) =
      (c (l (t, ‖w‖) * t), S.tube (z, l (t, ‖w‖) * w))
  exists_apply_outer_eq : ∃ m, ∀ q ∈ S.outer.source,
    (q.2 ∉ range S.tube ∨ m ≤ |q.1| ∨ ∃ z w, m ≤ ‖w‖ ∧ q.2 = S.tube (z, w)) →
      levelMap hτ χ S.tube k (a (S.outer q)) = (c q.1, q.2)

omit [TopologicalSpace M] in
/-- In the coordinates `a` the map `r` is the reflection in the line `i` of the plane.  It moves
only points near the line; the larger `b`, the nearer. -/
structure IsReflection (i : Fin 3) (b : ℝ) (r : M → M) : Prop where
  apply_eq {x : M} {q q' : planePart} : a x = plane hτ q →
    (q' : ProjectivePlane) = planeEquiv i (fun s => phase 1 (b * s)) q → a (r x) = plane hτ q'
  apply_eq_self {x : M} : (∀ q : planePart, a x = plane hτ q → 1 / 5 ≤ b * share i q) → r x = x

end FurtherProofs.InstantonKnot.Circuit
