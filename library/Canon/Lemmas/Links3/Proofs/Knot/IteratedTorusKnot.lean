import Canon.Lemmas.SharedLemmasB.Proofs.IteratedTorusKnot

/-!
# Iterated torus knots of space and of the 3-sphere

`Canon.Knot.IsIteratedTorusKnot` speaks of knots of space, parametrised with period one, and builds
them from unknots by non-trivial cables that are read off solid tori.  `Knot.IsIteratedTorusKnot`
speaks of knots of the 3-sphere and asks for a chain of non-trivial cables that starts at a trivial
knot.  Space is the 3-sphere without a point, and a knot of space is an iterated torus knot in the
first sense exactly when its image in the 3-sphere is one in the second.

## Main results

* `Published3.Links.IteratedTorusKnot.isIteratedTorusKnot_iff`: knots of the 3-sphere.
* `Published3.Links.IteratedTorusKnot.exists_toSphere_iff`: knots of space.
-/

open Knot Metric
open scoped Manifold

namespace Published3.Links.IteratedTorusKnot

/-- Let the knot `k` of space represent the knot `K` of the 3-sphere.  Then `K` is an iterated torus
knot exactly when `k`, parametrised with period one, is one in the sense of the knots of space.
Every knot of the 3-sphere is represented by a knot of space. -/
theorem isIteratedTorusKnot_iff {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : K.IsotopicB k.toSphere) :
    Knot.IsIteratedTorusKnot K ↔ Canon.Knot.IsIteratedTorusKnot k.toPeriodOneKnot :=
  SharedLemmasB.isIteratedTorusKnot_iff h

/-- Every knot `J` of space with period one is the reparametrisation of a knot `k` of space with
period `2π`, and `J` is an iterated torus knot exactly when the image of `k` in the 3-sphere is
one. -/
theorem exists_toSphere_iff (J : Canon.Knot) :
    ∃ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, k.toPeriodOneKnot = J ∧
      (Canon.Knot.IsIteratedTorusKnot J ↔ Knot.IsIteratedTorusKnot k.toSphere) := by
  obtain ⟨k, rfl⟩ := SharedLemmasB.exists_toPeriodOneKnot_eq J
  exact ⟨k, rfl, (isIteratedTorusKnot_iff (.refl _)).symm⟩

end Published3.Links.IteratedTorusKnot
