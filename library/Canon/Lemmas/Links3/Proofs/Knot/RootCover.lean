/-
The cover of the 3-sphere by the roots of a function that cuts out a knot is the cyclic branched
cover over the knot.
-/
import Canon.Lemmas.BranchedCover.SphereFlattening
import Canon.Lemmas.CassonGordon.BranchedCover.RootCover
import Canon.Lemmas.Checks.Knot.CyclicCovers
import Canon.Lemmas.Topology.CircleClass
import Canon.Topology.ThreeManifold.FiberedClass

/-!
# The root cover and the cyclic branched covers over a knot

Let the function `g` cut out the knot `K` on the 3-sphere.

* The winding number of the phase of `g` on the group of the knot is the class that the phase
  induces on fundamental groups.
* The space of the points of the 3-sphere with an `n`-th root of `g`, with its projection, is up to
  a homeomorphism over the 3-sphere the only `n`-fold cyclic branched cover over `K`.

## Main results

* `Published3.Links.RootCover.inducedClassOfMap_phase`
* `Published3.Links.RootCover.isCyclicBranchedCoveringOverKnot_iff`
-/

open Metric
open scoped Manifold ContDiff

namespace Published3.Links.RootCover

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (C : Knot.CutOut K)

/-- The winding number of the phase of a function that cuts out a knot is the class induced by the
phase, as a map from the complement of the knot to the circle. -/
theorem inducedClassOfMap_phase (x : K.complement) (a : FundamentalGroup K.complement x) :
    Circle.inducedClassOfMap C.u x (MulOpposite.op a) = C.windingHom x a :=
  Circle.ofAdd_round_monodromy_exp (C.u x) (FundamentalGroup.map C.u x a)

/-- **The root cover is the cyclic branched cover.** A map to the 3-sphere is an `n`-fold cyclic
branched cover over the knot exactly when a homeomorphism carries it to the projection of the space
of the `n`-th roots of a function that cuts out the knot. -/
theorem isCyclicBranchedCoveringOverKnot_iff (n : ℕ) [NeZero n] {M : Type*} [TopologicalSpace M]
    (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsCyclicBranchedCoveringOverKnot K.carrier n p ↔
      ∃ h : M ≃ₜ C.rootCover n, ∀ x, C.proj n (h x) = p x := by
  refine ⟨fun hp => Checks.CyclicCovers.exists_homeomorph (Homeomorph.refl _) (Set.image_id _) hp
    (C.isCyclicBranchedCoveringOverKnot_proj n), fun ⟨h, hh⟩ => ?_⟩
  obtain rfl : C.proj n ∘ h = p := funext hh
  exact (C.isCyclicBranchedCoveringOverKnot_proj n).comp_homeomorph h

end Published3.Links.RootCover
