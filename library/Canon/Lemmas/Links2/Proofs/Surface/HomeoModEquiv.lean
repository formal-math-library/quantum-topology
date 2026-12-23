/-
Conjugation of topological mapping classes by a homeomorphism in the proofs and in the official
version.
-/
import Canon.Published2.MappingClass.HomeoCongr
import Canon.Surface.Wajnryb.Proofs.HomeoConjugation

/-!
# Conjugation of mapping classes by a homeomorphism

The proofs conjugate the mapping classes of one surface without boundary and marked points to those
of another one by a homeomorphism that preserves the orientation.  This is the official isomorphism
of the two mapping class groups.

## Main result

* `Published2.Links.HomeoModEquiv.homeoModEquiv_eq_homeoCongr`: the isomorphisms agree.
-/

open Surface
open scoped Manifold ContDiff

namespace Published2.Links.HomeoModEquiv

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  [IsManifold (𝓡 2) ∞ S'] {o : Manifold.Orientation (𝓡 2) S} {o' : Manifold.Orientation (𝓡 2) S'}

/-- Conjugation of mapping classes by a homeomorphism that preserves the orientation, as the proofs
define it for surfaces without boundary and marked points, is the official isomorphism. -/
theorem homeoModEquiv_eq_homeoCongr {h : S ≃ₜ S'} (hh : o.HomeomorphPreserves o' h) :
    homeoModEquiv hh = MappingClass.homeoCongr h hh (Set.image_empty h) := by
  refine MulEquiv.ext fun φ => ?_
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  rfl

end Published2.Links.HomeoModEquiv
