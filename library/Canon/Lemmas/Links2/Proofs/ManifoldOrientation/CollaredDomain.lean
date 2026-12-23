import Canon.Lemmas.Links2.Proofs.ManifoldOrientation.Induced
import Canon.Other.Proofs.Lemmas.Manifold.CollaredDomain

/-!
# The orientation of a domain with collared boundary

The proofs orient a compact domain of Euclidean space with collared boundary as a part of space.
This is the official pull-back of the standard orientation along the inclusion.

## Main results

* `Published2.Links.ManifoldOrientation.otherEquiv_comap_collaredDomain`.
-/

open scoped Manifold ContDiff

namespace Published2.Links.ManifoldOrientation

variable {d : ℕ} {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin d)) T]
  [IsManifold (𝓡 d) ∞ T] (D : Canon.Manifold.CollaredDomain d T)

/-- **Orientation of a domain.**  The orientation of a domain with collared boundary in the proofs
is the official pull-back of the standard orientation of Euclidean space along the inclusion. -/
theorem otherEquiv_comap_collaredDomain :
    Manifold.Orientation.otherEquiv ((Manifold.Orientation.euclidean (d + 1)).comap D.val
      (D.contMDiff_val.of_le (by simp)) D.bijective_differential_val) = D.orientation :=
  (otherEquiv_comap _ _ _ _).trans (congrArg (fun o => Canon.ManifoldOrientation.comap o D.val
    (D.contMDiff_val.of_le (by simp)) D.bijective_differential_val)
      (Manifold.Orientation.toOther_euclidean (d + 1)))

end Published2.Links.ManifoldOrientation
