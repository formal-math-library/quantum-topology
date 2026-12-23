/-
Exteriors of tubes under diffeomorphisms.
-/
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.SmoothIsotopyExtension

/-!
# Exteriors of tubes under diffeomorphisms

* `Knot.Tube.nonempty_homeomorph_exterior_mapDiffeo`: a diffeomorphism of the ambient manifold
  restricts to a homeomorphism from the exterior of a tube onto the exterior of its image.
-/

open scoped Manifold ContDiff
open Metric Set

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The exterior of the image of a tube under a diffeomorphism is the image of the exterior. -/
theorem exterior_mapDiffeo [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (T : Tube L) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') :
    (T.mapDiffeo Φ).exterior = Φ '' T.exterior :=
  T.exterior_map Φ Φ.contMDiff Φ.injective _ Φ.surjective

/-- A diffeomorphism of the ambient manifolds restricts to a homeomorphism from the exterior of a
tube onto the exterior of the image tube. -/
theorem nonempty_homeomorph_exterior_mapDiffeo [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (T : Tube L) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') :
    Nonempty (T.exterior ≃ₜ (T.mapDiffeo Φ).exterior) :=
  ⟨(Φ.toHomeomorph.image T.exterior).trans (Homeomorph.setCongr (T.exterior_mapDiffeo Φ).symm)⟩

end Knot.Tube
