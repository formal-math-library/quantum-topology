/-
A link in a 3-manifold seen as a link of Euclidean space.
-/
import Canon.Lasagna.FramedLink

/-!
# Links seen in space

An oriented link in a 3-manifold, known by its tangent vectors only, is seen through a map of
Euclidean space into the manifold as a parametrised link of space.

## Main definitions

* `FurtherTheorems.LinksInSpheres.IsLinkSeen T h L`: the link `L` of space goes to the link with the
  tangent vectors `T`.
-/

open scoped Manifold ContDiff

namespace FurtherTheorems.LinksInSpheres

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The map `h` of space into a 3-manifold carries the link `L` to the oriented link whose tangent
vectors, the positive multiples of velocities, are the set `T`. -/
def IsLinkSeen (T : Set (TangentBundle (𝓡 3) M)) (h : EuclideanSpace ℝ (Fin 3) → M) {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  T = {v | ∃ i s, ∃ a : ℝ, 0 < a ∧
    v = ⟨h (L i s), a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => h (L i r)) s (1 : ℝ)⟩}

end FurtherTheorems.LinksInSpheres
