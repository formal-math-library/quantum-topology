import Canon.Lemmas.Links2.Proofs.FactorizationHomology.DiscSpace
import Canon.Other.Proofs.Lemmas.FactorizationHomology.DiscConnectivity
import Canon.Published2.EmbeddingSpace.Centres

/-!
# The centres of embedded discs

The proofs take the centres of a family of disjoint discs in a surface.  The official map from a
space of embeddings to a configuration space takes the images of a point.  For discs and their
centre these are the same points.

## Main results

* `Published2.Links.DiscSpace.centres_homeomorph`
-/

open scoped Manifold
open Manifold (Orientation)

namespace Published2.Links.DiscSpace

universe u

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {o : Canon.SurfaceOrientation S} {oS : Orientation I S} {r : ℕ}

/-- The centres of a family of discs of the proofs are the official images of the centre of the unit
disc, for all families of discs in a surface whose two orientations agree. -/
theorem centres_homeomorph (h : Agree o oS) (e : Canon.DiscEmbeddings o r) :
    (EmbeddingSpace.centres ⟨0, Metric.mem_ball_self one_pos⟩ (homeomorph h r e)).1 = e.centres :=
  funext fun i => congrArg (fun z => e.1 (i, z)) (Subtype.ext (map_zero coords.symm))

end Published2.Links.DiscSpace
