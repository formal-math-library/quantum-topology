import Canon.Lemmas.FurtherNotions.SingularManifold.Basic

/-!
# Open strata placed as those of a tuple

A map of an open stratum of a space with strata to a Euclidean space that embeds it smoothly as the
points off the walls of a stratum of a member of a tuple, with the tangent vectors and their values.

## Main definitions

* `CobordismSingularities.StratifiedFrames.IsPlaced S p β φ j Φ`: the map `Φ` does so for the
  stratum `j`.
-/

open Bundle HigherBord Topology

open scoped ContDiff Manifold

namespace CobordismSingularities

variable {n k m : ℕ} {K : Fin n → ℕ} {X : StructuredSingularityDatum n k} {M : Type}
  [TopologicalSpace M]

/-- The map `Φ` embeds the open stratum `j` smoothly in a Euclidean space, with charts that extend
to smooth maps of that space, as the points of the stratum `j` of a member off the walls, and takes
the tangent vectors with their values to the graph of that stratum. -/
structure StratifiedFrames.IsPlaced (S : StratifiedFrames X M)
    (p : X.toStructuredShape.Tuple m K 0) (β : Fin m)
    (φ : M ≃ₜ ConeSpace.Space (p.isConfiguration_pointSets β) k) (j : Fin (k + 1)) {r : ℕ}
    (Φ : S.Stratum j → (Fin r → ℝ) × (Fin n → ℝ)) : Prop where
  /-- The map is an embedding. -/
  isEmbedding : IsEmbedding Φ
  /-- It is smooth. -/
  contMDiff : ContMDiff (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ Φ
  /-- It is an immersion. -/
  injective_mfderiv : ∀ x, Function.Injective
    (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) Φ x)
  /-- The charts are restrictions of smooth maps. -/
  exists_chartAt_eq : ∀ x, ∃ A : (Fin r → ℝ) × (Fin n → ℝ) → EuclideanSpace ℝ (Fin (n - j)),
    ContDiff ℝ ∞ A ∧ ∀ y, chartAt (EuclideanSpace ℝ (Fin (n - (j : ℕ)))) x y = A (Φ y)
  /-- The points are those of the glued space. -/
  point_eq : ∀ x, (φ x.1).point = (extendZero r (Φ x).1, (Φ x).2, ExtSimplex.vertex 0)
  /-- The vectors of the graph at a point are the tangent vectors, with their values. -/
  mem_strata_iff : ∀ x (q : (ℕ → ℝ) × (Fin n → ℝ)) (y : (X.bundle j).Total),
    ((((φ x.1).point, q), y) : X.toStructuredShape.Graph j 0) ∈ p.strata j β ↔
      ∃ v : TangentSpace (𝓡 (n - (j : ℕ))) x, y = S.frame j ⟨x, v⟩ ∧
        q = (extendZero r (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) Φ x v).1,
          (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) Φ x v).2)

end CobordismSingularities
