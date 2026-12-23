import Canon.Lemmas.Bordism.StableInvariance.Ball
import Canon.Surface.MappingClassGroup

/-!
# Moves of a bordism

A move of a bordism is an orientation-preserving diffeomorphism that fixes the boundary.  The moves
are the members of the group of diffeomorphisms whose classes up to isotopy form the mapping class
group.

## Main result

* `Published3.Links.isMove_iff`: the moves are the members of `Surface.diffeoGroup`.
-/

open scoped Manifold ContDiff

namespace Published3.Links

/-- A diffeomorphism of a bordism is a move if and only if it is a member of the group of
diffeomorphisms that preserve the orientation and fix the boundary, without marked points. -/
theorem isMove_iff {m : ℕ} {M N : BordismB.ClosedOrientedManifold m} {W : BordismB M N}
    (g : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier) :
    W.IsMove g ↔ g.toHomeomorph ∈ Surface.diffeoGroup W.orientation ∅ :=
  ⟨fun h => ⟨⟨⟨g.contMDiff, g.symm.contMDiff, h.1⟩, h.2⟩, Set.image_empty g⟩,
    fun h => ⟨h.1.1.2.2, h.1.2⟩⟩

end Published3.Links
