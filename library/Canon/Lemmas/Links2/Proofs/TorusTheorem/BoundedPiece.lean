/-
The bounded pieces of the proof of the torus theorem.
-/
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Bridge.Proofs.TorusTheorem.Homology.Setting
import Canon.Lemmas.Links2.Proofs.Manifold.OrientableUniverse
import Canon.Published2.ThreeManifold.BoundedIrreducible

/-!
# Irreducible 3-manifolds with boundary

The proof of the torus theorem speaks of bounded pieces, the compact connected orientable
irreducible 3-manifolds with non-empty boundary.  It takes orientability, irreducibility and the
boundary in forms of its own.

## Main result

* `Published2.Links.TorusTheorem.isBoundedPiece_iff`
-/

namespace Published2.Links.TorusTheorem

/-- **Irreducible 3-manifolds with boundary.**  A space is a bounded piece of the proof exactly when
it is officially a compact, connected, orientable, irreducible 3-manifold with non-empty
boundary. -/
theorem isBoundedPiece_iff {M : Type*} [TopologicalSpace M] :
    TorusTheorem.IsBoundedPiece M ↔ ThreeManifold.IsBoundedIrreducible M := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hM, ho⟩ := (Manifold.isOrientableManifold_iff_orientation (by simp)).1
      h.isOrientableManifold
    exact ⟨h.compactSpace, h.connectedSpace, hM, ho,
      (Manifold3.isIrreducible_iff_other hM).2 h.isIrreducible,
      hM.boundary_eq_other ▸ h.boundary_nonempty⟩
  · have hM := h.isTopologicalManifold
    exact ⟨h.compactSpace, h.connectedSpace,
      (Manifold.isOrientableManifold_iff_orientation (by simp)).2 ⟨hM, h.nonempty_orientation⟩,
      (Manifold3.isIrreducible_iff_other hM).1 h.isIrreducible,
      hM.boundary_eq_other ▸ h.nonempty_boundary⟩

end Published2.Links.TorusTheorem
