import Canon.Lemmas.Links2.Proofs.Sutured.LevelSurface
import Canon.Lemmas.Topology.SuperlevelComponent
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut
import Canon.Published2.NoClosedComponents

/-!
# Sheets without closed components

A sheet of a piece meets the edge in the sense of the proofs exactly when it has no closed
components in the official sense. This may be checked in an official sutured manifold that is a copy
of the piece.

## Main results

* `Published2.Links.Sutured.meetsEdge_iff`
* `Published2.Links.Sutured.meetsEdge_iff_preimage`
-/

open scoped Manifold ContDiff
open Set

namespace Published2.Links.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : _root_.Sutured.SuturedManifold o}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Canon.Sutured.Piece N} {φ : N → ℂ}

/-- **Sheets without closed components.** Each component of a sheet meets the edge exactly when the
sheet has no closed components. -/
theorem meetsEdge_iff : P.MeetsEdge φ ↔ HasNoClosedComponents (P.sheet φ) P.edge :=
  Iff.rfl

/-- The same in an official sutured manifold that is a copy of the piece. -/
theorem meetsEdge_iff_preimage [IsManifold (𝓡 3) ∞ N] {o₀ : Manifold.Orientation (𝓡 3) N}
    {e : M → N} (hc : γ.IsSideCopy o₀ P.height P.sign e) :
    P.MeetsEdge φ ↔ HasNoClosedComponents (e ⁻¹' P.sheet φ) ((𝓡∂ 3).boundary M) := by
  have hS : P.sheet φ ⊆ range e := fun y hy => hc.range_eq.superset hy.1
  have h (x : M) : (connectedComponentIn (e ⁻¹' P.sheet φ) x ∩ (𝓡∂ 3).boundary M).Nonempty ↔
      (connectedComponentIn (P.sheet φ) (e x) ∩ P.edge).Nonempty := by
    rw [← image_nonempty (f := e), image_inter hc.isEmbedding.injective, hc.image_boundary,
      hc.isEmbedding.image_connectedComponentIn_eq, image_preimage_eq_of_subset hS]
    rfl
  refine ⟨fun hP x hx => (h x).2 (hP _ hx), fun hM y hy => ?_⟩
  obtain ⟨x, rfl⟩ := hS hy
  exact (h x).1 (hM x hy)

end Published2.Links.Sutured
