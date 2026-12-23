import Canon.Lemmas.LatticeConjectures.CraneYetter.DualCellulationCount
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualCurvesTriangulation
import Canon.Lemmas.LatticeConjectures.CraneYetter.EulerCount

/-!
# The dual curves of a triangulated three-manifold are a cellulation

The pieces of the cut surface are the vertices of the triangulation and the plaquettes its edges,
and there are as many edges as tetrahedra and vertices together.

## Main results

* `LatticeConjectures.IsGluingOf.isCellulation_dualSystem`: the dual curves are a cellulation.
-/

open PreAbstractSimplicialComplex TriangulationB
open scoped Manifold

namespace LatticeConjectures

universe u w

variable {Y : Type w} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) 1 Y] {τ : TriangulationB Y}

/-- The dual curves of a triangulation of class `C¹` of a compact oriented three-manifold without
boundary are a cellulation. -/
theorem IsGluingOf.isCellulation_dualSystem (hτ : τ.IsOfClass (𝓡 3) 1)
    (o : Manifold.Orientation (𝓡 3) Y) {oτ : τ.Orientation 3}
    {G : DualCellulation.Gluing (Tet.{u} τ) (Tri τ) (Edg τ)}
    [Finite (Tet.{u} τ)] [DecidableEq (Tet.{u} τ)] (hG : IsGluingOf τ oτ G) :
    (ofSystem G.dualSystem).IsCellulation := by
  have star : ∀ (v : Fin τ.numVertices) (χ : τ.Simplex 3 → Prop),
      (∀ s s' i i', s.face i = s'.face i' → v ∈ (s.face i).1 → χ s = χ s') →
        ∀ s₁ s₂, v ∈ s₁.1 → v ∈ s₂.1 → χ s₁ = χ s₂ := fun v χ hχ s₁ s₂ h₁ h₂ =>
    eq_of_eq_across_triangles hτ
      (⟨{v}, τ.complex.singleton_mem v, Finset.card_singleton v⟩ : τ.Simplex 0) χ
      (fun s s' i i' h hm => hχ s s' i i' h (Finset.singleton_subset_iff.1 hm)) s₁ s₂
      (Finset.singleton_subset_iff.2 h₁) (Finset.singleton_subset_iff.2 h₂)
  refine G.isCellulation_dualSystem_of (hG.plaquetteEdge_bijective hτ) ?_
  rw [natCard_pieces_eq_numVertices hG star, Nat.card_congr τ.ordEdgeEquiv,
    natCard_edge_eq_add_of_isOfClass hτ o oτ,
    Nat.card_congr (Equiv.ulift.trans τ.ordTetrahedronEquiv)]

end LatticeConjectures
