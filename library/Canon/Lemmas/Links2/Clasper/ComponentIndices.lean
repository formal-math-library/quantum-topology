/-
The pieces of a graph clasper in some of its components.
-/
import Canon.Lemmas.Clasper.PieceComponents
import Canon.Lemmas.Links2.Clasper.SubAtlas

/-!
# The pieces of a graph clasper in some of its components

* `Published2.GraphClasper.indices P A`: the indices of those sets of the family `A` all of whose
  points have the property `P`.
* `Published2.GraphClasper.exists_isAtlas_indices`: if `P` depends on the component only, the pieces
  of a graph clasper all of whose points have the property `P` have an atlas.
-/

open Clasper Set
open scoped Manifold

noncomputable section

namespace Published2.GraphClasper

/-- The indices of those sets of the family `A` all of whose points have the property `P`. -/
def indices {M : Type*} (P : M → Prop) {n : ℕ} (A : Fin n → Set M) : Finset (Fin n) :=
  letI := Classical.decPred fun i => ∀ x ∈ A i, P x
  {i | ∀ x ∈ A i, P x}

theorem mem_indices {M : Type*} {P : M → Prop} {n : ℕ} {A : Fin n → Set M} {i : Fin n} :
    i ∈ indices P A ↔ ∀ x ∈ A i, P x := by
  simp [indices]

theorem mem_range_indices {M : Type*} {P : M → Prop} {n : ℕ} {A : Fin n → Set M} {i : Fin n} :
    i ∈ range ((indices P A).orderEmbOfFin rfl) ↔ ∀ x ∈ A i, P x :=
  (Set.ext_iff.1 (Finset.range_orderEmbOfFin _ rfl) i).trans mem_indices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- If the property `P` passes from a point of the surface of a graph clasper to all points of its
component, the pieces all of whose points have this property have an atlas. -/
theorem exists_isAtlas_indices (G : Clasper.GraphClasper o γ) {P : M → Prop}
    (hP : ∀ x y, y ∈ connectedComponentIn G.carrier x → P x → P y) :
    ∃ ends twist χ, IsAtlas o γ (G.leaf ∘ (indices P G.leaf).orderEmbOfFin rfl)
      (G.diskLeaf ∘ (indices P G.diskLeaf).orderEmbOfFin rfl)
      (G.node ∘ (indices P G.node).orderEmbOfFin rfl)
      (G.edge ∘ (indices P G.edge).orderEmbOfFin rfl) ends twist χ := by
  have key {A : Set M} (hA : IsPreconnected A) (hS : A ⊆ G.carrier) {z : M} (hz : z ∈ A) :
      (∀ x ∈ A, P x) ↔ P z :=
    ⟨fun h => h z hz, fun h x hx => hP z x (hA.subset_connectedComponentIn hz hS hx) h⟩
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  obtain ⟨ends', h', -⟩ := h.comp_embedding ((indices P G.leaf).orderEmbOfFin rfl).toEmbedding
    ((indices P G.diskLeaf).orderEmbOfFin rfl).toEmbedding
    ((indices P G.node).orderEmbOfFin rfl).toEmbedding
    ((indices P G.edge).orderEmbOfFin rfl).toEmbedding fun x => by
      obtain ⟨z, hz, hz'⟩ := h.edge_inter_endConstituent_nonempty x
      refine mem_range_indices.trans ((key (G.isPreconnected_edge _) (G.edge_subset_carrier _)
        hz).trans ?_)
      rcases x with l | d | v
      · refine (key (G.isPreconnected_leaf l) (G.leaf_subset_carrier l) hz').symm.trans
          (mem_range_indices.symm.trans ?_)
        simp [endConstituent, -Finset.range_orderEmbOfFin]
      · refine (key (G.isPreconnected_diskLeaf d) (G.diskLeaf_subset_carrier d) hz').symm.trans
          (mem_range_indices.symm.trans ?_)
        simp [endConstituent, -Finset.range_orderEmbOfFin]
      · refine (key (G.isPreconnected_node v.1) (G.node_subset_carrier v.1) hz').symm.trans
          (mem_range_indices.symm.trans ?_)
        simp [endConstituent, -Finset.range_orderEmbOfFin]
  exact ⟨ends', _, _, h'⟩

end Published2.GraphClasper
