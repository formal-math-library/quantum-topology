import Canon.Lemmas.Links2.Graph.TransitionMatrix
import Canon.Published2.GraphMap.Growth

/-!
# Irreducible maps of graphs and invariant subgraphs

A self-map of a graph that takes no edge to a vertex is irreducible exactly when no proper part of
the edges is carried into itself. -/

namespace Published2.GraphMap

variable {V L : Type*} {Γ : LinkGraph V L}

/-- If a self-map takes no edge to a vertex, it is irreducible exactly when every nonempty set of
edges that contains, with an edge, all edges crossed by its image, is the set of all edges. -/
theorem isIrreducible_iff (f : GraphMap Γ Γ) (hf : ∀ e, f.onEdge e ≠ []) :
    f.IsIrreducible ↔ ∀ A : Set L, A.Nonempty → (∀ e ∈ A, Γ.reverse e ∈ A) →
      (∀ e ∈ A, ∀ k ∈ f.onEdge e, k ∈ A) → A = Set.univ := by
  classical
  have hpos (a : Graph.Edge Γ) (e : L) :
      0 < f.transitionMatrix.map ((↑) : ℕ → ℤ) a (Graph.edge Γ e) ↔
        ∃ k ∈ f.onEdge e, Graph.edge Γ k = a := by
    rw [Matrix.map_apply, Nat.cast_pos, transitionMatrix_edge, List.countP_pos_iff]
    simp
  let : Quiver (Graph.Edge Γ) := (f.transitionMatrix.map ((↑) : ℕ → ℤ)).toQuiver
  constructor
  · intro h A ⟨e₀, he₀⟩ hrev hA
    have key {a b : Graph.Edge Γ} (p : Quiver.Path a b) :
        ∀ e ∈ A, Graph.edge Γ e = b → ∀ k, Graph.edge Γ k = a → k ∈ A := by
      induction p with
      | nil =>
        rintro e he rfl k hk
        rcases (Graph.edge_eq_edge_iff Γ).mp hk.symm with rfl | rfl
        exacts [he, hrev e he]
      | cons p h ih =>
        rintro e he rfl
        obtain ⟨k', hk', rfl⟩ := (hpos _ e).mp h.down
        exact ih k' (hA e he k' hk') rfl
    refine Set.eq_univ_of_forall fun k => ?_
    obtain ⟨p, -⟩ := h.connected (Graph.edge Γ k) (Graph.edge Γ e₀)
    exact key p e₀ he₀ rfl k rfl
  · refine fun h => ⟨fun a b => Nat.cast_nonneg _, fun i j => ?_⟩
    obtain ⟨e, rfl⟩ := Graph.edge_surjective Γ j
    obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ (hf e)
    obtain ⟨i, rfl⟩ := Graph.edge_surjective Γ i
    let arrow {k e : L} (hk : k ∈ f.onEdge e) : Graph.edge Γ k ⟶ Graph.edge Γ e :=
      ⟨(hpos _ e).mpr ⟨k, hk, rfl⟩⟩
    let P (a : Graph.Edge Γ) : Prop := ∃ p : Quiver.Path a (Graph.edge Γ e), 0 < p.length
    refine Set.eq_univ_iff_forall.mp (h {k | P (Graph.edge Γ k)} ⟨k, (arrow hk).toPath, Nat.one_pos⟩
      (fun k hk => ?_) fun k ⟨p, hp⟩ k' hk' => ⟨(arrow hk').toPath.comp p, ?_⟩) i
    · exact (congrArg P (Graph.edge_reverse Γ k)).mpr hk
    · rw [Quiver.Path.length_comp]
      omega

end Published2.GraphMap
