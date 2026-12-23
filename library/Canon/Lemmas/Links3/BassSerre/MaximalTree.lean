/-
Maximal trees of oriented graphs: potentials.
-/
import Canon.Lemmas.Graph.TreeRank
import Canon.Lemmas.GroupTheory.TreeCocycle
import Canon.Published3.BassSerre.MaximalTree

/-!
# Maximal trees of oriented graphs

* `Published3.BassSerre.isMaximalTree_iff`: a set of edges forms a maximal tree if and only if it
  connects all vertices, and no longer does so at the ends of an edge that is left out.
* `Published3.BassSerre.IsMaximalTree.exists_potential`: elements of a group on the edges of a
  maximal tree are differences of elements on the vertices.
-/

namespace Published3.BassSerre

variable {V E : Type*} {tail head : E → V} {T : Set E}

/-- The vertices `x` and `y` are joined by a path of edges in `T`. -/
def Joined (tail head : E → V) (T : Set E) : V → V → Prop :=
  Relation.ReflTransGen fun x y => ∃ e ∈ T, (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)

theorem Joined.symm {x y : V} (h : Joined tail head T x y) : Joined tail head T y x := by
  have : Std.Symm fun x y => ∃ e ∈ T, (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x) :=
    ⟨fun _ _ ⟨e, he, h⟩ => ⟨e, he, h.symm⟩⟩
  exact (Relation.ReflTransGen.stdSymm (r := _)).symm _ _ h

/-- Being joined is reachability in the multigraph. -/
theorem reachable_iff_joined (S : Set E) (x y : V) :
    ((orientedGraph tail head).restrict S).Reachable x y ↔ Joined tail head S x y := by
  have h : ((orientedGraph tail head).restrict S).Adj = fun x y => ∃ e ∈ S,
      (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x) := by
    funext x y
    simp [Graph.Adj, Graph.restrict_isLink, orientedGraph]
  rw [Graph.Reachable, h]
  exact and_iff_right trivial

/-- The edges in `T` form a maximal tree if and only if they join all vertices, and without the edge
`e` of `T` they do not join its ends. -/
theorem isMaximalTree_iff :
    IsMaximalTree tail head T ↔ Nonempty V ∧ (∀ x y, Joined tail head T x y) ∧
      ∀ e ∈ T, ¬ Joined tail head (T \ {e}) (tail e) (head e) := by
  rw [IsMaximalTree, Graph.IsSpanningTree, and_iff_right (Graph.restrict_isSpanningSubgraph _ _),
    Graph.IsTree, Graph.Connected, and_assoc]
  refine and_congr (Set.nonempty_iff_univ_nonempty (α := V)).symm (and_congr ?_ ?_)
  · exact ⟨fun h x y => (reachable_iff_joined T x y).1 (h trivial trivial),
      fun h x _ y _ => (reachable_iff_joined T x y).2 (h x y)⟩
  · have hlink : ∀ e x y, ((orientedGraph tail head).restrict T).IsLink e x y ↔
        e ∈ T ∧ ((tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)) := fun e x y => by
      rw [Graph.restrict_isLink]
      exact Iff.rfl
    have hdel : ∀ e x y, (((orientedGraph tail head).restrict T).deleteEdges {e}).Reachable x y ↔
        Joined tail head (T \ {e}) x y := fun e x y => by
      rw [Graph.restrict_deleteEdges_singleton, reachable_iff_joined]
    constructor
    · intro h e he
      obtain ⟨x, y, hxy, hn⟩ := h (((hlink e _ _).2 ⟨he, .inl ⟨rfl, rfl⟩⟩).edge_mem)
      rw [hdel] at hn
      rcases ((hlink e x y).1 hxy).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hn
      · exact fun h => hn h.symm
    · intro h e he
      obtain ⟨x, y, hxy⟩ := (Graph.edge_mem_iff_exists_isLink _ e).1 he
      have he' := ((hlink e x y).1 hxy).1
      exact ⟨tail e, head e, (hlink e _ _).2 ⟨he', .inl ⟨rfl, rfl⟩⟩, by
        rw [hdel]
        exact h e he'⟩

variable {H : Type*} [Group H]

/-- Elements of a group on the edges of a maximal tree are differences of elements on the
vertices. -/
theorem IsMaximalTree.exists_potential (hT : IsMaximalTree tail head T) (t : E → H) (v : V) :
    ∃ p : V → H, p v = 1 ∧ ∀ e ∈ T, p (head e) = p (tail e) * t e := by
  classical
  obtain ⟨⟨v₀⟩, hjoin, hbridge⟩ := isMaximalTree_iff.1 hT
  have hne : ∀ e ∈ T, tail e ≠ head e := fun e he h => hbridge e he (h ▸ .refl)
  -- the simple graph of the tree
  let S : SimpleGraph V :=
    { Adj := fun x y => ∃ e ∈ T, (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)
      symm := ⟨fun _ _ ⟨e, he, h⟩ => ⟨e, he, h.symm⟩⟩
      loopless := ⟨fun x ⟨e, he, h⟩ => hne e he (h.elim (fun h => h.1.trans h.2.symm)
        fun h => h.1.trans h.2.symm)⟩ }
  have htree : S.IsTree := by
    have hS : ∀ x y, Joined tail head T x y ↔ S.Reachable x y := fun x y => by
      rw [SimpleGraph.reachable_iff_reflTransGen]
      exact Iff.rfl
    refine ⟨(SimpleGraph.connected_iff _).2 ⟨fun x y => (hS x y).1 (hjoin x y), ⟨v₀⟩⟩,
      SimpleGraph.isAcyclic_iff_forall_adj_isBridge.2 ?_⟩
    rintro x y ⟨e, he, h⟩
    rw [SimpleGraph.isBridge_iff, SimpleGraph.reachable_iff_reflTransGen]
    intro h'
    have key : Joined tail head (T \ {e}) x y := by
      refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ h'
      rw [SimpleGraph.deleteEdges_adj] at hab
      obtain ⟨⟨f, hf, hfab⟩, hne'⟩ := hab
      refine ⟨f, ⟨hf, ?_⟩, hfab⟩
      rintro rfl
      refine hne' ?_
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hfab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [Sym2.eq_swap]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hbridge e he key
    · exact hbridge e he key.symm
  have huniq : ∀ e ∈ T, ∀ e' ∈ T, ((tail e' = tail e ∧ head e' = head e) ∨
      (tail e' = head e ∧ head e' = tail e)) → e' = e := fun e he e' he' h => by
    by_contra hne'
    exact hbridge e he (.single ⟨e', ⟨he', hne'⟩, h⟩)
  let ε : V → V → H := fun x y =>
    if h : ∃ e ∈ T, tail e = x ∧ head e = y then t h.choose
    else if h : ∃ e ∈ T, tail e = y ∧ head e = x then (t h.choose)⁻¹ else 1
  have hε1 : ∀ e ∈ T, ε (tail e) (head e) = t e := fun e he => by
    have h : ∃ e' ∈ T, tail e' = tail e ∧ head e' = head e := ⟨e, he, rfl, rfl⟩
    simp only [ε, dif_pos h]
    rw [huniq e he _ h.choose_spec.1 (.inl h.choose_spec.2)]
  have hε2 : ∀ e ∈ T, ε (head e) (tail e) = (t e)⁻¹ := fun e he => by
    have h : ¬ ∃ e' ∈ T, tail e' = head e ∧ head e' = tail e := by
      rintro ⟨e', he', h⟩
      have := huniq e he e' he' (.inr h)
      subst this
      exact hne e' he h.1
    have h' : ∃ e' ∈ T, tail e' = tail e ∧ head e' = head e := ⟨e, he, rfl, rfl⟩
    simp only [ε, dif_neg h, dif_pos h']
    rw [huniq e he _ h'.choose_spec.1 (.inl h'.choose_spec.2)]
  obtain ⟨p, hp, hadj⟩ := htree.exists_potential ε (by
    rintro x y ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [hε1 e he, hε2 e he]
    · rw [hε1 e he, hε2 e he, inv_inv]) v
  exact ⟨p, hp, fun e he => by rw [hadj ⟨e, he, .inl ⟨rfl, rfl⟩⟩, hε1 e he]⟩

end Published3.BassSerre
