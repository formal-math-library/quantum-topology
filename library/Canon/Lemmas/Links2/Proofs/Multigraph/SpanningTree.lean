import Canon.Combinatorics.Multigraph.TuttePolynomial
import Canon.Lemmas.Combinatorics.MatrixTree

/-!
# Spanning trees in the matrix-tree theorem

The proof of the matrix-tree theorem gives a multigraph by the two ends of its edges, and calls a
set of edges a spanning tree when it joins all vertices and has one edge less than there are
vertices. These are the sets of edges of the spanning trees of the multigraph.

## Main results

* `Published2.Links.Multigraph.mem_spanningTrees_iff`
* `Published2.Links.Multigraph.exists_mem_spanningTrees`
-/

open Relation MatrixTree

namespace Published2.Links.Multigraph

variable {V E : Type*} (s t : E → V)

/-- The multigraph with vertices `V` and edges `E` in which the edge `e` has the ends `s e` and
`t e`. -/
def toGraph : Graph V E where
  vertexSet := Set.univ
  IsLink e x y := (s e = x ∧ t e = y) ∨ (s e = y ∧ t e = x)
  isLink_symm _ _ := ⟨fun _ _ h => h.symm⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- In the graph spanned by a set of edges, vertices are joined by chains of these edges. -/
theorem reachable_restrict_iff (S : Finset E) (u v : V) :
    ((toGraph s t).restrict S).Reachable u v ↔ ReflTransGen (Adj s t S) u v :=
  and_iff_right (Set.mem_univ u)

variable [DecidableEq E]

/-- An edge of a set is a bridge exactly when the other edges do not join its ends. -/
theorem isBridge_restrict_iff {S : Finset E} {e : E} (he : e ∈ S) :
    ((toGraph s t).restrict S).IsBridge e ↔ ¬ ReflTransGen (Adj s t (S.erase e)) (s e) (t e) := by
  have hadj : (((toGraph s t).restrict S).deleteEdges {e}).Adj = Adj s t (S.erase e) := by
    funext u v
    refine propext (exists_congr fun f => ?_)
    simp only [toGraph, Graph.deleteEdges_isLink, Graph.restrict_isLink, Finset.mem_coe,
      Finset.mem_erase, Set.mem_singleton_iff]
    tauto
  have hr : ∀ u v, (((toGraph s t).restrict S).deleteEdges {e}).Reachable u v ↔
      ReflTransGen (Adj s t (S.erase e)) u v := fun u v => by
    rw [Graph.Reachable, hadj]
    exact and_iff_right (Set.mem_univ u)
  constructor
  · rintro ⟨x, y, ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, h⟩
    · rwa [hr] at h
    · rw [hr] at h
      exact fun h' => h (reflTransGen_adj_symm h')
  · exact fun h => ⟨s e, t e, ⟨he, Or.inl ⟨rfl, rfl⟩⟩, by rwa [hr]⟩

variable {s t} [Fintype V]

/-- A set of edges none of which joins two vertices that the others join has at most as many edges
as there are vertices, less the classes of vertices that it joins. -/
theorem card_add_natCard_quotient_le {S : Finset E}
    (hS : ∀ e ∈ S, ¬ ReflTransGen (Adj s t (S.erase e)) (s e) (t e)) :
    S.card + Nat.card (Quotient (EqvGen.setoid (Adj s t S))) ≤ Fintype.card V := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, zero_add, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective _ Quotient.mk_surjective
  | insert e S he ih =>
    have hmono : ∀ {A B : Finset E}, A ⊆ B → ∀ {u v}, ReflTransGen (Adj s t A) u v →
        ReflTransGen (Adj s t B) u v := fun hAB _ _ h =>
      ReflTransGen.mono (fun x y ⟨f, hf, h⟩ => ⟨f, hAB hf, h⟩) _ _ h
    have ih := ih fun f hf h => hS f (Finset.mem_insert_of_mem hf)
      (hmono (Finset.erase_subset_erase f (Finset.subset_insert e S)) h)
    have hlt : Nat.card (Quotient (EqvGen.setoid (Adj s t (insert e S)))) <
        Nat.card (Quotient (EqvGen.setoid (Adj s t S))) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      refine Fintype.card_lt_of_surjective_not_injective (Quotient.map' (s₁ := EqvGen.setoid _)
        (s₂ := EqvGen.setoid _) id fun a b h => EqvGen.mono
          (fun x y ⟨f, hf, h⟩ => ⟨f, Finset.mem_insert_of_mem hf, h⟩) _ _ h) ?_ ?_
      · rintro ⟨a⟩
        exact ⟨Quotient.mk _ a, rfl⟩
      · intro hinj
        have h := Quotient.exact (hinj (a₁ := Quotient.mk _ (s e)) (a₂ := Quotient.mk _ (t e))
          (Quotient.sound (EqvGen.rel _ _ ⟨e, Finset.mem_insert_self e S, Or.inl ⟨rfl, rfl⟩⟩)))
        have := (eqvGen_iff_reflTransGen_adj (fun _ _ h => h)
          (fun f hf => EqvGen.rel _ _ ⟨f, hf, Or.inl ⟨rfl, rfl⟩⟩) _ _).1 h
        exact hS e (Finset.mem_insert_self e S) (by rwa [Finset.erase_insert he])
    rw [Finset.card_insert_of_notMem he]
    omega

omit [DecidableEq E] in
/-- A set of edges that joins all vertices has at most one class of vertices. -/
theorem natCard_quotient_le_one {S : Finset E} (h : ∀ u v, ReflTransGen (Adj s t S) u v) :
    Nat.card (Quotient (EqvGen.setoid (Adj s t S))) ≤ 1 := by
  rw [Finite.card_le_one_iff_subsingleton]
  refine ⟨?_⟩
  rintro ⟨a⟩ ⟨b⟩
  exact Quotient.sound ((eqvGen_iff_reflTransGen_adj (fun _ _ h => h)
    (fun f hf => EqvGen.rel _ _ ⟨f, hf, Or.inl ⟨rfl, rfl⟩⟩) _ _).2 (h a b))

variable [Fintype E]

/-- **Spanning trees agree.** A set of edges is a spanning tree in the sense of the matrix-tree
theorem exactly when the subgraph with all vertices and these edges is a spanning tree of the
multigraph. -/
theorem mem_spanningTrees_iff (S : Finset E) :
    S ∈ spanningTrees s t ↔ ((toGraph s t).restrict S).IsSpanningTree (toGraph s t) := by
  simp only [spanningTrees, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨⟨Graph.restrict_le, rfl⟩, ⟨?_, fun u _ v _ => ?_⟩, fun e he => ?_⟩
    · have : Nonempty V := Fintype.card_pos_iff.1 (by have := h.1; omega)
      exact Set.univ_nonempty
    · exact (reachable_restrict_iff s t S u v).2 (h.2 u v)
    · have heS : e ∈ S := he.2
      refine (isBridge_restrict_iff s t heS).2 fun hst => ?_
      have hall : ∀ u v, ReflTransGen (Adj s t (S.erase e)) u v := fun u v => by
        induction h.2 u v with
        | refl => exact .refl
        | tail _ hbc ih =>
          obtain ⟨f, hf, hfe⟩ := hbc
          by_cases hef : f = e
          · subst hef
            rcases hfe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [ih.trans hst, ih.trans (reflTransGen_adj_symm hst)]
          · exact ih.tail ⟨f, Finset.mem_erase.2 ⟨hef, hf⟩, hfe⟩
      have h₁ := card_le_card_add_natCard_quotient (s := s) (t := t) (S := S.erase e)
        (p := Adj s t (S.erase e)) fun _ _ h => h
      have h₂ := natCard_quotient_le_one hall
      have h₃ := Finset.card_erase_add_one heS
      have := h.1
      omega
  · rintro ⟨-, ⟨hne, hc⟩, ha⟩
    have hc : ∀ u v, ReflTransGen (Adj s t S) u v := fun u v =>
      (reachable_restrict_iff s t S u v).1 (hc (Set.mem_univ u) (Set.mem_univ v))
    refine ⟨?_, hc⟩
    have h₁ := card_add_natCard_quotient_le fun e he =>
      (isBridge_restrict_iff s t he).1 (ha ⟨⟨s e, t e, Or.inl ⟨rfl, rfl⟩⟩, he⟩)
    have h₂ := card_le_card_add_natCard_quotient (s := s) (t := t) (S := S)
        (p := Adj s t S) fun _ _ h => h
    have h₃ := natCard_quotient_le_one hc
    obtain ⟨v, -⟩ := hne
    have : Nonempty (Quotient (EqvGen.setoid (Adj s t S))) := ⟨Quotient.mk _ v⟩
    have h₄ : 0 < Nat.card (Quotient (EqvGen.setoid (Adj s t S))) := Nat.card_pos
    omega

/-- Every spanning tree of the multigraph is given by its set of edges. -/
theorem exists_mem_spanningTrees {T : Graph V E} (hT : T.IsSpanningTree (toGraph s t)) :
    ∃ S ∈ spanningTrees s t, T = (toGraph s t).restrict S := by
  classical
  have h : T = (toGraph s t).restrict T.edgeSet.toFinset :=
    (Graph.Compatible.of_le_le hT.1.le Graph.restrict_le).ext hT.1.vertexSet_eq (by
      rw [Set.coe_toFinset, Graph.edgeSet_restrict]
      exact (Set.inter_eq_right.2 hT.1.le.edgeSet_mono).symm)
  exact ⟨_, (mem_spanningTrees_iff _).2 (h ▸ hT), h⟩

end Published2.Links.Multigraph
