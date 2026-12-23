import Canon.Lemmas.Graph.ComponentLabelling
import Canon.Lemmas.Graph.Components
import Mathlib.Combinatorics.Graph.Maps

/-!
# Components under maps of vertices and under adding one edge

Two tools for comparing the numbers of connected components of multigraphs (Mathlib's
`Graph α β`; the components are those of `G.toSimpleGraph`):

* a map `f` of the vertices of `H` onto the vertices of `K` whose fibres lie in single components
  of `H`, and which carries the links of each graph to pairs joined by a path in the other, gives
  the two graphs the same number of components (`natCard_connectedComponent_eq_of_vertex_map`);
  this covers isomorphisms, contractions of edges and the removal of loops;
* adding one edge to a set of edges leaves the number of components unchanged if the ends of the
  edge were joined by a path, and lowers it by one otherwise
  (`natCard_connectedComponent_restrict_insert_of_reachable`,
  `natCard_connectedComponent_restrict_insert_of_not_reachable`).
-/

namespace Graph

variable {α α' β β' ι : Type*}

/-- Counting the connected components of a multigraph with labels: if the labelling of the
vertices is onto the set of labels, equal along every edge, and two vertices with the same label
are always joined by a path, then there are as many components as labels. -/
theorem natCard_connectedComponent_eq_natCard_of_surjective {G : Graph α β} (L : V(G) → ι)
    (hL : Function.Surjective L) (h1 : ∀ e (x y : V(G)), G.IsLink e x y → L x = L y)
    (h2 : ∀ x y : V(G), L x = L y → G.toSimpleGraph.Reachable x y) :
    Nat.card G.toSimpleGraph.ConnectedComponent = Nat.card ι := by
  have hLr : ∀ x y : V(G), G.toSimpleGraph.Reachable x y → L x = L y := by
    intro x y hxy
    obtain ⟨w⟩ := hxy
    induction w with
    | nil => rfl
    | cons hadj _ ih =>
      obtain ⟨-, e, he⟩ := hadj
      exact (h1 e _ _ he).trans ih
  let g : G.toSimpleGraph.ConnectedComponent → ι :=
    fun c => SimpleGraph.ConnectedComponent.lift L (fun v w p _ => hLr v w ⟨p⟩) c
  refine Nat.card_congr (Equiv.ofBijective g ⟨?_, ?_⟩)
  · intro c d
    induction c using SimpleGraph.ConnectedComponent.ind with | _ v =>
    induction d using SimpleGraph.ConnectedComponent.ind with | _ w =>
    intro hcd
    exact SimpleGraph.ConnectedComponent.eq.mpr (h2 v w hcd)
  · intro i
    obtain ⟨x, rfl⟩ := hL i
    exact ⟨G.toSimpleGraph.connectedComponentMk x, rfl⟩

/-- A map `f` of the vertices of `H` onto the vertices of `K` gives the two multigraphs the same
number of connected components when two vertices of `H` with the same image are joined by a path
in `H`, the two ends of every edge of `H` have images joined by a path in `K`, and the two ends of
every edge of `K` are the images of two vertices joined by a path in `H`. -/
theorem natCard_connectedComponent_eq_of_vertex_map {H : Graph α β} {K : Graph α' β'}
    (f : α → α') (hV : V(K) = f '' V(H))
    (hf : ∀ x y : V(H), f x = f y → H.toSimpleGraph.Reachable x y)
    (hHK : ∀ e x y, H.IsLink e x y → ∀ (hx : f x ∈ V(K)) (hy : f y ∈ V(K)),
      K.toSimpleGraph.Reachable ⟨f x, hx⟩ ⟨f y, hy⟩)
    (hKH : ∀ e a b, K.IsLink e a b →
      ∃ x y : V(H), f x = a ∧ f y = b ∧ H.toSimpleGraph.Reachable x y) :
    Nat.card K.toSimpleGraph.ConnectedComponent = Nat.card H.toSimpleGraph.ConnectedComponent := by
  have hmem : ∀ x : V(H), f x ∈ V(K) := fun x => hV ▸ Set.mem_image_of_mem f x.2
  symm
  refine natCard_connectedComponent_eq_natCard_of_surjective
    (fun x : V(H) => K.toSimpleGraph.connectedComponentMk ⟨f x, hmem x⟩) ?_ ?_ ?_
  · intro c
    induction c using SimpleGraph.ConnectedComponent.ind with | _ a =>
    obtain ⟨a, ha⟩ := a
    obtain ⟨x, hx, rfl⟩ : a ∈ f '' V(H) := hV ▸ ha
    exact ⟨⟨x, hx⟩, rfl⟩
  · intro e x y he
    exact SimpleGraph.ConnectedComponent.eq.mpr (hHK e x y he (hmem x) (hmem y))
  · intro x y hxy
    have hr : K.toSimpleGraph.Reachable ⟨f x, hmem x⟩ ⟨f y, hmem y⟩ :=
      SimpleGraph.ConnectedComponent.eq.mp hxy
    let R : α' → α' → Prop := fun a b =>
      a = b ∨ ∃ x y : V(H), f x = a ∧ f y = b ∧ H.toSimpleGraph.Reachable x y
    have hR : Equivalence R := by
      refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
      · rintro a b (rfl | ⟨x, y, rfl, rfl, h⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨y, x, rfl, rfl, h.symm⟩
      · rintro a b c (rfl | ⟨x, y, rfl, rfl, h⟩) hbc
        · exact hbc
        · rcases hbc with rfl | ⟨y', z, hy', rfl, h'⟩
          · exact Or.inr ⟨x, y, rfl, rfl, h⟩
          · exact Or.inr ⟨x, z, rfl, rfl, h.trans ((hf y y' hy'.symm).trans h')⟩
    have hRxy : R (f x) (f y) :=
      rel_of_reachable_toSimpleGraph (G := K) hR
        (fun e a b he => Or.inr (hKH e a b he)) hr
    rcases hRxy with h | ⟨x', y', hx', hy', h⟩
    · exact hf x y h
    · exact ((hf x x' hx'.symm).trans h).trans (hf y' y hy')

/-- Adding to a set `A` of edges one edge whose two ends are already joined by a path of edges
of `A` does not change the number of connected components. -/
theorem natCard_connectedComponent_restrict_insert_of_reachable {G : Graph α β} {A : Set β}
    {e : β} {u v : α} (h : G.IsLink e u v)
    (hr : (G.restrict A).toSimpleGraph.Reachable ⟨u, h.left_mem⟩ ⟨v, h.right_mem⟩) :
    Nat.card (G.restrict (insert e A)).toSimpleGraph.ConnectedComponent =
      Nat.card (G.restrict A).toSimpleGraph.ConnectedComponent := by
  refine natCard_connectedComponent_eq_of_vertex_map (H := G.restrict A)
    (K := G.restrict (insert e A)) id (Set.image_id _).symm ?_ ?_ ?_
  · intro x y hxy
    have hxy' : (x : α) = y := hxy
    rw [Subtype.ext hxy']
  · rintro e' x y ⟨he', hl⟩ hx hy
    exact IsLink.reachable_toSimpleGraph (G := G.restrict (insert e A)) (e := e')
      ⟨Set.mem_insert_of_mem e he', hl⟩
  · rintro e' a b ⟨he', hl⟩
    rcases he' with rfl | he'
    · rcases hl.eq_and_eq_or_eq_and_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨a, h.left_mem⟩, ⟨b, h.right_mem⟩, rfl, rfl, hr⟩
      · exact ⟨⟨a, h.right_mem⟩, ⟨b, h.left_mem⟩, rfl, rfl, hr.symm⟩
    · exact ⟨⟨a, hl.left_mem⟩, ⟨b, hl.right_mem⟩, rfl, rfl,
        IsLink.reachable_toSimpleGraph (G := G.restrict A) (e := e') ⟨he', hl⟩⟩

/-- Adding to a set `A` of edges of a graph with finitely many vertices one edge whose two ends
are not joined by a path of edges of `A` lowers the number of connected components by one. -/
theorem natCard_connectedComponent_restrict_insert_of_not_reachable {G : Graph α β}
    (hV : V(G).Finite) {A : Set β} {e : β} {u v : α} (h : G.IsLink e u v)
    (hr : ¬ (G.restrict A).toSimpleGraph.Reachable ⟨u, h.left_mem⟩ ⟨v, h.right_mem⟩) :
    Nat.card (G.restrict (insert e A)).toSimpleGraph.ConnectedComponent + 1 =
      Nat.card (G.restrict A).toSimpleGraph.ConnectedComponent := by
  have : Finite V(G) := hV
  have key : Relation.EqvGen.setoid (fun p q : V(G) => (G.restrict (insert e A)).Adj p q) =
      Relation.EqvGen.setoid (fun p q : V(G) => (G.restrict A).Adj p q) ⊔
        Setoid.ofPair ⟨u, h.left_mem⟩ ⟨v, h.right_mem⟩ := by
    apply le_antisymm
    · refine Setoid.eqvGen_le ?_
      rintro p q ⟨e', he', hl⟩
      rcases he' with rfl | he'
      · rcases hl.eq_and_eq_or_eq_and_eq h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hp : p = ⟨u, h.left_mem⟩ := Subtype.ext h1
          have hq : q = ⟨v, h.right_mem⟩ := Subtype.ext h2
          rw [hp, hq]
          exact (le_sup_right : Setoid.ofPair _ _ ≤ _) (Setoid.ofPair_rel _ _)
        · have hp : p = ⟨v, h.right_mem⟩ := Subtype.ext h1
          have hq : q = ⟨u, h.left_mem⟩ := Subtype.ext h2
          rw [hp, hq]
          exact Setoid.symm' _ ((le_sup_right : Setoid.ofPair _ _ ≤ _) (Setoid.ofPair_rel _ _))
      · exact (le_sup_left : Relation.EqvGen.setoid _ ≤ _)
          (Relation.EqvGen.rel _ _ ⟨e', he', hl⟩)
    · refine sup_le (Setoid.eqvGen_le ?_) (Setoid.eqvGen_le ?_)
      · rintro p q ⟨e', he', hl⟩
        exact Relation.EqvGen.rel _ _ ⟨e', Set.mem_insert_of_mem e he', hl⟩
      · rintro p q ⟨rfl, rfl⟩
        exact Relation.EqvGen.rel _ _ ⟨e, Set.mem_insert e A, h⟩
  have hnot : ¬ (Relation.EqvGen.setoid (fun p q : V(G) => (G.restrict A).Adj p q))
      ⟨u, h.left_mem⟩ ⟨v, h.right_mem⟩ := fun hS =>
    hr (((G.restrict A).reachable_toSimpleGraph_iff _ _).mpr hS)
  have h1 := (G.restrict (insert e A)).natCard_connectedComponent
  have h2 := (G.restrict A).natCard_connectedComponent
  have h3 := Setoid.card_quotient_sup_ofPair_of_not_rel _ hnot
  rw [← key] at h3
  rw [h1, h2]
  exact h3

end Graph
