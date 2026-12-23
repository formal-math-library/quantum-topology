/-
The number of complex discs needed to span.
-/
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.DiscGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# The number of complex discs by counting classes

An edge between two components of a graph joins them.  So the least number of complex discs in a
family of product discs that spans is the number of classes of ideal vertices joined by simple discs
less the number of classes joined by product discs.  When every ideal vertex lies between two
different shaded faces, the latter are the pairs of shaded faces that meet.

## Main results

* `FurtherTheory.isLeast_ncard_edges`: how many edges are needed to join the components of a graph.
* `FurtherTheory.numComplexEdges_eq`: the number of complex discs as a difference of two numbers of
  classes.
* `FurtherTheory.numComplexEdges_eq_sub_ncard`: the same with the pairs of shaded faces that meet.
-/

open SimpleGraph

namespace FurtherTheory

section Graph

variable {V : Type*} {G H : SimpleGraph V}

/-- An edge between two components of a graph joins them into one. -/
theorem card_connectedComponent_sup_edge [Finite V] {v w : V} (h : ¬H.Reachable v w) :
    Nat.card (H ⊔ edge v w).ConnectedComponent + 1 = Nat.card H.ConnectedComponent := by
  classical
  have hne : H.connectedComponentMk v ≠ H.connectedComponentMk w := fun e =>
    h (ConnectedComponent.exact e)
  have hvw : v ≠ w := fun e => h (e ▸ .rfl)
  -- a label which is constant along the new graph
  let g : V → H.ConnectedComponent := fun x =>
    if H.connectedComponentMk x = H.connectedComponentMk w then H.connectedComponentMk v
    else H.connectedComponentMk x
  have hg : ∀ {x y : V}, (H ⊔ edge v w).Reachable x y → g x = g y := by
    intro x y hxy
    rw [reachable_iff_reflTransGen] at hxy
    induction hxy with
    | refl => rfl
    | tail _ hyz ih =>
      refine ih.trans ?_
      rcases hyz with hyz | hyz
      · simp only [g, ConnectedComponent.connectedComponentMk_eq_of_adj hyz]
      · rw [edge_adj] at hyz
        rcases hyz.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [g]
  let φ : {c : H.ConnectedComponent // c ≠ H.connectedComponentMk w} →
      (H ⊔ edge v w).ConnectedComponent := fun c => c.1.map (Hom.ofLE le_sup_left)
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨c, hc⟩ ⟨c', hc'⟩ hcc
      induction c using ConnectedComponent.ind with | _ x
      induction c' using ConnectedComponent.ind with | _ y
      have h1 : g x = g y := hg (ConnectedComponent.exact hcc)
      exact Subtype.ext (((if_neg hc).symm.trans h1).trans (if_neg hc'))
    · intro c
      induction c using ConnectedComponent.ind with | _ x
      by_cases hx : H.connectedComponentMk x = H.connectedComponentMk w
      · refine ⟨⟨H.connectedComponentMk v, hne⟩, ConnectedComponent.sound ?_⟩
        have h1 : (H ⊔ edge v w).Reachable v w :=
          Adj.reachable (Or.inr (by rw [edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, hvw⟩))
        exact h1.trans ((ConnectedComponent.exact hx).symm.mono le_sup_left)
      · exact ⟨⟨_, hx⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hφ), ← Finite.card_option,
    Nat.card_congr (Equiv.optionSubtypeNe _)]

/-- Where the edges of a graph can be replaced by paths of another one, so can its paths. -/
theorem reachable_of_forall_adj (h : ∀ v w, G.Adj v w → H.Reachable v w) {v w : V}
    (hvw : G.Reachable v w) : H.Reachable v w := by
  rw [reachable_iff_reflTransGen] at hvw
  induction hvw with
  | refl => exact .rfl
  | tail _ hyz ih => exact ih.trans (h _ _ hyz)

/-- Graphs with the same vertices joined by paths have equally many components. -/
theorem card_connectedComponent_eq (h : ∀ v w, G.Reachable v w ↔ H.Reachable v w) :
    Nat.card G.ConnectedComponent = Nat.card H.ConnectedComponent :=
  Nat.card_congr (Quot.congrRight h)

/-- Each edge that is added to a graph lowers the number of components by at most one. -/
theorem card_connectedComponent_le_add_ncard [Finite V] (H T : SimpleGraph V) :
    Nat.card H.ConnectedComponent ≤ Nat.card (H ⊔ T).ConnectedComponent + T.edgeSet.ncard := by
  suffices h : ∀ s : Set (Sym2 V), s.Finite → Nat.card H.ConnectedComponent ≤
      Nat.card (H ⊔ fromEdgeSet s).ConnectedComponent + s.ncard by
    simpa using h T.edgeSet (Set.toFinite _)
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert e s he hs ih =>
    induction e using Sym2.ind with | _ v w
    have hsup : H ⊔ fromEdgeSet (insert s(v, w) s) = H ⊔ fromEdgeSet s ⊔ edge v w := by
      rw [edge, sup_assoc, ← fromEdgeSet_union, Set.union_singleton]
    rw [hsup, Set.ncard_insert_of_notMem he hs]
    by_cases hr : (H ⊔ fromEdgeSet s).Reachable v w
    · rw [card_connectedComponent_eq (G := H ⊔ fromEdgeSet s ⊔ edge v w) (H := H ⊔ fromEdgeSet s)
        fun x y => ⟨reachable_of_forall_adj fun a b hab => ?_, fun h => h.mono le_sup_left⟩]
      · omega
      · rcases hab with hab | hab
        · exact hab.reachable
        · rcases ((edge_adj ..).1 hab).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [hr, hr.symm]
    · have := card_connectedComponent_sup_edge hr
      omega

/-- A graph `H ≤ G` gets the components of `G` by adding as many edges as the numbers of components
differ by, each between different components of `H`. -/
theorem exists_spanning_edges [Finite V] (hHG : H ≤ G) :
    ∃ T : SimpleGraph V, (∀ v w, T.Adj v w → G.Adj v w ∧ ¬H.Reachable v w) ∧
      (∀ v w, G.Adj v w → (H ⊔ T).Reachable v w) ∧
      T.edgeSet.ncard = Nat.card H.ConnectedComponent - Nat.card G.ConnectedComponent := by
  generalize hn : Nat.card H.ConnectedComponent = n
  induction n generalizing H with
  | zero =>
    have : IsEmpty V := ⟨fun v => by
      have : Nonempty H.ConnectedComponent := ⟨H.connectedComponentMk v⟩
      exact Nat.card_pos.ne' hn⟩
    exact ⟨⊥, fun v => isEmptyElim v, fun v => isEmptyElim v, by simp⟩
  | succ n ih =>
    by_cases h : ∀ v w, G.Adj v w → H.Reachable v w
    · refine ⟨⊥, fun v w h => h.elim, by simpa using h, ?_⟩
      rw [← hn, card_connectedComponent_eq (G := G) (H := H) fun v w =>
        ⟨reachable_of_forall_adj h, fun h => h.mono hHG⟩]
      simp
    · push Not at h
      obtain ⟨v, w, hG, hH⟩ := h
      have hle : H ⊔ edge v w ≤ G := sup_le hHG ((edge_le_iff _).2 (Or.inr hG))
      have hc := card_connectedComponent_sup_edge hH
      obtain ⟨T, hT, hspan, hcard⟩ := ih hle (by omega)
      have hvw : (H ⊔ edge v w).Adj v w := Or.inr ((edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, hG.ne⟩)
      refine ⟨T ⊔ edge v w, fun x y hxy => ?_, ?_, ?_⟩
      · rcases hxy with hxy | hxy
        · exact ⟨(hT x y hxy).1, fun hr => (hT x y hxy).2 (hr.mono le_sup_left)⟩
        · rcases ((edge_adj ..).1 hxy).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [⟨hG, hH⟩, ⟨hG.symm, fun hr => hH hr.symm⟩]
      · rw [sup_comm T, ← sup_assoc]
        exact hspan
      · have hnot : s(v, w) ∉ T.edgeSet := fun h => (hT v w h).2 hvw.reachable
        have hle' := ConnectedComponent.card_le_card_of_le hle
        rw [edgeSet_sup, edgeSet_edge_of_ne hG.ne, Set.union_singleton,
          Set.ncard_insert_of_notMem hnot, hcard]
        omega

/-- **Spanning edges.**  Let `H ≤ G`.  In a subgraph of `G` with the components of `G`, at least as
many edges run between different components of `H` as the numbers of components differ by, and this
number is reached. -/
theorem isLeast_ncard_edges [Finite V] (hHG : H ≤ G) {C : SimpleGraph V}
    (hC : ∀ v w, C.Adj v w ↔ G.Adj v w ∧ ¬H.Reachable v w) :
    IsLeast {n | ∃ S ≤ G, (∀ v w, G.Adj v w → S.Reachable v w) ∧ (S ⊓ C).edgeSet.ncard = n}
      (Nat.card H.ConnectedComponent - Nat.card G.ConnectedComponent) := by
  constructor
  · obtain ⟨T, hT, hspan, hcard⟩ := exists_spanning_edges hHG
    refine ⟨H ⊔ T, sup_le hHG fun v w h => (hT v w h).1, hspan, ?_⟩
    rw [← hcard]
    congr 2
    ext v w
    simp only [inf_adj, sup_adj, hC]
    exact ⟨fun h => h.1.resolve_left fun hH => h.2.2 hH.reachable, fun h => ⟨Or.inr h, hT v w h⟩⟩
  · rintro _ ⟨S, hS, hspan, rfl⟩
    have h1 := card_connectedComponent_le_add_ncard H (S ⊓ C)
    rw [card_connectedComponent_eq (G := H ⊔ S ⊓ C) (H := G) fun v w =>
      ⟨fun h => h.mono (sup_le hHG (inf_le_left.trans hS)), fun h => reachable_of_forall_adj
        (fun x y hxy => reachable_of_forall_adj (fun a b hab => ?_) (hspan x y hxy)) h⟩] at h1
    · omega
    · by_cases hr : H.Reachable a b
      · exact hr.mono le_sup_left
      · exact Adj.reachable (Or.inr ⟨hab, (hC a b).2 ⟨hS hab, hr⟩⟩)

end Graph

variable {IdealEdge ShadedFace IdealVertex WhiteFace : Type*} [Finite IdealEdge]

/-- **Counting complex discs.**  The number of complex discs needed to span is the number of classes
of ideal vertices under simple discs less the number of classes under product discs. -/
theorem numComplexEdges_eq (Q : CombinatorialMapB IdealEdge ShadedFace IdealVertex WhiteFace) :
    numComplexEdges Q = Nat.card (simpleDiscGraph Q).ConnectedComponent -
      Nat.card (discGraph Q).ConnectedComponent := by
  have : Finite IdealVertex := Finite.of_surjective _ Q.edge_surjective
  exact (isLeast_ncard_edges (G := discGraph Q) (H := simpleDiscGraph Q) (C := complexDiscGraph Q)
    (fun _ _ h => h.1) fun _ _ => Iff.rfl).csInf_eq

/-- When every ideal vertex lies between two different shaded faces, the classes of ideal vertices
under product discs are the pairs of shaded faces that meet. -/
theorem card_connectedComponent_discGraph
    (Q : CombinatorialMapB IdealEdge ShadedFace IdealVertex WhiteFace)
    (hQ : ∀ e, Q.vert e ≠ Q.vert (Q.flip e)) :
    Nat.card (discGraph Q).ConnectedComponent =
      (Set.range fun e => s(Q.vert e, Q.vert (Q.flip e))).ncard := by
  -- the pair of shaded faces at an ideal vertex
  let f : IdealVertex → Sym2 ShadedFace := fun v =>
    s(Q.vert (Function.surjInv Q.edge_surjective v),
      Q.vert (Q.flip (Function.surjInv Q.edge_surjective v)))
  have hf : ∀ e, f (Q.edge e) = s(Q.vert e, Q.vert (Q.flip e)) := fun e => by
    rcases (Q.edge_eq_iff _ _).1 (Function.surjInv_eq Q.edge_surjective (Q.edge e)).symm with h | h
    · simp only [f, h]
    · simp only [f, h, Q.flip_flip, Sym2.eq_swap]
  have hadj : ∀ v v', (discGraph Q).Adj v v' → f v = f v' := by
    rintro _ _ ⟨-, e, e', rfl, rfl, h, h', -⟩
    rw [hf, hf, h, h']
  have hreach : ∀ v v', (discGraph Q).Reachable v v' ↔ f v = f v' := by
    refine fun v v' => ⟨fun h => ?_, fun h => ?_⟩
    · rw [reachable_iff_reflTransGen] at h
      induction h with
      | refl => rfl
      | tail _ hyz ih => exact ih.trans (hadj _ _ hyz)
    · by_cases hne : v = v'
      · exact hne ▸ .rfl
      obtain ⟨e, rfl⟩ := Q.edge_surjective v
      obtain ⟨e', rfl⟩ := Q.edge_surjective v'
      rw [hf, hf, Sym2.eq_iff] at h
      rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Adj.reachable ⟨hne, e, e', rfl, rfl, h, h', hQ e⟩
      · exact Adj.reachable ⟨hne, e, Q.flip e', rfl, ((Q.edge_eq_iff _ _).2 (Or.inr rfl)).symm, h,
          by rw [h', Q.flip_flip], hQ e⟩
  let F : (discGraph Q).ConnectedComponent → Sym2 ShadedFace :=
    Quot.lift f fun v v' h => (hreach v v').1 h
  have hF : Function.Injective F := by
    intro c c'
    induction c using ConnectedComponent.ind with | _ v
    induction c' using ConnectedComponent.ind with | _ v'
    exact fun h => ConnectedComponent.sound ((hreach v v').2 h)
  rw [← Nat.card_range_of_injective hF, ← Nat.card_coe_set_eq]
  congr 2
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    induction c using ConnectedComponent.ind with | _ v
    obtain ⟨e, rfl⟩ := Q.edge_surjective v
    exact ⟨e, (hf e).symm⟩
  · rintro ⟨e, rfl⟩
    exact ⟨(discGraph Q).connectedComponentMk (Q.edge e), hf e⟩

/-- **Counting complex discs by pairs of shaded faces.**  When every ideal vertex lies between two
different shaded faces, the number of complex discs needed to span is the number of classes of ideal
vertices under simple discs less the number of pairs of shaded faces that meet. -/
theorem numComplexEdges_eq_sub_ncard
    (Q : CombinatorialMapB IdealEdge ShadedFace IdealVertex WhiteFace)
    (hQ : ∀ e, Q.vert e ≠ Q.vert (Q.flip e)) :
    numComplexEdges Q = Nat.card (simpleDiscGraph Q).ConnectedComponent -
      (Set.range fun e => s(Q.vert e, Q.vert (Q.flip e))).ncard := by
  rw [numComplexEdges_eq, card_connectedComponent_discGraph Q hQ]

end FurtherTheory
