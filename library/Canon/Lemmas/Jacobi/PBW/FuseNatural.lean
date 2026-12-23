import Canon.Lemmas.Jacobi.Fuse
import Canon.Lemmas.Jacobi.GlueInto
import Canon.Lemmas.Jacobi.SetLegs

/-!
# Merging two legs is natural

Merging two legs of a Jacobi diagram on a skeleton at a new trivalent vertex commutes with the
operations that enter the relations of the spaces of diagrams: the identification of diagrams,
the reversal of the cyclic order at a vertex, and the exchange of partners of an IHX relation.

The two exchanges are equalities of diagrams: both sides have the same vertices, legs and lists
of legs, and their graphs agree because the bijection used to merge the legs sends the old
half-edges at trivalent vertices to themselves (`Jacobi.Diagram.swap_fuseEquiv`).
-/

namespace Jacobi

namespace Diagram

variable {V W L M : Type*}

/-- The matching of the old half-edges and two new ones that is used to merge two legs is an
involution. -/
theorem sumCongr_pair_swap_involutive (G : Diagram V L) (a : HalfEdge V L ⊕ Fin 2) :
    Equiv.sumCongr G.pair (Equiv.swap (0 : Fin 2) 1)
      (Equiv.sumCongr G.pair (Equiv.swap (0 : Fin 2) 1) a) = a := by
  rcases a with a | a <;> simp

/-- The matching of the old half-edges and two new ones that is used to merge two legs has no
fixed point. -/
theorem sumCongr_pair_swap_ne (G : Diagram V L) (a : HalfEdge V L ⊕ Fin 2) :
    Equiv.sumCongr G.pair (Equiv.swap (0 : Fin 2) 1) a ≠ a := by
  rcases a with a | a
  · simp [G.pair_ne]
  · fin_cases a <;> simp

section swap

variable [DecidableEq V] [DecidableEq L]

/-- Exchanging two half-edges at old vertices commutes with the bijection used to merge two
legs. -/
theorem swap_fuseEquiv (p q : L) (hpq : p ≠ q) (a b : V × Fin 3) (y : HalfEdge V L ⊕ Fin 2) :
    Equiv.swap (Sum.inl (some a.1, a.2)) (Sum.inl (some b.1, b.2)) (fuseEquiv p q hpq y) =
      fuseEquiv p q hpq
        (Equiv.sumCongr (Equiv.swap (Sum.inl a) (Sum.inl b)) (Equiv.refl (Fin 2)) y) := by
  have e1 : (Equiv.swap (Sum.inl (some a.1, a.2)) (Sum.inl (some b.1, b.2)) :
      Equiv.Perm (HalfEdge (Option V) {l : L // l ≠ q})) =
      ((fuseEquiv p q hpq).symm.trans
        (Equiv.swap (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl b)))).trans (fuseEquiv p q hpq) := by
    rw [Equiv.symm_trans_swap_trans]
    rfl
  have e2 : Equiv.sumCongr (Equiv.swap (Sum.inl a) (Sum.inl b) : Equiv.Perm (HalfEdge V L))
      (Equiv.refl (Fin 2)) = Equiv.swap (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl b)) :=
    Equiv.Perm.sumCongr_swap_refl _ _
  rw [e1, e2, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]

variable [Finite V] [Finite L]

/-- The graph of a merger of two legs, after two half-edges at old vertices have exchanged their
partners, is the graph of the merger with the partners of the two half-edges exchanged. -/
theorem ofPerm_fuseEquiv_conj_swap (G : Diagram V L) (p q : L) (hpq : p ≠ q) (a b : V × Fin 3)
    (h1 h2) :
    ofPerm (fuseEquiv p q hpq)
        (Equiv.sumCongr (G.conj (Equiv.swap (Sum.inl a) (Sum.inl b))).pair (Equiv.swap 0 1))
        h1 h2 =
      (ofPerm (fuseEquiv p q hpq) (Equiv.sumCongr G.pair (Equiv.swap 0 1))
        G.sumCongr_pair_swap_involutive G.sumCongr_pair_swap_ne).conj
        (Equiv.swap (Sum.inl (some a.1, a.2)) (Sum.inl (some b.1, b.2))) := by
  ext z
  obtain ⟨y, rfl⟩ := (fuseEquiv (V := V) p q hpq).surjective z
  rw [ofPerm_pair_apply, Diagram.map_pair, Equiv.symm_swap, swap_fuseEquiv, ofPerm_pair_apply,
    swap_fuseEquiv]
  refine congrArg _ ?_
  rcases y with x | i
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Diagram.map_pair, Equiv.symm_swap]
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]

end swap

variable [DecidableEq L] [DecidableEq M]

/-- Bijections of the vertices and of the legs carry the bijection used to merge two legs to the
bijection used to merge their images: an old half-edge goes to the corresponding old
half-edge. -/
theorem halfEdgeEquiv_fuseEquiv_inl (f : V ≃ W) (g : L ≃ M) (p q : L) (hpq : p ≠ q)
    (hpq' : g p ≠ g q) (x : HalfEdge V L) :
    TangleDiagram.halfEdgeEquiv (Equiv.optionCongr f)
        (g.subtypeEquiv fun l => (g.injective.ne_iff (x := l) (y := q)).symm)
        (fuseEquiv p q hpq (Sum.inl x)) =
      fuseEquiv (g p) (g q) hpq' (Sum.inl (TangleDiagram.halfEdgeEquiv f g x)) := by
  rcases x with ⟨v, i⟩ | l
  · rfl
  · by_cases h1 : l = q
    · subst h1
      rw [fuseEquiv_inl_inr_right]
      exact (fuseEquiv_inl_inr_right (g p) (g l) hpq').symm
    · by_cases h2 : l = p
      · subst h2
        rw [fuseEquiv_inl_inr_left]
        exact (fuseEquiv_inl_inr_left (g l) (g q) hpq').symm
      · rw [fuseEquiv_inl_inr_of_ne p q hpq h1 h2]
        exact (fuseEquiv_inl_inr_of_ne (g p) (g q) hpq' (fun h => h1 (g.injective h))
          (fun h => h2 (g.injective h))).symm

end Diagram

namespace TangleDiagram

open Diagram

variable {S : Type}

/-- Merging two legs commutes with exchanging two half-edges at an old vertex. -/
theorem fuse_swapSlots (D : TangleDiagram S) (v : D.V) (i j : Fin 3) {p q : D.L} (hpq : p ≠ q) :
    (D.swapSlots v i j).fuse p q hpq = (D.fuse p q hpq).swapSlots (some v) i j := by
  refine mk_eq_of_graph_eq ?_ ..
  exact ofPerm_fuseEquiv_conj_swap D.graph p q hpq (v, i) (v, j) _ _

/-- Merging two legs commutes with the exchange of partners of an IHX relation at an old edge. -/
theorem fuse_ihxSwap (D : TangleDiagram S) (v w : D.V) (j : Fin 3)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0) {p q : D.L} (hpq : p ≠ q)
    (hD' : (D.fuse p q hpq).graph.pair (Sum.inl (some v, 0)) = Sum.inl (some w, 0)) :
    (D.ihxSwap v w j hD hj).fuse p q hpq = (D.fuse p q hpq).ihxSwap (some v) (some w) j hD' hj := by
  refine mk_eq_of_graph_eq ?_ ..
  exact ofPerm_fuseEquiv_conj_swap D.graph p q hpq (v, 2) (w, j) _ _

/-- An identification of two diagrams gives an identification of the diagrams in which
corresponding legs are merged. -/
theorem iso_fuse_of_iso {κ : S → SiteKind} {D E : TangleDiagram S} (f : D.V ≃ E.V)
    (g : D.L ≃ E.L) (hgraph : E.graph = D.graph.map (halfEdgeEquiv f g))
    (hlegs : ∀ t, (κ t).SameLegs (E.legs t) ((D.legs t).map g)) {p q : D.L} (hpq : p ≠ q) :
    Iso κ (D.fuse p q hpq) (E.fuse (g p) (g q) fun h => hpq (g.injective h)) := by
  have hpq' : g p ≠ g q := fun h => hpq (g.injective h)
  refine Iso.of_fuse D hpq (Equiv.optionCongr f)
    (g.subtypeEquiv fun l => (g.injective.ne_iff (x := l) (y := q)).symm)
    (fun x => ?_) ?_ (fun t => ?_)
  · refine (congrArg _ (halfEdgeEquiv_fuseEquiv_inl f g p q hpq hpq' x)).trans ?_
    refine (fuse_pair_emb E hpq' _).trans ?_
    refine Eq.trans ?_ (halfEdgeEquiv_fuseEquiv_inl f g p q hpq hpq' _).symm
    exact congrArg _ (congrArg _ (Iso.pair_eq hgraph x))
  · exact fuse_pair_none_zero E hpq'
  · have h := SiteKind.SameLegs.filterMap (hlegs t)
      (fun l => if h : l ≠ g q then some (⟨l, h⟩ : {l : E.L // l ≠ g q}) else none)
    have e : ((D.legs t).map g).filterMap
        (fun l => if h : l ≠ g q then some (⟨l, h⟩ : {l : E.L // l ≠ g q}) else none)
        = ((D.legs t).filterMap
          fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q}) else none).map
          (g.subtypeEquiv fun l => (g.injective.ne_iff (x := l) (y := q)).symm) := by
      rw [List.filterMap_map, List.map_filterMap]
      refine List.filterMap_congr fun x _ => ?_
      by_cases hx : x = q
      · subst hx
        simp
      · have hx' : g x ≠ g q := fun h => hx (g.injective h)
        simp [hx, hx']
    rw [e] at h
    exact h

end TangleDiagram

end Jacobi
