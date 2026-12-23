import Canon.Lemmas.Jacobi.SplitSum
import Canon.Lemmas.Jacobi.PartSumSTU
import Canon.Lemmas.Jacobi.TreeIso
import Canon.Lemmas.Jacobi.TreeValues

/-!
# A Jacobi diagram away from some of its legs

For a set `A` of legs of a Jacobi diagram on a skeleton, the connected components of the graph
that contain no leg of `A` form a diagram on the same sites, `D.away A`. It is the part of colour
`False` for the colouring of the vertices and legs that tells whether they are joined to a leg
of `A`, so the results on the parts of a diagram apply: identified diagrams have identified
parts, the diagrams of an AS or IHX relation at a vertex joined to `A` have the same part away
from `A`, those of a relation at a vertex not joined to `A` have parts related in the same way,
and merging or exchanging legs of `A` does not change the part away from `A`.

## Main definitions

* `Jacobi.TangleDiagram.Touches D A a`: the vertex or leg `a` is joined to a leg of `A`.
* `Jacobi.TangleDiagram.away D A`: the components of `D` without a leg of `A`.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram

variable {S : Type} {κ : S → SiteKind}

/-- The vertex or leg `a` of a diagram is joined by a chain of edges to a leg of the set `A`. -/
def Touches (D : TangleDiagram S) (A : D.L → Prop) (a : D.V ⊕ D.L) : Prop :=
  ∃ l, A l ∧ D.graph.Linked a (Sum.inr l)

/-- A leg of `A` is joined to itself. -/
theorem touches_self (D : TangleDiagram S) {A : D.L → Prop} {l : D.L} (hl : A l) :
    D.Touches A (Sum.inr l) :=
  ⟨l, hl, Linked.refl _ _⟩

/-- What is linked to a vertex or leg joined to `A` is joined to `A`. -/
theorem Touches.of_linked {D : TangleDiagram S} {A : D.L → Prop} {a b : D.V ⊕ D.L}
    (h : D.Touches A b) (hab : D.graph.Linked a b) : D.Touches A a := by
  obtain ⟨l, hl, hb⟩ := h
  exact ⟨l, hl, hab.trans hb⟩

/-- Being joined to a leg of `A` is constant along the edges. -/
theorem isNodeColoring_touches (D : TangleDiagram S) (A : D.L → Prop) :
    D.IsNodeColoring (D.Touches A) := fun x =>
  propext ⟨fun h => h.of_linked (D.graph.linked_pair x),
    fun h => h.of_linked (D.graph.linked_pair x).symm⟩

open Classical in
/-- The diagram made of the connected components of `D` that contain no leg of the set `A`. -/
def away (D : TangleDiagram S) (A : D.L → Prop) : TangleDiagram S :=
  D.part (D.Touches A) (D.isNodeColoring_touches A) False

/-- The part of a colour does not depend on the way in which the colouring is described. -/
theorem part_congr_coloring (D : TangleDiagram S) {ι : Type*} [DecidableEq ι]
    {c c' : D.V ⊕ D.L → ι} (h : c = c') (hc : D.IsNodeColoring c) (hc' : D.IsNodeColoring c')
    (i : ι) : D.part c hc i = D.part c' hc' i := by
  subst h
  rfl

/-- Being joined to a leg of a set depends only on the legs in the set. -/
theorem touches_congr (D : TangleDiagram S) {A B : D.L → Prop} (h : ∀ l, A l ↔ B l) :
    D.Touches A = D.Touches B := by
  obtain rfl : A = B := funext fun l => propext (h l)
  rfl

/-- The part away from a set of legs depends only on the legs in the set. -/
theorem away_congr (D : TangleDiagram S) {A B : D.L → Prop} (h : ∀ l, A l ↔ B l) :
    D.away A = D.away B :=
  D.part_congr_coloring (D.touches_congr h) _ _ _

/-! ### Identified diagrams -/

/-- Bijections of the vertices and of the legs that carry the graph of a diagram to the graph of
another carry what is joined to a set of legs to what is joined to the corresponding set. -/
theorem touches_map_iff {D E : TangleDiagram S} {f : D.V ≃ E.V} {e : D.L ≃ E.L}
    (hg : E.graph = D.graph.map (halfEdgeEquiv f e)) {A : D.L → Prop} {B : E.L → Prop}
    (hAB : ∀ l, A l ↔ B (e l)) (a : D.V ⊕ D.L) :
    E.Touches B (Sum.map f e a) ↔ D.Touches A a := by
  constructor
  · rintro ⟨l', hl', h⟩
    refine ⟨e.symm l', (hAB _).2 (by rwa [e.apply_symm_apply]), ?_⟩
    have h1 := E.graph.linked_map_isoEquiv f.symm e.symm h
    have h2 : E.graph.map (isoEquiv f.symm e.symm) = D.graph := by
      rw [hg]
      exact D.graph.map_isoEquiv_symm f e
    rw [h2] at h1
    have h3 : Sum.map f.symm e.symm (Sum.map f e a) = a := by rcases a with v | l <;> simp
    rwa [h3] at h1
  · rintro ⟨l, hl, h⟩
    refine ⟨e l, (hAB l).1 hl, ?_⟩
    rw [hg]
    exact D.graph.linked_map_isoEquiv f e h

/-- Bijections of the vertices and of the legs that identify two diagrams identify their parts
away from two sets of legs that correspond to each other. -/
theorem iso_away_of_graph_eq {D E : TangleDiagram S} {f : D.V ≃ E.V} {e : D.L ≃ E.L}
    (hg : E.graph = D.graph.map (halfEdgeEquiv f e))
    (hl : ∀ s, (κ s).SameLegs (E.legs s) ((D.legs s).map e)) (A : D.L → Prop) (B : E.L → Prop)
    (hAB : ∀ l, A l ↔ B (e l)) : Iso κ (D.away A) (E.away B) :=
  iso_restrict_of_graph_eq hg hl _ _ _ _ fun a => by rw [propext (touches_map_iff hg hAB a)]

/-! ### The AS relation -/

/-- Exchanging two slots of a trivalent vertex does not change what is joined to a set of
legs. -/
theorem touches_swapSlots (D : TangleDiagram S) (v : D.V) (i j : Fin 3) (A : D.L → Prop) :
    (D.swapSlots v i j).Touches A = D.Touches A := by
  funext a
  refine propext ⟨?_, ?_⟩
  · rintro ⟨l, hl, h⟩
    refine ⟨l, hl, ?_⟩
    have h1 : ((D.graph.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).conj
        (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).Linked a (Sum.inr l) :=
      Linked.conj_swap_slots v i j h
    rwa [conj_swap_conj_swap] at h1
  · rintro ⟨l, hl, h⟩
    exact ⟨l, hl, h.conj_swap_slots v i j⟩

/-- The part of the colour `i₀` of the diagram with two half-edges exchanged at a vertex `v` of
that colour is the part of this colour with the two half-edges exchanged. -/
theorem iso_part_swapSlots_of_eq (D : TangleDiagram S) (v : D.V) (i j : Fin 3) {ι : Type*}
    [DecidableEq ι] (c : D.V ⊕ D.L → ι) (h : D.IsNodeColoring c)
    (h' : (D.swapSlots v i j).IsNodeColoring c) {i₀ : ι} (hv : c (Sum.inl v) = i₀) :
    Iso κ ((D.part c h i₀).swapSlots ⟨v, hv⟩ i j) ((D.swapSlots v i j).part c h' i₀) := by
  subst hv
  exact iso_part_swapSlots D v i j c h h'

/-- Exchanging two slots of a trivalent vertex that is joined to a leg of `A` does not change
the part away from `A`. -/
theorem iso_away_swapSlots_of_touches (D : TangleDiagram S) (v : D.V) (i j : Fin 3)
    {A : D.L → Prop} (h : D.Touches A (Sum.inl v)) :
    Iso κ (D.away A) ((D.swapSlots v i j).away A) := by
  have h' : (D.swapSlots v i j).IsNodeColoring (D.Touches A) :=
    (isNodeColoring_swapSlots_iff D v i j _).2 (D.isNodeColoring_touches A)
  rw [show (D.swapSlots v i j).away A = (D.swapSlots v i j).part (D.Touches A) h' False from
    part_congr_coloring _ (touches_swapSlots D v i j A) _ _ _]
  exact iso_part_swapSlots_of_ne D v i j _ _ h' fun e => by rwa [← e] at h

/-- Exchanging two slots of a trivalent vertex that is not joined to a leg of `A` exchanges
them in the part away from `A`. -/
theorem iso_away_swapSlots_of_not_touches (D : TangleDiagram S) (v : D.V) (i j : Fin 3)
    {A : D.L → Prop} (h : D.Touches A (Sum.inl v) = False) :
    Iso κ ((D.away A).swapSlots ⟨v, h⟩ i j) ((D.swapSlots v i j).away A) := by
  have h' : (D.swapSlots v i j).IsNodeColoring (D.Touches A) :=
    (isNodeColoring_swapSlots_iff D v i j _).2 (D.isNodeColoring_touches A)
  rw [show (D.swapSlots v i j).away A = (D.swapSlots v i j).part (D.Touches A) h' False from
    part_congr_coloring _ (touches_swapSlots D v i j A) _ _ _]
  exact iso_part_swapSlots_of_eq D v i j _ _ h' h

/-! ### The IHX relation -/

/-- An exchange of the IHX relation does not change what is joined to a set of legs. -/
theorem touches_ihxSwap (D : TangleDiagram S) (v w : D.V) (j : Fin 3)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0) (A : D.L → Prop) :
    (D.ihxSwap v w j hD hj).Touches A = D.Touches A := by
  have h2 : (2 : Fin 3) ≠ 0 := by decide
  funext a
  refine propext ⟨?_, ?_⟩
  · rintro ⟨l, hl, h⟩
    refine ⟨l, hl, ?_⟩
    have h1 : ((D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).conj
        (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).Linked a (Sum.inr l) :=
      Linked.conj_swap_ihx (conj_swap_pair_zero hD h2 hj) h2 hj h
    rwa [conj_swap_conj_swap] at h1
  · rintro ⟨l, hl, h⟩
    exact ⟨l, hl, h.conj_swap_ihx hD h2 hj⟩

/-- The edge of an IHX relation between two vertices of the colour `i₀` is an edge of the part
of that colour. -/
theorem part_pair_zero_of_eq (D : TangleDiagram S) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) {ι : Type*} [DecidableEq ι]
    (c : D.V ⊕ D.L → ι) (h : D.IsNodeColoring c) {i₀ : ι} (hv : c (Sum.inl v) = i₀)
    (hw : c (Sum.inl w) = i₀) :
    (D.part c h i₀).graph.pair (Sum.inl (⟨v, hv⟩, 0)) = Sum.inl (⟨w, hw⟩, 0) := by
  subst hv
  exact part_pair_zero D v w hD c h hw

/-- The part of the colour `i₀` of another diagram of an IHX relation at an edge of that colour
is the corresponding diagram of the IHX relation of the part. -/
theorem iso_part_ihxSwap_of_eq (D : TangleDiagram S) (v w : D.V) (j : Fin 3)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0) {ι : Type*}
    [DecidableEq ι] (c : D.V ⊕ D.L → ι) (h : D.IsNodeColoring c)
    (h' : (D.ihxSwap v w j hD hj).IsNodeColoring c) {i₀ : ι} (hv : c (Sum.inl v) = i₀)
    (hw : c (Sum.inl w) = i₀)
    (hD' : (D.part c h i₀).graph.pair (Sum.inl (⟨v, hv⟩, 0)) = Sum.inl (⟨w, hw⟩, 0)) :
    Iso κ ((D.part c h i₀).ihxSwap ⟨v, hv⟩ ⟨w, hw⟩ j hD' hj)
      ((D.ihxSwap v w j hD hj).part c h' i₀) := by
  subst hv
  exact iso_part_ihxSwap D v w j hD hj c h h' hw hD'

/-- The two ends of the edge of an IHX relation are joined to the same sets of legs. -/
theorem touches_of_pair_eq (D : TangleDiagram S) {v w : D.V} {i j : Fin 3}
    (hD : D.graph.pair (Sum.inl (v, i)) = Sum.inl (w, j)) (A : D.L → Prop) :
    D.Touches A (Sum.inl w) = D.Touches A (Sum.inl v) := by
  have h := D.isNodeColoring_touches A (Sum.inl (v, i))
  rwa [hD] at h

/-- The exchanges of an IHX relation at an edge that is joined to a leg of `A` do not change
the part away from `A`. -/
theorem iso_away_ihxSwap_of_touches (D : TangleDiagram S) (v w : D.V) (j : Fin 3)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0) {A : D.L → Prop}
    (h : D.Touches A (Sum.inl v)) : Iso κ (D.away A) ((D.ihxSwap v w j hD hj).away A) := by
  have h' : (D.ihxSwap v w j hD hj).IsNodeColoring (D.Touches A) :=
    (isNodeColoring_ihxSwap_iff D v w j hD hj _).2 (D.isNodeColoring_touches A)
  rw [show (D.ihxSwap v w j hD hj).away A = (D.ihxSwap v w j hD hj).part (D.Touches A) h' False
    from part_congr_coloring _ (touches_ihxSwap D v w j hD hj A) _ _ _]
  refine iso_part_ihxSwap_of_ne D v w j hD hj _ _ h' (fun e => by rwa [← e] at h) fun e => ?_
  rw [touches_of_pair_eq D hD A] at e
  rwa [← e] at h

/-- The edge of an IHX relation that is not joined to a leg of `A` is an edge of the part away
from `A`. -/
theorem away_pair_zero (D : TangleDiagram S) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) {A : D.L → Prop}
    (hv : D.Touches A (Sum.inl v) = False) (hw : D.Touches A (Sum.inl w) = False) :
    (D.away A).graph.pair (Sum.inl (⟨v, hv⟩, 0)) = Sum.inl (⟨w, hw⟩, 0) :=
  part_pair_zero_of_eq D v w hD _ _ hv hw

/-- The part away from `A` of another diagram of an IHX relation at an edge that is not joined
to a leg of `A` is the corresponding diagram of the IHX relation of the part away from `A`. -/
theorem iso_away_ihxSwap_of_not_touches (D : TangleDiagram S) (v w : D.V) (j : Fin 3)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0) {A : D.L → Prop}
    (hv : D.Touches A (Sum.inl v) = False) (hw : D.Touches A (Sum.inl w) = False) :
    Iso κ ((D.away A).ihxSwap ⟨v, hv⟩ ⟨w, hw⟩ j (D.away_pair_zero v w hD hv hw) hj)
      ((D.ihxSwap v w j hD hj).away A) := by
  have h' : (D.ihxSwap v w j hD hj).IsNodeColoring (D.Touches A) :=
    (isNodeColoring_ihxSwap_iff D v w j hD hj _).2 (D.isNodeColoring_touches A)
  rw [show (D.ihxSwap v w j hD hj).away A = (D.ihxSwap v w j hD hj).part (D.Touches A) h' False
    from part_congr_coloring _ (touches_ihxSwap D v w j hD hj A) _ _ _]
  exact iso_part_ihxSwap_of_eq D v w j hD hj _ _ h' hv hw _

/-! ### Merging and exchanging legs -/

/-- In the diagram with two legs of `A` merged, a vertex or leg is joined to a remaining leg
of `A` exactly if the vertex or leg for which it stands was joined to a leg of `A`. -/
theorem touches_fuse (D : TangleDiagram S) {p q : D.L} (hpq : p ≠ q) {A : D.L → Prop}
    (hp : A p) (hq : A q) :
    (D.fuse p q hpq).Touches (fun l => A l.1) = fun a => D.Touches A (fuseNode q a) := by
  have hc' : (D.fuse p q hpq).IsNodeColoring fun a => D.Touches A (fuseNode q a) :=
    (isNodeColoring_fuse_iff D hpq _).2 ⟨D.isNodeColoring_touches A,
      propext ⟨fun _ => D.touches_self hq, fun _ => D.touches_self hp⟩⟩
  funext a
  refine propext ⟨?_, ?_⟩
  · rintro ⟨l, hl, h⟩
    have h1 := Linked.apply_eq (fun a => D.Touches A (fuseNode q a)) hc' h
    exact h1.mpr (D.touches_self hl)
  · intro h
    obtain ⟨l, hl, hlink⟩ := h
    have hc₂ : D.IsNodeColoring fun b =>
        (D.fuse p q hpq).Touches (fun l => A l.1) ((fuseNode q).symm b) := by
      refine ((isNodeColoring_fuse_iff D hpq _).1 fun x => ?_).1
      have e := (D.fuse p q hpq).isNodeColoring_touches (fun l => A l.1) x
      exact (congrArg ((D.fuse p q hpq).Touches fun l => A l.1)
        ((fuseNode q).symm_apply_apply _)).trans
          (e.trans (congrArg ((D.fuse p q hpq).Touches fun l => A l.1)
            ((fuseNode q).symm_apply_apply _)).symm)
    have h1 : (D.fuse p q hpq).Touches (fun l => A l.1) a =
        (D.fuse p q hpq).Touches (fun l => A l.1) ((fuseNode q).symm (Sum.inr l)) :=
      (congrArg ((D.fuse p q hpq).Touches fun l => A l.1)
        ((fuseNode q).symm_apply_apply a)).symm.trans
          (Linked.apply_eq (D := D.graph)
            (fun b => (D.fuse p q hpq).Touches (fun l => A l.1) ((fuseNode q).symm b)) hc₂ hlink)
    rw [h1]
    by_cases hlq : l = q
    · subst hlq
      have e : (fuseNode (V := D.V) l).symm (Sum.inr l) = Sum.inl none := by
        rw [Equiv.symm_apply_eq]
        rfl
      rw [e]
      refine ⟨⟨p, hpq⟩, hp, ?_⟩
      have h2 := (D.fuse p l hpq).graph.linked_pair (Sum.inl (none, 0))
      rwa [fuse_pair_none_zero] at h2
    · have e : (fuseNode (V := D.V) q).symm (Sum.inr l) = Sum.inr ⟨l, hlq⟩ := by
        rw [Equiv.symm_apply_eq]
        rfl
      rw [e]
      exact (D.fuse p q hpq).touches_self (A := fun l => A l.1) hl

/-- Merging two legs of `A` does not change the part away from `A`. -/
theorem iso_away_fuse (D : TangleDiagram S) {p q : D.L} (hpq : p ≠ q) {A : D.L → Prop}
    (hp : A p) (hq : A q) : Iso κ (D.away A) ((D.fuse p q hpq).away fun l => A l.1) := by
  have hc' : (D.fuse p q hpq).IsNodeColoring fun a => D.Touches A (fuseNode q a) :=
    (isNodeColoring_fuse_iff D hpq _).2 ⟨D.isNodeColoring_touches A,
      propext ⟨fun _ => D.touches_self hq, fun _ => D.touches_self hp⟩⟩
  rw [show (D.fuse p q hpq).away (fun l => A l.1) =
    (D.fuse p q hpq).part (fun a => D.Touches A (fuseNode q a)) hc' False from
    part_congr_coloring _ (touches_fuse D hpq hp hq) _ _ _]
  exact iso_part_fuse_of_ne D hpq _ _ hc' False (fun e => by rw [← e]; exact D.touches_self hp)
    fun e => by rw [← e]; exact D.touches_self hq

/-- Exchanging two neighbouring legs, one of them in `A`, does not change the part away from
`A`. -/
theorem iso_away_permLegs (D : TangleDiagram S) {s : S} {l₁ l₂ : List D.L} {p q : D.L}
    (hl : D.legs s = l₁ ++ p :: q :: l₂) {A : D.L → Prop} (hA : A p ∨ A q) :
    Iso κ (D.away A) ((D.permLegs (Equiv.swap p q)).away A) :=
  iso_part_permLegs_of_ne D hl _ (D.isNodeColoring_touches A) False <| by
    rcases hA with hA | hA
    · exact Or.inl fun e => by rw [← e]; exact D.touches_self hA
    · exact Or.inr fun e => by rw [← e]; exact D.touches_self hA

end TangleDiagram

end Jacobi

end
