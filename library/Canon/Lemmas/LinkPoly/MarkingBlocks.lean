/-
A list of the arcs of an oriented diagram, component by component, is a marking.
-/
import Canon.Lemmas.LinkPoly.MarkingSmooth
import Canon.Lemmas.Diagram.Component

/-!
# Markings from a list of the arcs, component by component

An arc of an oriented diagram is named by the dart at which it leaves a crossing.  Let the arcs
be listed in blocks, every arc once, such that in each block every arc is followed by the arc
which continues it across the crossing at which it ends, and the last arc of the block is
continued by the first.  Then the blocks are the components with crossings, and giving to every
passage the position in the list of the arc that ends at it is a marking.

## Main results

* `LinkPoly.Descent.isMarking_of_blocks`: the positions in the list are a marking.
* `LinkPoly.Descent.numComponents_eq_of_blocks`: the number of components is the number of
  blocks plus the number of components without crossings.
-/

namespace LinkPoly

namespace Descent

open Diagram

section Lists

variable {α : Type*} {blocks : List (List α)} {x y : α} {j k : ℕ}

/-- If the concatenation has no repetition, an element lies in one list only. -/
theorem eq_of_mem_getElem (hnd : blocks.flatten.Nodup) (hj : j < blocks.length)
    (hk : k < blocks.length) (hxj : x ∈ blocks[j]) (hxk : x ∈ blocks[k]) : j = k := by
  have hp := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hnd).2
  rcases lt_trichotomy j k with h | h | h
  · exact absurd hxk (List.disjoint_left.mp (hp j k hj hk h) hxj)
  · exact h
  · exact absurd hxj (List.disjoint_left.mp (hp k j hk hj h) hxk)

/-- The lengths of the lists before the `k + 1`-st one. -/
theorem length_flatten_take_succ (hk : k < blocks.length) :
    (blocks.take (k + 1)).flatten.length = (blocks.take k).flatten.length + blocks[k].length := by
  rw [List.take_succ_eq_append_getElem hk, List.flatten_append, List.length_append,
    List.flatten_singleton]

/-- The lengths of the lists before the `k`-th one grow with `k`. -/
theorem length_flatten_take_le (h : j ≤ k) (hk : k ≤ blocks.length) :
    (blocks.take j).flatten.length ≤ (blocks.take k).flatten.length := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (by rw [length_flatten_take_succ (by omega)]; omega)

variable [BEq α] [LawfulBEq α]

/-- The index of the first of the lists `blocks` that contains `x`, or the number of the lists
when none of them does. -/
def blockIdx (blocks : List (List α)) (x : α) : ℕ :=
  blocks.findIdx fun b => decide (x ∈ b)

/-- An element of the concatenation lies in one of the lists. -/
theorem blockIdx_lt (hx : x ∈ blocks.flatten) : blockIdx blocks x < blocks.length := by
  obtain ⟨b, hb, hxb⟩ := List.mem_flatten.mp hx
  exact List.findIdx_lt_length_of_exists ⟨b, hb, decide_eq_true hxb⟩

/-- An element of the concatenation lies in the list with its index. -/
theorem mem_getElem_blockIdx (hx : x ∈ blocks.flatten) :
    x ∈ blocks[blockIdx blocks x]'(blockIdx_lt hx) :=
  of_decide_eq_true
    (List.findIdx_getElem (p := fun b => decide (x ∈ b)) (xs := blocks) (w := blockIdx_lt hx))

/-- If the concatenation has no repetition, the index of an element of the `k`-th list is `k`. -/
theorem blockIdx_eq (hnd : blocks.flatten.Nodup) (hk : k < blocks.length) (hx : x ∈ blocks[k]) :
    blockIdx blocks x = k :=
  have hF : x ∈ blocks.flatten := List.mem_flatten.mpr ⟨_, List.getElem_mem hk, hx⟩
  eq_of_mem_getElem hnd (blockIdx_lt hF) hk (mem_getElem_blockIdx hF) hx

/-- The position in the concatenation of an element of the `k`-th list: the lengths of the lists
before it, and its position in its list. -/
theorem idxOf_flatten (hnd : blocks.flatten.Nodup) (hk : k < blocks.length) (hx : x ∈ blocks[k]) :
    blocks.flatten.idxOf x = (blocks.take k).flatten.length + blocks[k].idxOf x := by
  have h1 : blocks = blocks.take k ++ blocks[k] :: blocks.drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have h2 : blocks.flatten =
      (blocks.take k).flatten ++ (blocks[k] ++ (blocks.drop (k + 1)).flatten) :=
    (congrArg List.flatten h1).trans (by rw [List.flatten_append, List.flatten_cons])
  rw [h2] at hnd ⊢
  have h3 : x ∉ (blocks.take k).flatten := fun h =>
    (List.nodup_append.mp hnd).2.2 x h x (List.mem_append_left _ hx) rfl
  rw [List.idxOf_append_of_notMem h3, List.idxOf_append_of_mem hx]

/-- If the concatenation has no repetition, the elements of a list stand before the elements of
the lists after it. -/
theorem idxOf_flatten_lt (hnd : blocks.flatten.Nodup) (hx : x ∈ blocks.flatten)
    (hy : y ∈ blocks.flatten) (h : blockIdx blocks x < blockIdx blocks y) :
    blocks.flatten.idxOf x < blocks.flatten.idxOf y := by
  rw [idxOf_flatten hnd (blockIdx_lt hx) (mem_getElem_blockIdx hx),
    idxOf_flatten hnd (blockIdx_lt hy) (mem_getElem_blockIdx hy)]
  have h1 := length_flatten_take_succ (blockIdx_lt hx)
  have h2 := length_flatten_take_le (j := blockIdx blocks x + 1) h (blockIdx_lt hy).le
  have h3 := List.idxOf_lt_length_iff.mpr (mem_getElem_blockIdx hx)
  omega

end Lists

section Chains

variable {D : PD} {b : List D.Dart}

/-- A block contains, with an arc, the arc that continues it across the crossing at which it
ends. -/
theorem opp_edge_mem_of_isChain (hchain : List.IsChain (fun u v => v = D.opp (D.edge u)) b)
    (hclose : ∀ u ∈ b.getLast?, ∀ v ∈ b.head?, D.opp (D.edge u) = v) {x : D.Dart}
    (hx : x ∈ b) : D.opp (D.edge x) ∈ b := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  by_cases h : j + 1 < b.length
  · rw [← List.isChain_iff_getElem.mp hchain j h]
    exact List.getElem_mem h
  · have hb : b ≠ [] := List.ne_nil_of_length_pos (by omega)
    have h1 : b.getLast? = some b[j] := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      congr 2
      omega
    rw [hclose b[j] h1 (b.head hb) (List.head?_eq_some_head hb)]
    exact List.head_mem hb

/-- The arcs of a block lie on the component of its first arc. -/
theorem componentOf_eq_head_of_isChain
    (hchain : List.IsChain (fun u v => v = D.opp (D.edge u)) b) (hb : b ≠ []) {x : D.Dart}
    (hx : x ∈ b) : D.componentOf x = D.componentOf (b.head hb) := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  clear hx
  induction j with
  | zero => rw [List.head_eq_getElem]
  | succ j ih =>
    rw [List.isChain_iff_getElem.mp hchain j hj, D.componentOf_opp, D.componentOf_edge]
    exact ih (by omega)

/-- In a list of blocks without repetition, an arc of a block that has a later arc in the same
block is followed in the list by the arc that continues it. -/
theorem idxOf_opp_edge_of_lt {blocks : List (List D.Dart)} (hnd : blocks.flatten.Nodup) {k : ℕ}
    (hk : k < blocks.length)
    (hchain : List.IsChain (fun u v => v = D.opp (D.edge u)) blocks[k]) {u v : D.Dart}
    (hu : u ∈ blocks[k]) (hv : v ∈ blocks[k])
    (hlt : blocks.flatten.idxOf u < blocks.flatten.idxOf v) :
    blocks.flatten.idxOf (D.opp (D.edge u)) = blocks.flatten.idxOf u + 1 := by
  rw [idxOf_flatten hnd hk hu, idxOf_flatten hnd hk hv] at hlt
  have h1 : blocks[k].idxOf u + 1 < blocks[k].length := by
    have := List.idxOf_lt_length_iff.mpr hv
    omega
  have h2 : blocks[k][blocks[k].idxOf u + 1] = D.opp (D.edge u) := by
    rw [List.isChain_iff_getElem.mp hchain _ h1, List.getElem_idxOf]
  have hbnd : blocks[k].Nodup := (List.nodup_flatten.mp hnd).1 _ (List.getElem_mem hk)
  rw [← h2, idxOf_flatten hnd hk (List.getElem_mem h1), idxOf_flatten hnd hk hu,
    hbnd.idxOf_getElem, Nat.add_assoc]

end Chains

section Marking

variable (X : Σ D : PD, D.Orientation) (blocks : List (List X.1.Dart))

/-- **A list of the arcs, component by component, is a marking.**  Let the arcs of an oriented
diagram, named by the darts at which they leave the crossings, be listed in blocks, every arc
once, such that in each block every arc is followed by the arc which continues it across the
crossing at which it ends, and the last arc of a block is continued by the first.  Giving to
every passage the position in the list of the arc that ends at it is a marking. -/
theorem isMarking_of_blocks (hnd : blocks.flatten.Nodup)
    (hall : ∀ d, d ∈ blocks.flatten ↔ X.2.out d = true)
    (hchain : ∀ b ∈ blocks, List.IsChain (fun u v => v = X.1.opp (X.1.edge u)) b)
    (hclose : ∀ b ∈ blocks, ∀ u ∈ b.getLast?, ∀ v ∈ b.head?, X.1.opp (X.1.edge u) = v) :
    IsMarking X fun i => blocks.flatten.idxOf (X.1.edge i) := by
  have hF : ∀ i, X.2.out i = false → X.1.edge i ∈ blocks.flatten := fun i hi =>
    (hall _).mpr (by rw [X.2.out_edge, hi]; rfl)
  have hbi : ∀ u, u ∈ blocks.flatten →
      blockIdx blocks (X.1.opp (X.1.edge u)) = blockIdx blocks u := fun u hu =>
    blockIdx_eq hnd (blockIdx_lt hu)
      (opp_edge_mem_of_isChain (hchain _ (List.getElem_mem _)) (hclose _ (List.getElem_mem _))
        (mem_getElem_blockIdx hu))
  have hnp : ∀ i, X.1.edge (nextPass X.1 i) = X.1.opp (X.1.edge (X.1.edge i)) := fun i => by
    rw [nextPass_apply, X.1.edge_edge, X.1.edge_edge]
  refine isMarking_of_rel
    (fun i j => blockIdx blocks (X.1.edge i) = blockIdx blocks (X.1.edge j))
    ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ ?_ ?_ ?_ ?_
  · intro i j hi _ h
    have h1 := (List.idxOf_inj (hF i hi)).mp h
    rw [← X.1.edge_edge i, h1, X.1.edge_edge]
  · intro i hi
    show blockIdx blocks (X.1.edge i) = blockIdx blocks (X.1.edge (nextPass X.1 i))
    rw [hnp, hbi _ (hF i hi)]
  · intro i j hi hj hij hlt
    have hu := hF i hi
    have hk := blockIdx_lt hu
    have hvb : X.1.edge j ∈ blocks[blockIdx blocks (X.1.edge i)] := by
      have := mem_getElem_blockIdx (hF j hj)
      simpa only [hij] using this
    have h1 := idxOf_opp_edge_of_lt hnd hk (hchain _ (List.getElem_mem hk))
      (mem_getElem_blockIdx hu) hvb hlt
    show blocks.flatten.idxOf (X.1.edge i) < blocks.flatten.idxOf (X.1.edge (nextPass X.1 i)) ∧
      blocks.flatten.idxOf (X.1.edge (nextPass X.1 i)) ≤ blocks.flatten.idxOf (X.1.edge j)
    rw [hnp, h1]
    exact ⟨Nat.lt_succ_self _, hlt⟩
  · intro i j i' j' hi hj hi' hj' hii' hjj' hij hlt
    rcases lt_trichotomy (blockIdx blocks (X.1.edge i)) (blockIdx blocks (X.1.edge j))
      with h | h | h
    · exact idxOf_flatten_lt hnd (hF i' hi') (hF j' hj') (hii' ▸ hjj' ▸ h)
    · exact absurd h hij
    · exact absurd (idxOf_flatten_lt hnd (hF j hj) (hF i hi) h) (not_lt.mpr hlt.le)

/-- **The blocks are the components with crossings.**  If the arcs of an oriented diagram are
listed in nonempty blocks, every arc once, such that in each block every arc is followed by the
arc which continues it across the crossing at which it ends, and the last arc of a block is
continued by the first, the number of components of the diagram is the number of blocks plus the
number of components without crossings. -/
theorem numComponents_eq_of_blocks (hnd : blocks.flatten.Nodup)
    (hall : ∀ d, d ∈ blocks.flatten ↔ X.2.out d = true) (hne : ∀ b ∈ blocks, b ≠ [])
    (hchain : ∀ b ∈ blocks, List.IsChain (fun u v => v = X.1.opp (X.1.edge u)) b)
    (hclose : ∀ b ∈ blocks, ∀ u ∈ b.getLast?, ∀ v ∈ b.head?, X.1.opp (X.1.edge u) = v) :
    X.1.numComponentsB = X.1.loops + blocks.length := by
  have hbi : ∀ u, u ∈ blocks.flatten →
      blockIdx blocks (X.1.opp (X.1.edge u)) = blockIdx blocks u := fun u hu =>
    blockIdx_eq hnd (blockIdx_lt hu)
      (opp_edge_mem_of_isChain (hchain _ (List.getElem_mem _)) (hclose _ (List.getElem_mem _))
        (mem_getElem_blockIdx hu))
  -- the index of the block of the arc through a dart is constant on the components
  have hg : ∀ d d', X.1.componentOf d = X.1.componentOf d' →
      blockIdx blocks (if X.2.out d = true then d else X.1.edge d) =
        blockIdx blocks (if X.2.out d' = true then d' else X.1.edge d') := by
    intro d d' h
    refine X.1.eq_of_componentOf_eq
      (fun d => blockIdx blocks (if X.2.out d = true then d else X.1.edge d)) (fun d => ?_)
      (fun d => ?_) h
    · show blockIdx blocks (if X.2.out (X.1.edge d) = true then X.1.edge d
        else X.1.edge (X.1.edge d)) = blockIdx blocks (if X.2.out d = true then d else X.1.edge d)
      rw [X.2.out_edge, X.1.edge_edge]
      cases X.2.out d <;> rfl
    · show blockIdx blocks (if X.2.out (X.1.opp d) = true then X.1.opp d
        else X.1.edge (X.1.opp d)) = blockIdx blocks (if X.2.out d = true then d else X.1.edge d)
      rw [X.2.out_opp]
      cases hd : X.2.out d
      · have h1 := hbi (X.1.edge d) ((hall _).mpr (by rw [X.2.out_edge, hd]; rfl))
        rw [X.1.edge_edge] at h1
        simpa using h1
      · have h1 := hbi (X.1.edge (X.1.opp d))
          ((hall _).mpr (by rw [X.2.out_edge, X.2.out_opp, hd]; rfl))
        rw [X.1.edge_edge, X.1.opp_opp] at h1
        simpa using h1.symm
  -- the first arcs of the blocks represent the components with crossings
  have hbij : Function.Bijective fun k : Fin blocks.length =>
      Quotient.mk X.1.componentSetoid (blocks[k].head (hne _ (List.getElem_mem k.2))) := by
    constructor
    · intro k l h
      have hk : ∀ k : Fin blocks.length, blockIdx blocks
          (if X.2.out (blocks[k].head (hne _ (List.getElem_mem k.2))) = true
            then blocks[k].head (hne _ (List.getElem_mem k.2))
            else X.1.edge (blocks[k].head (hne _ (List.getElem_mem k.2)))) = k := by
        intro k
        have h1 : blocks[k].head (hne _ (List.getElem_mem k.2)) ∈ blocks[k] := List.head_mem _
        rw [if_pos ((hall _).mp (List.mem_flatten.mpr ⟨_, List.getElem_mem k.2, h1⟩))]
        exact blockIdx_eq hnd k.2 h1
      have h2 := hg _ _ (congrArg Sum.inl h)
      rw [hk k, hk l] at h2
      exact Fin.ext h2
    · intro q
      induction q using Quotient.inductionOn with
      | _ d =>
        have key : ∀ u, u ∈ blocks.flatten → ∃ k : Fin blocks.length,
            X.1.componentOf (blocks[k].head (hne _ (List.getElem_mem k.2))) =
              X.1.componentOf u := by
          intro u hu
          exact ⟨⟨_, blockIdx_lt hu⟩, (componentOf_eq_head_of_isChain
            (hchain _ (List.getElem_mem _)) (hne _ (List.getElem_mem _))
            (mem_getElem_blockIdx hu)).symm⟩
        cases hd : X.2.out d
        · obtain ⟨k, hk⟩ := key (X.1.edge d) ((hall _).mpr (by rw [X.2.out_edge, hd]; rfl))
          rw [X.1.componentOf_edge] at hk
          exact ⟨k, Sum.inl_injective hk⟩
        · obtain ⟨k, hk⟩ := key d ((hall _).mpr hd)
          exact ⟨k, Sum.inl_injective hk⟩
  have hcard := Fintype.card_of_bijective hbij
  have h := X.1.card_component
  change Fintype.card (Quotient X.1.componentSetoid ⊕ Fin X.1.loops) = _ at h
  rw [Fintype.card_sum, Fintype.card_fin, ← hcard, Fintype.card_fin] at h
  omega

end Marking

end Descent

end LinkPoly
