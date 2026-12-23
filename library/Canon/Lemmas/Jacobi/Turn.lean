import Canon.Lemmas.Jacobi.TangleIso
import Mathlib.Data.List.Count
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Turning the half-edges at the trivalent vertices

A Jacobi diagram on a skeleton lists the three half-edges at each trivalent vertex in the slots
`0`, `1`, `2`; only their cyclic order is part of the diagram. Turning the three half-edges at a
vertex, so that each moves to the next slot, is the result of two exchanges of slots, and so does
not change the class of the diagram in the spaces of diagrams. Hence two presentations that differ
by a renaming of the vertices and legs together with a turn at each trivalent vertex, and that
place the legs in the same way at every site, have the same class.

## Main results

* `Jacobi.TangleSpace.of_turn`: turning at the vertices of a list does not change the class.
* `Jacobi.TangleSpace.of_eq_of_turnMap`: presentations that correspond under `turnMap` have the
  same class.
-/

namespace Jacobi

namespace TangleDiagram

variable {S : Type}

/-- The map of half-edges given by bijections `f` of the trivalent vertices and `g` of the legs
together with a turn `r v` at each trivalent vertex `v`: the half-edge in slot `i` of `v` goes to
slot `i + r v` of `f v`, and the half-edge of a leg `l` to that of `g l`. -/
def turnMap {V W L M : Type*} (f : V ≃ W) (g : L ≃ M) (r : V → Fin 3) :
    HalfEdge V L → HalfEdge W M :=
  Sum.map (fun p => (f p.1, p.2 + r p.1)) g

/-- With the identity bijections and no turn, every half-edge stays in place. -/
theorem turnMap_refl_zero {V L : Type*} (x : HalfEdge V L) :
    turnMap (Equiv.refl V) (Equiv.refl L) (fun _ => 0) x = x := by
  rcases x with ⟨v, i⟩ | l
  · exact congrArg (fun j => (Sum.inl (v, j) : HalfEdge V L)) (add_zero i)
  · rfl

/-- Without a turn, the map of half-edges is the one given by the two bijections alone. -/
theorem turnMap_zero {V W L M : Type*} (f : V ≃ W) (g : L ≃ M) (x : HalfEdge V L) :
    turnMap f g (fun _ => 0) x = halfEdgeEquiv f g x := by
  rcases x with ⟨v, i⟩ | l
  · exact congrArg (fun j => (Sum.inl (f v, j) : HalfEdge W M)) (add_zero i)
  · rfl

/-- Two such maps of half-edges compose to the map given by the composed bijections and the sum
of the turns. -/
theorem turnMap_turnMap {V W U L M N : Type*} (f : V ≃ W) (g : L ≃ M) (r : V → Fin 3)
    (f' : W ≃ U) (g' : M ≃ N) (r' : W → Fin 3) (x : HalfEdge V L) :
    turnMap f' g' r' (turnMap f g r x)
      = turnMap (f.trans f') (g.trans g') (fun v => r v + r' (f v)) x := by
  rcases x with ⟨v, i⟩ | l
  · exact congrArg (fun j => (Sum.inl (f' (f v), j) : HalfEdge U N)) (add_assoc i (r v) (r' (f v)))
  · rfl

/-- The inverse bijections with the opposite turns undo the map of half-edges. -/
theorem turnMap_symm_turnMap {V W L M : Type*} (f : V ≃ W) (g : L ≃ M) (r : V → Fin 3)
    (x : HalfEdge V L) :
    turnMap f.symm g.symm (fun w => -r (f.symm w)) (turnMap f g r x) = x := by
  rcases x with ⟨v, i⟩ | l
  · change (Sum.inl (f.symm (f v), i + r v + -r (f.symm (f v))) : HalfEdge V L) = Sum.inl (v, i)
    rw [Equiv.symm_apply_apply, add_neg_cancel_right]
  · change (Sum.inr (g.symm (g l)) : HalfEdge V L) = Sum.inr l
    rw [Equiv.symm_apply_apply]

/-- The map of half-edges undoes the one of the inverse bijections with the opposite turns. -/
theorem turnMap_turnMap_symm {V W L M : Type*} (f : V ≃ W) (g : L ≃ M) (r : V → Fin 3)
    (y : HalfEdge W M) :
    turnMap f g r (turnMap f.symm g.symm (fun w => -r (f.symm w)) y) = y := by
  rcases y with ⟨w, i⟩ | l
  · change (Sum.inl (f (f.symm w), i + -r (f.symm w) + r (f.symm w)) : HalfEdge W M)
      = Sum.inl (w, i)
    rw [Equiv.apply_symm_apply, neg_add_cancel_right]
  · change (Sum.inr (g (g.symm l)) : HalfEdge W M) = Sum.inr l
    rw [Equiv.apply_symm_apply]

/-- The permutation of the half-edges that moves each half-edge at the vertex `v` to the next
slot: slot `0` to slot `1`, slot `1` to slot `2` and slot `2` to slot `0`. -/
def stepPerm (D : TangleDiagram S) (v : D.V) : Equiv.Perm (HalfEdge D.V D.L) :=
  Equiv.swap (Sum.inl (v, (0 : Fin 3))) (Sum.inl (v, (1 : Fin 3))) *
    Equiv.swap (Sum.inl (v, (1 : Fin 3))) (Sum.inl (v, (2 : Fin 3)))

/-- The step at `v` moves the half-edge in slot `i` of `v` to slot `i + 1`. -/
theorem stepPerm_inl_self (D : TangleDiagram S) (v : D.V) (i : Fin 3) :
    D.stepPerm v (Sum.inl (v, i)) = Sum.inl (v, i + 1) := by
  fin_cases i <;> simp [stepPerm, Equiv.swap_apply_def]

/-- The step at `v` fixes the half-edges at the other trivalent vertices. -/
theorem stepPerm_inl_of_ne (D : TangleDiagram S) {v w : D.V} (h : w ≠ v) (i : Fin 3) :
    D.stepPerm v (Sum.inl (w, i)) = Sum.inl (w, i) := by
  simp [stepPerm, Equiv.swap_apply_def, h]

/-- The step at `v` fixes the half-edges of the legs. -/
theorem stepPerm_inr (D : TangleDiagram S) (v : D.V) (a : D.L) :
    D.stepPerm v (Sum.inr a) = Sum.inr a := by
  simp [stepPerm, Equiv.swap_apply_def]

/-- The permutation of the half-edges that makes one step at each vertex of a list, one vertex
after the other; a vertex that is listed several times is turned as many times. -/
def turnPerm (D : TangleDiagram S) (l : List D.V) : Equiv.Perm (HalfEdge D.V D.L) :=
  (l.map D.stepPerm).prod

/-- Turning along a list makes the step at its first vertex after the steps of its tail. -/
theorem turnPerm_cons (D : TangleDiagram S) (v : D.V) (l : List D.V) :
    D.turnPerm (v :: l) = D.stepPerm v * D.turnPerm l := by
  rw [turnPerm, List.map_cons, List.prod_cons]; rfl

/-- Turning fixes the half-edges of the legs. -/
theorem turnPerm_inr (D : TangleDiagram S) (l : List D.V) (a : D.L) :
    D.turnPerm l (Sum.inr a) = Sum.inr a := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [turnPerm_cons, Equiv.Perm.mul_apply, ih, stepPerm_inr]

/-- Turning at the vertices of a list moves the half-edge in slot `i` of `v` forward by as many
slots as `v` occurs in the list. -/
theorem turnPerm_inl (D : TangleDiagram S) (l : List D.V) (v : D.V) (i : Fin 3) :
    D.turnPerm l (Sum.inl (v, i)) = Sum.inl (v, i + Fin.ofNat 3 (l.count v)) := by
  induction l with
  | nil =>
    change (Sum.inl (v, i) : HalfEdge D.V D.L) = Sum.inl (v, i + Fin.ofNat 3 0)
    rw [Fin.ofNat_zero, add_zero]
  | cons w l ih =>
    rw [turnPerm_cons, Equiv.Perm.mul_apply, ih]
    by_cases h : v = w
    · subst h
      rw [stepPerm_inl_self, List.count_cons_self, add_assoc, Fin.ofNat_add]
      rfl
    · rw [stepPerm_inl_of_ne D h, List.count_cons_of_ne (Ne.symm h)]

/-- After the half-edges have been turned along a list of vertices, every vertex is still
joined to a leg by a chain of edges. -/
theorem linked_leg_turn (D : TangleDiagram S) (l : List D.V) (u : D.V) :
    ∃ a : D.L, (D.graph.conj (D.turnPerm l)).Linked (Sum.inl u) (Sum.inr a) := by
  induction l with
  | nil =>
    have h : D.turnPerm [] = 1 := rfl
    rw [h, Diagram.conj_one]
    exact D.linked_leg u
  | cons v l ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a, ?_⟩
    rw [turnPerm_cons, stepPerm, mul_assoc, Diagram.conj_mul, Diagram.conj_mul]
    exact Diagram.Linked.conj_swap_slots v 0 1 (Diagram.Linked.conj_swap_slots v 1 2 ha)

/-- The diagram in which the three half-edges at each vertex of a list have been turned by one
step, so that the half-edge in each slot takes over the partner of the one in the slot before;
a vertex listed several times is turned as many times. The cyclic order at each vertex is
unchanged. -/
def turn (D : TangleDiagram S) (l : List D.V) : TangleDiagram S :=
  { D with
    graph := D.graph.conj (D.turnPerm l)
    linked_leg := D.linked_leg_turn l }

/-- One more step at `v` is the result of two exchanges of slots at `v`. -/
theorem turn_cons (D : TangleDiagram S) (v : D.V) (l : List D.V) :
    D.turn (v :: l) = ((D.turn l).swapSlots v 1 2).swapSlots v 0 1 := by
  unfold turn swapSlots
  congr 1

/-- The step at `v` is the turn by one slot at `v` and by none at the other vertices. -/
theorem turnMap_single (D : TangleDiagram S) (v : D.V) (x : HalfEdge D.V D.L) :
    turnMap (Equiv.refl _) (Equiv.refl _) (fun w => if w = v then 1 else 0) x
      = D.stepPerm v x := by
  rcases x with ⟨w, i⟩ | a
  · by_cases h : w = v
    · subst h
      rw [stepPerm_inl_self]
      exact congrArg (fun j => (Sum.inl (w, i + j) : HalfEdge D.V D.L)) (if_pos rfl)
    · rw [stepPerm_inl_of_ne D h]
      change (Sum.inl (w, i + if w = v then 1 else 0) : HalfEdge D.V D.L) = Sum.inl (w, i)
      rw [if_neg h, add_zero]
  · rw [stepPerm_inr]
    rfl

/-- Two exchanges of slots at `v` carry the edges along the step at `v`. -/
theorem swapSlots_swapSlots_pair (D : TangleDiagram S) (v : D.V) (x : HalfEdge D.V D.L) :
    ((D.swapSlots v 1 2).swapSlots v 0 1).graph.pair (D.stepPerm v x)
      = D.stepPerm v (D.graph.pair x) := by
  have h : ((D.swapSlots v 1 2).swapSlots v 0 1).graph = D.graph.conj (D.stepPerm v) :=
    (Diagram.conj_mul _ _ D.graph).symm
  rw [h]
  exact Diagram.map_pair_apply (D.stepPerm v) D.graph x

/-- On a finite type there is a list in which each element `a` occurs a given number `n a` of
times. -/
theorem exists_count_eq {α : Type*} [Fintype α] [DecidableEq α] (n : α → ℕ) :
    ∃ l : List α, ∀ a, l.count a = n a := by
  classical
  have key : ∀ s : List α, s.Nodup →
      ∃ l : List α, ∀ a, l.count a = if a ∈ s then n a else 0 := by
    intro s
    induction s with
    | nil => exact fun _ => ⟨[], fun a => by simp⟩
    | cons b s ih =>
      intro hs
      rw [List.nodup_cons] at hs
      obtain ⟨l, hl⟩ := ih hs.2
      refine ⟨List.replicate (n b) b ++ l, fun a => ?_⟩
      rw [List.count_append, hl, List.count_replicate]
      by_cases hab : a = b
      · subst hab
        simp [hs.1]
      · have hba : ¬ b = a := fun h => hab h.symm
        simp [hab, hba]
  obtain ⟨l, hl⟩ := key Finset.univ.toList (Finset.nodup_toList _)
  exact ⟨l, fun a => by rw [hl, if_pos (Finset.mem_toList.mpr (Finset.mem_univ a))]⟩

/-- Every choice of a turn at each trivalent vertex is made by turning along a list. -/
theorem exists_turnPerm_eq (D : TangleDiagram S) (r : D.V → Fin 3) :
    ∃ l : List D.V, ∀ x, D.turnPerm l x = turnMap (Equiv.refl _) (Equiv.refl _) r x := by
  obtain ⟨l, hl⟩ := exists_count_eq fun v => (r v).val
  refine ⟨l, fun x => ?_⟩
  rcases x with ⟨v, i⟩ | a
  · rw [turnPerm_inl, hl, Fin.ofNat_val_eq_self]
    rfl
  · rw [turnPerm_inr]
    rfl

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind}

/-- The class of a diagram depends only on the cyclic order of the half-edges at each trivalent
vertex: turning the three half-edges at the vertices of a list does not change it. -/
theorem of_turn (D : TangleDiagram S) (l : List D.V) : of k κ (D.turn l) = of k κ D := by
  induction l with
  | nil => congr 1
  | cons v l ih =>
    have h1 := of_swapSlots (k := k) (κ := κ) ((D.turn l).swapSlots v 1 2) v (i := 0) (j := 1)
      (by decide)
    have h2 := of_swapSlots (k := k) (κ := κ) (D.turn l) v (i := 1) (j := 2) (by decide)
    rw [turn_cons, h1, h2, neg_neg, ih]

/-- Two presentations of one diagram have the same class: if bijections `f` of the trivalent
vertices and `g` of the legs, together with a turn `r v` of the three half-edges at each trivalent
vertex `v`, carry the edges of `D` to the edges of `E`, and if at every site the legs of `E` are
placed as the images of the legs of `D`, then `D` and `E` have the same class in the space of
diagrams. -/
theorem of_eq_of_turnMap {D E : TangleDiagram S} (f : D.V ≃ E.V) (g : D.L ≃ E.L)
    (r : D.V → Fin 3)
    (hpair : ∀ x, E.graph.pair (turnMap f g r x) = turnMap f g r (D.graph.pair x))
    (hlegs : ∀ s, (κ s).SameLegs (E.legs s) ((D.legs s).map g)) : of k κ E = of k κ D := by
  obtain ⟨l, hl⟩ := D.exists_turnPerm_eq r
  have hcomp : ∀ x, halfEdgeEquiv f g (D.turnPerm l x) = turnMap f g r x := by
    intro x
    rw [hl]
    rcases x with ⟨v, i⟩ | a <;> rfl
  have hiso : Iso κ (D.turn l) E := by
    refine Iso.of_pair (D := D.turn l) f g (fun y => ?_) hlegs
    obtain ⟨x, rfl⟩ := (D.turnPerm l).surjective y
    have hp : (D.turn l).graph.pair (D.turnPerm l x) = D.turnPerm l (D.graph.pair x) :=
      Diagram.map_pair_apply (D.turnPerm l) D.graph x
    calc E.graph.pair (halfEdgeEquiv f g (D.turnPerm l x))
        = E.graph.pair (turnMap f g r x) := congrArg _ (hcomp x)
      _ = turnMap f g r (D.graph.pair x) := hpair x
      _ = halfEdgeEquiv f g (D.turnPerm l (D.graph.pair x)) := (hcomp _).symm
      _ = halfEdgeEquiv f g ((D.turn l).graph.pair (D.turnPerm l x)) := congrArg _ hp.symm
  rw [of_iso hiso, of_turn]

end TangleSpace

end Jacobi
