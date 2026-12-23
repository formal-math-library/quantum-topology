/-
Weights of the arcs of a partially read sliced diagram in a state sum.
-/
import Canon.Hopf.TangleForm
import Canon.Lemmas.Diagram.SlicedScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Weights of arcs in a state sum

When a sliced diagram is read from the top, the part read so far consists of arcs with both ends
on its lower boundary and of closed components (`Diagram.Sliced.scan`).  In the state sum of a
matrix representation `ρ` of a Hopf algebra an arc contributes a matrix entry of the product of
the elements carried by the events along it, and a closed component a trace.  This file defines
these contributions and proves the contraction identities by which a further piece of the diagram
prolongs, joins or closes arcs.

## Main definitions

* `Hopf.wordOf lit evs`: the product of the elements `lit ev` of the events of a list, later
  events to the left.
* `Hopf.arcWeight`, `Hopf.arcsWeight`, `Hopf.loopWeight`: the contribution of an arc, of a list of
  arcs, and of a closed component.

## Main results

* `Hopf.sum_strandWeight_mul_arcsWeight`: prolonging an arc by a strand.
* `Hopf.sum_min_loop`, `Hopf.sum_min_merge`: closing an arc and joining two arcs by a minimum.
-/

namespace Hopf

open Diagram Diagram.Sliced

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {n : ℕ}

/-- The product of the elements of the events of a list under a valuation `lit` of the events,
the element of a later event standing to the left of that of an earlier one. -/
def wordOf (lit : Event → A) (evs : List Event) : A := (evs.reverse.map lit).prod

/-- The word of no event is `1`. -/
@[simp]
theorem wordOf_nil (lit : Event → A) : wordOf lit [] = 1 := rfl

/-- The word of two lists of events put together: the word of the later events stands to the
left. -/
theorem wordOf_append (lit : Event → A) (l l' : List Event) :
    wordOf lit (l ++ l') = wordOf lit l' * wordOf lit l := by
  simp [wordOf]

/-- The word of one event is its element. -/
@[simp]
theorem wordOf_singleton (lit : Event → A) (ev : Event) : wordOf lit [ev] = lit ev := by
  simp [wordOf]

/-- The element of the first event stands to the right of the word of the others. -/
theorem wordOf_cons (lit : Event → A) (ev : Event) (l : List Event) :
    wordOf lit (ev :: l) = wordOf lit l * lit ev := by
  simp [wordOf]

/-- The word of a list of events depends only on the elements of its events. -/
theorem wordOf_congr {lit lit' : Event → A} {evs : List Event}
    (h : ∀ ev ∈ evs, lit ev = lit' ev) : wordOf lit evs = wordOf lit' evs := by
  unfold wordOf
  congr 1
  exact List.map_congr_left fun ev hev => h ev (List.mem_reverse.1 hev)

/-- The entry of an arc whose first end has the state `s` and whose second end has the state
`t`: if the arc is directed from its first end to its second end (upwards at `s`, downwards at
`t`) it is the entry of `X` from `s` to `t`, if it is directed the other way it is the entry of
`Y` from `t` to `s`, and it vanishes otherwise. -/
def arcEntry (X Y : Matrix (Fin n) (Fin n) k) (s t : Bool × Fin n) : k :=
  if s.1 = true ∧ t.1 = false then X t.2 s.2
  else if s.1 = false ∧ t.1 = true then Y s.2 t.2 else 0

/-- Exchanging the two ends of an arc exchanges its two matrices. -/
theorem arcEntry_swap (X Y : Matrix (Fin n) (Fin n) k) (s t : Bool × Fin n) :
    arcEntry X Y s t = arcEntry Y X t s := by
  rcases s with ⟨ds, is⟩
  rcases t with ⟨dt, it⟩
  cases ds <;> cases dt <;> simp [arcEntry]

/-- The contribution of an arc to the state sum, for the states `l` of the places of the lower
boundary. -/
def arcWeight (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (lit : Event → A) (c : Arc)
    (l : ℕ → Bool × Fin n) : k :=
  arcEntry (ρ (wordOf lit c.2.2.1)) (ρ (wordOf lit c.2.2.2)) (l c.1) (l c.2.1)

/-- The contribution of a list of arcs to the state sum. -/
def arcsWeight (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (lit : Event → A) (arcs : List Arc)
    (l : ℕ → Bool × Fin n) : k :=
  (arcs.map fun c => arcWeight ρ lit c l).prod

/-- The contribution of a closed component to the state sum: the sum of the traces for its two
directions. -/
def loopWeight (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (lit : Event → A)
    (L : List Event × List Event) : k :=
  Matrix.trace (ρ (wordOf lit L.1)) + Matrix.trace (ρ (wordOf lit L.2))

variable (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (lit : Event → A)

/-- The contribution of no arc is `1`. -/
@[simp]
theorem arcsWeight_nil (l : ℕ → Bool × Fin n) : arcsWeight ρ lit [] l = 1 := rfl

/-- The contribution of a list of arcs is the product of that of the first arc and that of the
others. -/
theorem arcsWeight_cons (c : Arc) (arcs : List Arc) (l : ℕ → Bool × Fin n) :
    arcsWeight ρ lit (c :: arcs) l = arcWeight ρ lit c l * arcsWeight ρ lit arcs l := by
  simp [arcsWeight]

/-- The contribution of two lists of arcs put together is the product of their
contributions. -/
theorem arcsWeight_append (arcs arcs' : List Arc) (l : ℕ → Bool × Fin n) :
    arcsWeight ρ lit (arcs ++ arcs') l = arcsWeight ρ lit arcs l * arcsWeight ρ lit arcs' l := by
  simp [arcsWeight]

/-- The contribution of a list of arcs does not depend on their order. -/
theorem arcsWeight_perm {arcs arcs' : List Arc} (h : arcs.Perm arcs') (l : ℕ → Bool × Fin n) :
    arcsWeight ρ lit arcs l = arcsWeight ρ lit arcs' l :=
  (h.map _).prod_eq

/-- The contribution of an arc does not change when its two ends are exchanged. -/
theorem arcWeight_swap (c : Arc) (l : ℕ → Bool × Fin n) :
    arcWeight ρ lit c.swap l = arcWeight ρ lit c l :=
  (arcEntry_swap _ _ _ _).symm

/-- The contribution of an arc does not change when the arc is turned towards a place. -/
theorem arcWeight_orient (b : ℕ) (c : Arc) (l : ℕ → Bool × Fin n) :
    arcWeight ρ lit (Arc.orient b c) l = arcWeight ρ lit c l := by
  unfold Arc.orient
  split_ifs
  · exact arcWeight_swap ρ lit c l
  · rfl

/-- The contribution of a list of arcs does not change when the arcs are turned towards a
place. -/
theorem arcsWeight_map_orient (b : ℕ) (arcs : List Arc) (l : ℕ → Bool × Fin n) :
    arcsWeight ρ lit (arcs.map (Arc.orient b)) l = arcsWeight ρ lit arcs l := by
  induction arcs with
  | nil => rfl
  | cons c arcs ih => rw [List.map_cons, arcsWeight_cons, arcsWeight_cons, ih, arcWeight_orient]

/-- The contribution of an arc depends only on the states at its two ends. -/
theorem arcWeight_congr {c : Arc} {l l' : ℕ → Bool × Fin n} (h1 : l c.1 = l' c.1)
    (h2 : l c.2.1 = l' c.2.1) : arcWeight ρ lit c l = arcWeight ρ lit c l' := by
  simp [arcWeight, h1, h2]

/-- The contribution of a list of arcs depends only on the states at their ends. -/
theorem arcsWeight_congr {arcs : List Arc} {l l' : ℕ → Bool × Fin n}
    (h : ∀ x ∈ arcEnds arcs, l x = l' x) : arcsWeight ρ lit arcs l = arcsWeight ρ lit arcs l' := by
  induction arcs with
  | nil => rfl
  | cons c arcs ih =>
    rw [arcsWeight_cons, arcsWeight_cons]
    rw [arcEnds_cons] at h
    rw [ih fun x hx => h x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)),
      arcWeight_congr ρ lit (h _ List.mem_cons_self)
        (h _ (List.mem_cons_of_mem _ List.mem_cons_self))]

/-- Moving the ends of an arc by a map of places amounts to reading the states through that
map. -/
theorem arcWeight_move (σ : ℕ → ℕ) (c : Arc) (l : ℕ → Bool × Fin n) :
    arcWeight ρ lit (Arc.move σ c) l = arcWeight ρ lit c (l ∘ σ) := rfl

/-- Moving the ends of the arcs by a map of places amounts to reading the states through that
map. -/
theorem arcsWeight_map_move (σ : ℕ → ℕ) (arcs : List Arc) (l : ℕ → Bool × Fin n) :
    arcsWeight ρ lit (arcs.map (Arc.move σ)) l = arcsWeight ρ lit arcs (l ∘ σ) := by
  induction arcs with
  | nil => rfl
  | cons c arcs ih => rw [List.map_cons, arcsWeight_cons, arcsWeight_cons, ih, arcWeight_move]

/-- The contribution of an arc depends only on the elements of the events along it. -/
theorem arcWeight_congr_lit {lit lit' : Event → A} {c : Arc}
    (h1 : ∀ ev ∈ c.2.2.1, lit ev = lit' ev) (h2 : ∀ ev ∈ c.2.2.2, lit ev = lit' ev)
    (l : ℕ → Bool × Fin n) : arcWeight ρ lit c l = arcWeight ρ lit' c l := by
  unfold arcWeight
  rw [wordOf_congr h1, wordOf_congr h2]

/-- A strand carrying `x` that prolongs an arc at its first end. -/
theorem sum_strandWeight_mul_arcEntry_left (X Y : Matrix (Fin n) (Fin n) k) (x : A)
    (s t : Bool × Fin n) :
    ∑ y, strandWeight ρ s y x * arcEntry X Y y t =
      arcEntry (X * ρ x) (ρ (HopfAlgebra.antipode k x) * Y) s t := by
  rcases s with ⟨ds, is⟩
  rcases t with ⟨dt, it⟩
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases ds <;> cases dt <;>
    simp [strandWeight, arcEntry, Matrix.mul_apply, mul_comm]

/-- A strand carrying `x` that prolongs an arc at its second end. -/
theorem sum_strandWeight_mul_arcEntry_right (X Y : Matrix (Fin n) (Fin n) k) (x : A)
    (s t : Bool × Fin n) :
    ∑ y, strandWeight ρ s y x * arcEntry X Y t y =
      arcEntry (ρ (HopfAlgebra.antipode k x) * X) (Y * ρ x) t s := by
  rcases s with ⟨ds, is⟩
  rcases t with ⟨dt, it⟩
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases ds <;> cases dt <;>
    simp [strandWeight, arcEntry, Matrix.mul_apply, mul_comm]

/-- Prolonging the arc that ends at the place `p` by a strand, entered by the event `evT` from
above and by the event `evB` from below. -/
def threadAt (p : ℕ) (evT evB : Event) : Arc → Arc :=
  Arc.thread (fun x => x) (fun x => if x = p then [evT] else [])
    (fun x => if x = p then [evB] else [])

/-- An arc without an end at the place `p` is not prolonged there. -/
theorem threadAt_of_ne {p : ℕ} {evT evB : Event} {c : Arc} (h1 : c.1 ≠ p) (h2 : c.2.1 ≠ p) :
    threadAt p evT evB c = c := by
  simp [threadAt, Arc.thread, h1, h2]

/-- Prolonging arcs at a place by a strand does not move their ends. -/
theorem arcEnds_map_threadAt (p : ℕ) (evT evB : Event) (arcs : List Arc) :
    arcEnds (arcs.map (threadAt p evT evB)) = arcEnds arcs := by
  unfold threadAt
  rw [arcEnds_map_thread]
  exact List.map_id _

/-- Summing the weight of a strand against the contribution of an arc that ends at the place
`p`, over the states of that place, gives the contribution of the arc prolonged by the strand,
when the element of the strand entered from above is the antipode of its element entered from
below. -/
theorem sum_strandWeight_mul_arcWeight (c : Arc) (hc : c.1 ≠ c.2.1) (p : ℕ)
    (hp : c.1 = p ∨ c.2.1 = p) (evT evB : Event)
    (hlit : lit evT = HopfAlgebra.antipode k (lit evB)) (l : ℕ → Bool × Fin n)
    (s : Bool × Fin n) :
    ∑ y, strandWeight ρ s y (lit evB) * arcWeight ρ lit c (Function.update l p y) =
      arcWeight ρ lit (threadAt p evT evB c) (Function.update l p s) := by
  rcases hp with rfl | rfl
  · have h1 : ∀ y, arcWeight ρ lit c (Function.update l c.1 y) =
        arcEntry (ρ (wordOf lit c.2.2.1)) (ρ (wordOf lit c.2.2.2)) y (l c.2.1) := by
      intro y
      simp [arcWeight, Function.update_of_ne (Ne.symm hc)]
    simp only [h1]
    rw [sum_strandWeight_mul_arcEntry_left]
    simp [arcWeight, threadAt, Arc.thread, wordOf_append, wordOf_cons, hlit, Ne.symm hc]
  · have h1 : ∀ y, arcWeight ρ lit c (Function.update l c.2.1 y) =
        arcEntry (ρ (wordOf lit c.2.2.1)) (ρ (wordOf lit c.2.2.2)) (l c.1) y := by
      intro y
      simp [arcWeight, Function.update_of_ne hc]
    simp only [h1]
    rw [sum_strandWeight_mul_arcEntry_right]
    simp [arcWeight, threadAt, Arc.thread, wordOf_append, wordOf_cons, hlit, hc]

/-- Prolonging, in a list of arcs, the arc that ends at the place `p` by a strand carrying the
element of the event `evB`. -/
theorem sum_strandWeight_mul_arcsWeight (arcs : List Arc) (hnd : (arcEnds arcs).Nodup) (p : ℕ)
    (hp : p ∈ arcEnds arcs) (evT evB : Event)
    (hlit : lit evT = HopfAlgebra.antipode k (lit evB)) (l : ℕ → Bool × Fin n)
    (s : Bool × Fin n) :
    ∑ y, strandWeight ρ s y (lit evB) * arcsWeight ρ lit arcs (Function.update l p y) =
      arcsWeight ρ lit (arcs.map (threadAt p evT evB)) (Function.update l p s) := by
  induction arcs with
  | nil => simp [arcEnds] at hp
  | cons c arcs ih =>
    rw [arcEnds_cons] at hnd hp
    have hc : c.1 ≠ c.2.1 := fun h => (List.nodup_cons.1 hnd).1 (by rw [h]; exact List.mem_cons_self)
    have hnd' : (arcEnds arcs).Nodup := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).2
    have hc1 : c.1 ∉ arcEnds arcs := fun h =>
      (List.nodup_cons.1 hnd).1 (List.mem_cons_of_mem _ h)
    have hc2 : c.2.1 ∉ arcEnds arcs := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1
    simp only [List.map_cons, arcsWeight_cons]
    by_cases hpc : c.1 = p ∨ c.2.1 = p
    · have hp' : p ∉ arcEnds arcs := by
        rcases hpc with rfl | rfl
        · exact hc1
        · exact hc2
      have h2 : ∀ y, arcsWeight ρ lit arcs (Function.update l p y) =
          arcsWeight ρ lit arcs (Function.update l p s) := fun y =>
        arcsWeight_congr ρ lit fun x hx => by
          have : x ≠ p := fun h => hp' (h ▸ hx)
          simp [Function.update_of_ne this]
      have h3 : arcs.map (threadAt p evT evB) = arcs := by
        rw [List.map_congr_left (g := id), List.map_id]
        intro d hd
        exact threadAt_of_ne (fun h => hp' (mem_arcEnds.2 ⟨d, hd, Or.inl h⟩))
          (fun h => hp' (mem_arcEnds.2 ⟨d, hd, Or.inr h⟩))
      simp only [h2, h3]
      rw [← sum_strandWeight_mul_arcWeight ρ lit c hc p hpc evT evB hlit l s, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by ring
    · have hpc1 : c.1 ≠ p := fun h => hpc (Or.inl h)
      have hpc2 : c.2.1 ≠ p := fun h => hpc (Or.inr h)
      have hp' : p ∈ arcEnds arcs := by
        rcases List.mem_cons.1 hp with h | h
        · exact absurd h.symm hpc1
        · rcases List.mem_cons.1 h with h | h
          · exact absurd h.symm hpc2
          · exact h
      have h2 : ∀ y, arcWeight ρ lit c (Function.update l p y) =
          arcWeight ρ lit c (Function.update l p s) := fun y =>
        arcWeight_congr ρ lit (by simp [Function.update_of_ne hpc1])
          (by simp [Function.update_of_ne hpc2])
      rw [threadAt_of_ne hpc1 hpc2, ← ih hnd' hp', Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [h2 y]; ring

/-- A minimum that closes an arc: the two directions give two traces. -/
theorem sum_min_loop (R : TensorProduct k A A) (κ : A) (X Y : Matrix (Fin n) (Fin n) k) :
    ∑ y₀, ∑ y₁, pieceWeight ρ R κ Elementary.min [] [y₀, y₁] * arcEntry X Y y₁ y₀ =
      Matrix.trace (ρ (HopfAlgebra.antipode k κ) * X) + Matrix.trace Y := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [pieceWeight, arcEntry, Matrix.trace, Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact add_comm _ _

/-- A minimum that joins two arcs. -/
theorem sum_min_merge (R : TensorProduct k A A) (κ : A) (X₁ Y₁ X₂ Y₂ : Matrix (Fin n) (Fin n) k)
    (sp tq : Bool × Fin n) :
    ∑ y₀, ∑ y₁, arcEntry X₁ Y₁ sp y₀ * pieceWeight ρ R κ Elementary.min [] [y₀, y₁] *
        arcEntry X₂ Y₂ y₁ tq =
      arcEntry (X₂ * ρ (HopfAlgebra.antipode k κ) * X₁) (Y₁ * Y₂) sp tq := by
  rcases sp with ⟨ds, is⟩
  rcases tq with ⟨dt, it⟩
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  cases ds <;> cases dt <;>
    simp [pieceWeight, arcEntry, Matrix.mul_apply, Finset.mul_sum, mul_comm, mul_left_comm]

/-- The weight of a maximum is the weight of the arc that it forms. -/
theorem pieceWeight_max_eq (R : TensorProduct k A A) (κ : A) (x₀ x₁ : Bool × Fin n) :
    pieceWeight ρ R κ Elementary.max [x₀, x₁] [] = arcEntry (ρ κ) 1 x₀ x₁ := by
  rcases x₀ with ⟨d₀, i₀⟩
  rcases x₁ with ⟨d₁, i₁⟩
  cases d₀ <;> cases d₁ <;> simp [pieceWeight, arcEntry, Matrix.one_apply]

end Hopf
