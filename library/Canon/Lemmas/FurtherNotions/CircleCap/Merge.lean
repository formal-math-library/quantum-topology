/-
Merging two discs of a cell across an edge.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Pull

/-!
# Merging two discs across an edge

`merge d r q f` takes out the edge between the slots `r` and `q` and the discs with these slots,
puts back one disc with the other slots of both and applies `f`.

## Main definitions

* `FurtherNotions.CircleCap.merge`: merging two discs.

## Main results

* `FurtherNotions.CircleCap.isKoszul_merge`: merging keeps the signs of changes of representative.
* `FurtherNotions.CircleCap.merge_eq`: its value when the edge and the discs are in front.
-/

universe u

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem FurtherTheory.Costello List

variable {L : Type u} {α β : OpenClosedBoundary L} {Q : Type*} [AddCommGroup Q] {d : ℤ} {n : ℕ}

/-- The value of `G` on the rest of a word that starts with the slot `a`, and `0` for other
words. -/
def after (a : ℕ) (G : List (ℕ × Option L) → Q) : List (ℕ × Option L) → Q
  | [] => 0
  | z :: w => if z.1 = a then G w else 0

/-- A function of a disc read from one of its slots. -/
theorem onDisc_after_cons {a : ℕ} {la : Option L} {w : List (ℕ × Option L)}
    (hn : (((a, la) :: w).map Prod.fst).Nodup) (G : List (ℕ × Option L) → CellList α β → Q)
    (l : CellList α β) :
    onDisc (fun w l => after a (fun A => G A l) w) (disc ((a, la) :: w)) l = G w l := by
  rw [onDisc, Finset.sum_eq_single_of_mem 0 (by simp) fun i hi h0 => ?_]
  · simp [after]
  · rw [Finset.mem_range] at hi
    have h₁ : (((a, la) :: w).rotate i).head? = ((a, la) :: w)[i]? := head?_rotate hi
    rcases hr : ((a, la) :: w).rotate i with _ | ⟨z, v⟩
    · simp [after]
    · rw [hr, head?_cons, getElem?_eq_getElem hi, Option.some.injEq] at h₁
      rw [after, if_neg, smul_zero]
      rintro rfl
      have h₂ := hn.getElem_inj_iff (i := i) (j := 0) (hi := by simpa using hi) (hj := by simp)
      simp only [getElem_map, ← h₁] at h₂
      exact h0 (h₂.1 (by simp))

/-- A disc without the slot has the value zero. -/
theorem onDisc_after_eq_zero {a : ℕ} {x : Item α β} (h : a ∉ x.word.map Prod.fst)
    (G : List (ℕ × Option L) → CellList α β → Q) (l : CellList α β) :
    onDisc (fun w l => after a (fun A => G A l) w) x l = 0 := by
  cases x with
  | disc w =>
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases hr : w.rotate i with _ | ⟨z, v⟩
    · simp [after]
    · have hz : z ∈ w := mem_rotate.1 (hr ▸ mem_cons_self)
      have hz' : z.1 ≠ a := fun e => h (e ▸ mem_map_of_mem hz)
      simp [after, hz']
  | _ => rfl

/-- Merge the discs with the slots `r` and `q` across the edge between these. -/
def merge (d : ℤ) (r q : ℕ) (f : CellList α β → Q) : CellList α β → Q :=
  pull d (onEdge d fun a b => if a = r ∧ b = q then
    pull d (onDisc fun w l => after r (fun A =>
      pull d (onDisc fun w' l' => after q (fun B => f (disc (A ++ B) :: l')) w') l) w)
    else fun _ => 0)

/-- Reading a word from a slot keeps the signs. -/
theorem isKoszul_after (a : ℕ) {G : List (ℕ × Option L) → CellList α β → Q}
    (hG : ∀ w, IsKoszul d n (G w)) (w : List (ℕ × Option L)) :
    IsKoszul d n fun l => after a (fun A => G A l) w := by
  match w with
  | [] => exact isKoszul_zero
  | z :: w =>
    by_cases h : z.1 = a
    · simpa only [after, if_pos h] using hG w
    · simpa only [after, if_neg h] using isKoszul_zero

/-- **Merging keeps the signs** of changes of representative. -/
theorem isKoszul_merge (r q : ℕ) {f : CellList α β → Q} (hf : IsKoszul d (n + 1) f) :
    IsKoszul d (n + 3) (merge d r q f) := by
  refine (isKoszulPair_onEdge fun a b => ?_).pull
  by_cases h : a = r ∧ b = q
  · rw [if_pos h]
    exact (isKoszulPair_onDisc (isKoszul_after r fun A =>
      (isKoszulPair_onDisc (isKoszul_after q fun B => hf.cons _)).pull)).pull
  · rw [if_neg h]
    exact isKoszul_zero

/-- **The value of a merge** if the edge and the two discs are in front. -/
theorem merge_eq {r q : ℕ} {lr lq : Option L} {A B : List (ℕ × Option L)} {R : CellList α β}
    (hs : (CellList.slots (disc ((r, lr) :: A) :: disc ((q, lq) :: B) :: R)).Nodup)
    (he : (edge r q :: R).flatMap ends |>.Nodup) (f : CellList α β → Q) :
    merge d r q f (edge r q :: disc ((r, lr) :: A) :: disc ((q, lq) :: B) :: R) =
      f (disc (A ++ B) :: R) := by
  simp only [CellList.slots, flatMap_cons, word, map_append, map_cons, cons_append, nodup_cons,
    mem_append, mem_cons, not_or, nodup_append] at hs
  simp only [flatMap_cons, ends, cons_append, nil_append, nodup_cons, mem_cons, not_or] at he
  have h₁ {x : Item α β} (hx : x ∈ R) {a : ℕ} (ha : a ∉ (R.flatMap word).map Prod.fst) :
      a ∉ x.word.map Prod.fst := fun h => ha (by
    obtain ⟨z, hz, rfl⟩ := mem_map.1 h
    exact mem_map_of_mem (mem_flatMap.2 ⟨x, hx, hz⟩))
  rw [merge, pull_cons_eq, onEdge, if_pos ⟨rfl, rfl⟩, if_neg fun h => he.1.1 h.1.symm, smul_zero,
    add_zero, pull_cons_eq, onDisc_after_cons, pull_cons_eq, onDisc_after_cons]
  · simp [hs.2.2.1.1.1, hs.2.2.1.2.1]
  · exact fun y hy l' => onDisc_after_eq_zero (h₁ hy hs.2.2.1.1.2) _ _
  · simp [hs.1.1, hs.2.1]
  · intro y hy l'
    refine onDisc_after_eq_zero (a := r) ?_
      (fun A l => pull d (onDisc fun w' l' => after q (fun B => f (disc (A ++ B) :: l')) w') l) l'
    rcases mem_cons.1 hy with rfl | hy
    · simpa [word] using ⟨hs.1.2.1, by simpa using hs.1.2.2.1⟩
    · exact h₁ hy hs.1.2.2.2
  · intro y hy l'
    cases y with
    | edge a b =>
      have hy : edge a b ∈ R := by simpa using hy
      have ha : r ≠ a ∧ r ≠ b := by
        constructor <;> rintro rfl <;> exact he.1.2 (mem_flatMap.2 ⟨_, hy, by simp [ends]⟩)
      simp [onEdge, ha.1.symm, ha.2.symm]
    | _ => rfl

/-- Taking out an item after renaming the slots. -/
theorem pull_rename (σ : Equiv.Perm ℕ) (l : CellList α β) :
    ∀ F : Item α β → CellList α β → Q, pull d F (l.map (mapSlots σ)) =
      pull d (fun x l' => F (x.mapSlots σ) (l'.map (mapSlots σ))) l := by
  induction l with
  | nil => intro F; rfl
  | cons x l ih =>
    intro F
    simp only [map_cons, pull, ih, degree_mapSlots]

/-- A function of a disc after renaming the slots. -/
theorem onDisc_rename (σ : Equiv.Perm ℕ) (T : List (ℕ × Option L) → CellList α β → Q)
    (x : Item α β) (l : CellList α β) :
    onDisc T (x.mapSlots σ) l = onDisc (fun w l => T (w.map (Prod.map σ id)) l) x l := by
  cases x with
  | disc w => simp [onDisc, mapSlots, map_rotate]
  | _ => rfl

/-- Merging after renaming the slots. -/
theorem merge_rename (σ : Equiv.Perm ℕ) (r q : ℕ) (f : CellList α β → Q) (l : CellList α β) :
    merge d (σ r) (σ q) f (l.map (mapSlots σ)) =
      merge d r q (fun l => f (l.map (mapSlots σ))) l := by
  have h (a : ℕ) (G : List (ℕ × Option L) → Q) (w : List (ℕ × Option L)) :
      after (σ a) G (w.map (Prod.map σ id)) = after a (fun A => G (A.map (Prod.map σ id))) w := by
    cases w with
    | nil => rfl
    | cons z w => simp [after]
  have h' (a b : ℕ) : (σ a = σ r ∧ σ b = σ q) ↔ a = r ∧ b = q := by simp
  rw [merge, merge, pull_rename]
  refine pull_congr fun x l' _ => ?_
  cases x with
  | edge a b =>
    simp only [onEdge, mapSlots, h']
    have e : pull d (onDisc fun w l => after (σ r) (fun A => pull d (onDisc fun w' l' =>
          after (σ q) (fun B => f (disc (A ++ B) :: l')) w') l) w) (l'.map (mapSlots σ)) =
        pull d (onDisc fun w l => after r (fun A => pull d (onDisc fun w' l' =>
          after q (fun B => f ((disc (A ++ B) :: l').map (mapSlots σ))) w') l) w) l' := by
      rw [pull_rename]
      refine pull_congr fun x l' _ => ?_
      rw [onDisc_rename]
      cases x with
      | disc w =>
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only
        rw [h]
        congr 2
        funext A
        rw [pull_rename]
        refine pull_congr fun x l' _ => ?_
        rw [onDisc_rename]
        cases x with
        | disc w =>
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only
          rw [h]
          simp [mapSlots]
        | _ => rfl
      | _ => rfl
    congr 1
    · split_ifs
      · exact e
      · rfl
    · split_ifs
      · rw [e]
      · rfl
  | _ => rfl

end FurtherNotions.CircleCap
