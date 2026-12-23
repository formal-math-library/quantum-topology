/-
Removing a chord from the chord diagram of a configuration of chords.
-/
import Canon.ChordDiagram.Endpoints
import Canon.Lemmas.Kontsevich.Pushoff.LeaveOut

/-!
# Removing a chord from a configuration of chords

The removal of a chord takes the chord diagram of `m + 1` chords with given end points to the sum of
the diagrams of the configurations in which one chord is left out.

## Main results

* `Kontsevich.Pushoff.filter_insertionSort`: leaving out elements commutes with sorting.
* `Kontsevich.Pushoff.leaveOut_one_ofEndpoints`: the removal of a chord.
-/

open ChordDiagram Finset

noncomputable section

namespace Kontsevich

namespace Pushoff

section Sorting

variable {α : Type*} (r : α → α → Prop) [DecidableRel r]

/-- An element that comes before all elements of a list is inserted at its head. -/
theorem orderedInsert_eq_cons {a : α} {l : List α} (h : ∀ b ∈ l, r a b) :
    l.orderedInsert r a = a :: l := by
  cases l with
  | nil => rfl
  | cons b l => rw [List.orderedInsert, if_pos (h b List.mem_cons_self)]

/-- Leaving out elements of a sorted list commutes with the insertion of an element. -/
theorem filter_orderedInsert [IsTrans α r] (p : α → Bool) (a : α) {l : List α}
    (hl : l.Pairwise r) : (l.orderedInsert r a).filter p =
      if p a then (l.filter p).orderedInsert r a else l.filter p := by
  induction l with
  | nil => cases h : p a <;> simp [h]
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.pairwise_cons.1 hl
    by_cases hab : r a b
    · have h1 : ∀ x ∈ (b :: l).filter p, r a x := by
        intro x hx
        rcases List.mem_cons.1 (List.mem_of_mem_filter hx) with rfl | hx
        · exact hab
        · exact _root_.trans hab (hb x hx)
      rw [orderedInsert_eq_cons r h1, List.orderedInsert, if_pos hab]
      cases h : p a <;> simp [h]
    · rw [List.orderedInsert, if_neg hab, List.filter_cons, ih hl, List.filter_cons]
      cases hp : p b <;> cases h : p a <;> simp [hab]

/-- **Leaving out elements of a list commutes with sorting.** -/
theorem filter_insertionSort [IsTrans α r] [Std.Total r] (p : α → Bool) (l : List α) :
    (l.insertionSort r).filter p = (l.filter p).insertionSort r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.insertionSort_cons, filter_orderedInsert r p a (List.pairwise_insertionSort r l), ih,
      List.filter_cons]
    cases p a <;> simp

end Sorting

variable {m k : ℕ}

/-- The feet of all chords but the chord `i`, in the list of all feet. -/
theorem filter_ne_allFeet (i : Fin (m + 1)) :
    ((List.finRange (m + 1)).flatMap fun j => [(j, false), (j, true)]).filter
        (fun x : Fin (m + 1) × Bool => decide (x.1 ≠ i)) =
      ((List.finRange m).flatMap fun j => [(j, false), (j, true)]).map
        fun x => (i.succAbove x.1, x.2) := by
  have h : (List.finRange (m + 1)).filter (fun j : Fin (m + 1) => decide (j ≠ i)) =
      (List.finRange m).map i.succAbove := by
    refine List.Pairwise.eq_of_mem_iff (r := fun a b : Fin (m + 1) => a < b)
      ((List.sortedLT_finRange _).pairwise.filter _)
      (List.pairwise_map.2 ((List.sortedLT_finRange m).pairwise.imp fun hab =>
        Fin.succAbove_lt_succAbove_iff.2 hab)) fun a => ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map,
      Fin.exists_succAbove_eq_iff]
  have h1 : ∀ l : List (Fin (m + 1)), (l.flatMap fun j => [(j, false), (j, true)]).filter
      (fun x : Fin (m + 1) × Bool => decide (x.1 ≠ i)) =
      (l.filter fun j : Fin (m + 1) => decide (j ≠ i)).flatMap
        fun j => [(j, false), (j, true)] := by
    intro l
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.flatMap_cons, List.filter_append, ih]
      by_cases hj : j = i <;> simp [hj]
  rw [h1, h, List.flatMap_map, List.map_flatMap]
  rfl

/-- The name among `m + 1` chords of a chord other than the chord `i`. -/
theorem val_succAbove (i : Fin (m + 1)) (j : Fin m) :
    (i.succAbove j : ℕ) = if (j : ℕ) < i then (j : ℕ) else j + 1 := by
  unfold Fin.succAbove
  by_cases h : (j : ℕ) < i
  · rw [if_pos h, if_pos (Fin.lt_def.2 h), Fin.val_castSucc]
  · rw [if_neg h, if_neg fun h' => h (Fin.lt_def.1 h'), Fin.val_succ]

/-- The Gauss code of a configuration of chords without the chord `i`. -/
theorem filter_ne_endpointWords (e : Fin (m + 1) → Bool → Fin k × ℝ) (i : Fin (m + 1))
    (c : Fin k) : (endpointWords e c).filter (fun a : ℕ => decide (a ≠ (i : ℕ))) =
      (endpointWords (fun j => e (i.succAbove j)) c).map
        fun a : ℕ => if a < (i : ℕ) then a else a + 1 := by
  have htrans : IsTrans (Fin (m + 1) × Bool) fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2 :=
    ⟨fun _ _ _ => le_trans⟩
  have htotal : Std.Total fun x y : Fin (m + 1) × Bool => (e x.1 x.2).2 ≤ (e y.1 y.2).2 :=
    ⟨fun _ _ => le_total _ _⟩
  unfold endpointWords
  rw [List.filter_map, filter_insertionSort, List.filter_comm]
  have h1 : ((fun a : ℕ => decide (a ≠ (i : ℕ))) ∘ fun x : Fin (m + 1) × Bool => (x.1 : ℕ)) =
      fun x => decide (x.1 ≠ i) := by
    funext x
    simp [Fin.ext_iff]
  rw [h1, filter_ne_allFeet, List.filter_map, ← List.map_insertionSort
    (fun x y : Fin m × Bool => (e (i.succAbove x.1) x.2).2 ≤ (e (i.succAbove y.1) y.2).2)
    (fun x y : Fin (m + 1) × Bool => (e x.1 x.2).2 ≤ (e y.1 y.2).2)
    (fun x : Fin m × Bool => (i.succAbove x.1, x.2)) _ fun _ _ _ _ => Iff.rfl,
    List.map_map, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  exact val_succAbove i x.1

/-- The letters of the Gauss code of a configuration of chords on a circle. -/
theorem toFinset_endpointWords (e : Fin m → Bool → Fin 1 × ℝ) :
    (endpointWords e 0).toFinset = univ.map ⟨fun i : Fin m => (i : ℕ), Fin.val_injective⟩ := by
  ext a
  have h : (endpointWords e 0).count a = if a < m then 2 else 0 := by
    have h1 := sum_countP_filter_eq ((List.finRange m).flatMap fun j => [(j, false), (j, true)])
      (fun x : Fin m × Bool => (e x.1 x.2).1) fun x => decide ((x.1 : ℕ) = a)
    rw [Fin.sum_univ_one, countP_allEndpoints] at h1
    rw [count_endpointWords]
    exact h1
  rw [List.mem_toFinset, ← List.count_pos_iff, h, mem_map]
  constructor
  · intro ha
    by_cases h1 : a < m
    · exact ⟨⟨a, h1⟩, mem_univ _, rfl⟩
    · rw [if_neg h1] at ha
      exact absurd ha (lt_irrefl 0)
  · rintro ⟨i, -, rfl⟩
    exact lt_of_lt_of_eq two_pos (if_pos i.2).symm

/-- **Leaving out a chord of a configuration of chords.** -/
theorem leaveOut_one_ofEndpoints (e : Fin (m + 1) → Bool → Fin 1 × ℝ) :
    leaveOut 1 (Space.of ℂ (ofEndpoints e)) =
      ∑ i : Fin (m + 1), Space.of ℂ (ofEndpoints fun j => e (i.succAbove j)) := by
  rw [show ofEndpoints e = OnCircles.mk (endpointWords e) (isCode_endpointWords e) from rfl,
    ← Space.ofWords_of_isCode ℂ, leaveOut_ofWords 1 (isCode_endpointWords e), powersetCard_one,
    sum_map, toFinset_endpointWords, sum_map]
  refine sum_congr rfl fun i _ => ?_
  have hinj : Function.Injective fun a : ℕ => if a < (i : ℕ) then a else a + 1 := by
    intro a b hab
    simp only at hab
    split_ifs at hab <;> omega
  rw [show ofEndpoints (fun j => e (i.succAbove j)) =
      OnCircles.mk (endpointWords fun j => e (i.succAbove j)) (isCode_endpointWords _) from rfl,
    ← Space.ofWords_of_isCode ℂ, ← Space.ofWords_map ℂ (endpointWords fun j => e (i.succAbove j))
      (fun a : ℕ => if a < (i : ℕ) then a else a + 1) fun a _ b _ h => hinj h]
  refine congrArg _ (funext fun c => ?_)
  rw [← filter_ne_endpointWords]
  simp

end Pushoff

end Kontsevich

end
