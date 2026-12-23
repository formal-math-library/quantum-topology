/-
A chord whose feet are neighbours is a factor of the class of a chord diagram on a circle.
-/
import Canon.Lemmas.ChordDiagram.Endpoints
import Canon.Lemmas.ChordDiagram.IsolateSum

/-!
# A chord whose feet are neighbours

Let one chord of a configuration on a circle have no other foot between its two feet.  Then the
class of the chord diagram of the configuration is the diagram `Θ` with one chord times the class of
the configuration without this chord.

## Main result

* `Kontsevich.NeighbouringFeet.of_ofEndpoints_of_neighbours`
-/

noncomputable section

open ChordDiagram

namespace Kontsevich.NeighbouringFeet

/-! ### Sorted lists and their filters -/

section Sorting

variable {α : Type*} (r : α → α → Prop) [DecidableRel r] [IsTrans α r]

/-- Leaving out members of a sorted list after an insertion. -/
theorem filter_orderedInsert (p : α → Bool) (a : α) {l : List α} (hl : l.Pairwise r) :
    (l.orderedInsert r a).filter p =
      if p a then (l.filter p).orderedInsert r a else l.filter p := by
  induction l with
  | nil => by_cases ha : p a <;> simp [ha]
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.pairwise_cons.1 hl
    by_cases hab : r a b
    · rw [List.orderedInsert_cons_of_le _ _ hab]
      by_cases ha : p a
      · rw [List.filter_cons_of_pos ha, if_pos ha]
        have h : ∀ c ∈ (b :: l).filter p, r a c := fun c hc => by
          rcases List.mem_cons.1 (List.mem_filter.1 hc).1 with rfl | hc
          · exact hab
          · exact trans_of r hab (hb c hc)
        cases hf : (b :: l).filter p with
        | nil => rfl
        | cons c l' =>
          rw [List.orderedInsert_cons_of_le]
          exact h c (by rw [hf]; exact List.mem_cons_self)
      · rw [List.filter_cons_of_neg ha, if_neg ha]
    · rw [List.orderedInsert_of_not_le _ _ hab]
      by_cases hb' : p b
      · rw [List.filter_cons_of_pos hb', List.filter_cons_of_pos hb', ih hl]
        split_ifs
        · rw [List.orderedInsert_of_not_le _ _ hab]
        · rfl
      · rw [List.filter_cons_of_neg hb', List.filter_cons_of_neg hb', ih hl]

/-- Leaving out members of a list before or after sorting it gives the same list. -/
theorem filter_insertionSort [Std.Total r] (p : α → Bool) (l : List α) :
    (l.insertionSort r).filter p = (l.filter p).insertionSort r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.insertionSort_cons, filter_orderedInsert r p a (List.pairwise_insertionSort r l), ih]
    by_cases ha : p a
    · rw [if_pos ha, List.filter_cons_of_pos ha, List.insertionSort_cons]
    · rw [if_neg ha, List.filter_cons_of_neg ha]

end Sorting

variable {m : ℕ}

/-- The numbers up to `m` other than `j`, in increasing order. -/
theorem filter_ne_finRange (j : Fin (m + 1)) :
    (List.finRange (m + 1)).filter (fun i => decide (i ≠ j)) =
      (List.finRange m).map j.succAbove := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·))
    ((List.pairwise_lt_finRange _).filter _) ?_ fun i => ?_
  · rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange m).imp fun h => j.strictMono_succAbove h
  · rw [List.mem_filter, List.mem_map, decide_eq_true_eq]
    constructor
    · rintro ⟨-, h⟩
      obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq h
      exact ⟨i', List.mem_finRange i', rfl⟩
    · rintro ⟨i', -, rfl⟩
      exact ⟨List.mem_finRange _, Fin.succAbove_ne j i'⟩

/-- The feet of the chords other than `j`. -/
theorem filter_ne_allFeet (j : Fin (m + 1)) :
    ((List.finRange (m + 1)).flatMap fun i => [(i, false), (i, true)]).filter
        (fun x => decide (x.1 ≠ j)) =
      ((List.finRange m).flatMap fun i => [(i, false), (i, true)]).map
        fun x => (j.succAbove x.1, x.2) := by
  have h1 : ∀ l : List (Fin (m + 1)),
      (l.flatMap fun i => [(i, false), (i, true)]).filter (fun x => decide (x.1 ≠ j)) =
        (l.filter fun i => decide (i ≠ j)).flatMap fun i => [(i, false), (i, true)] := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, List.filter_append, ih]
      by_cases ha : a = j <;> simp [ha]
  rw [h1, filter_ne_finRange, List.flatMap_map, List.map_flatMap]
  rfl

/-- The code of a configuration of chords without the letter of one chord is the code of the
configuration without this chord, with the names of the other chords kept. -/
theorem filter_ne_endpointWords (e : Fin (m + 1) → Bool → Fin 1 × ℝ) (j : Fin (m + 1))
    (c : Fin 1) :
    (endpointWords e c).filter (fun a => decide (a ≠ (j : ℕ))) =
      (endpointWords (fun i => e (j.succAbove i)) c).map
        fun a => if a < (j : ℕ) then a else a + 1 := by
  let r : Fin (m + 1) × Bool → Fin (m + 1) × Bool → Prop := fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2
  have : IsTrans _ r := ⟨fun _ _ _ h h' => le_trans h h'⟩
  have : Std.Total r := ⟨fun x y => le_total (e x.1 x.2).2 (e y.1 y.2).2⟩
  have hc : ∀ x : Fin (m + 1) × Bool, (e x.1 x.2).1 = c := fun x => Subsingleton.elim _ _
  have hc' : ∀ x : Fin m × Bool, (e (j.succAbove x.1) x.2).1 = c := fun x => Subsingleton.elim _ _
  unfold endpointWords
  simp only [hc, hc', decide_true, List.filter_true]
  rw [List.filter_map]
  have h1 : (fun a : ℕ => decide (a ≠ (j : ℕ))) ∘ (fun x : Fin (m + 1) × Bool => (x.1 : ℕ)) =
      fun x => decide (x.1 ≠ j) := by
    funext x
    simp [Fin.ext_iff]
  rw [h1]
  refine (congrArg (List.map fun x : Fin (m + 1) × Bool => (x.1 : ℕ))
    (filter_insertionSort r (fun x => decide (x.1 ≠ j)) _)).trans ?_
  rw [filter_ne_allFeet, ← List.map_insertionSort (r := fun x y : Fin m × Bool =>
    (e (j.succAbove x.1) x.2).2 ≤ (e (j.succAbove y.1) y.2).2) r
    (fun x => (j.succAbove x.1, x.2)) _ fun _ _ _ _ => Iff.rfl, List.map_map, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

/-- In the code of a configuration on a circle the letter of a chord without other feet between its
two feet is repeated at once. -/
theorem exists_endpointWords_eq_of_neighbours (e : Fin m → Bool → Fin 1 × ℝ) (j : Fin m)
    (h : ∀ i, i ≠ j → ∀ b s s', ¬((e j s).2 ≤ (e i b).2 ∧ (e i b).2 ≤ (e j s').2)) :
    ∃ P Q, endpointWords e 0 = P ++ (j : ℕ) :: (j : ℕ) :: Q ∧ (j : ℕ) ∉ P ∧ (j : ℕ) ∉ Q := by
  have hc : ∀ x : Fin m × Bool, (e x.1 x.2).1 = 0 := fun x => Subsingleton.elim _ _
  have hcount : (endpointWords e 0).count (j : ℕ) = 2 := by
    have hw := count_endpointWords e 0 j
    simp only [hc, decide_true, List.filter_true] at hw
    rw [hw, countP_allEndpoints, if_pos j.isLt]
  obtain ⟨P, R, Q, hW, hP, hR, hQ⟩ := exists_eq_append_cons_append_cons hcount
  suffices hR0 : R = [] by
    subst hR0
    exact ⟨P, Q, hW, hP, hQ⟩
  -- the letters between the two are those of feet between the two feet
  have : Std.Total fun x y : Fin m × Bool => (e x.1 x.2).2 ≤ (e y.1 y.2).2 :=
    ⟨fun x y => le_total _ _⟩
  have : IsTrans (Fin m × Bool) fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2 :=
    ⟨fun _ _ _ h h' => le_trans h h'⟩
  unfold endpointWords at hW
  obtain ⟨S₁, T, hS, -, hT⟩ := List.map_eq_append_iff.1 hW
  obtain ⟨x, T', rfl, hx, hT'⟩ := List.map_eq_cons_iff.1 hT
  obtain ⟨S₂, U, rfl, hS₂, hU⟩ := List.map_eq_append_iff.1 hT'
  obtain ⟨y, U', rfl, hy, -⟩ := List.map_eq_cons_iff.1 hU
  have hsort := List.pairwise_insertionSort (fun x y : Fin m × Bool =>
    (e x.1 x.2).2 ≤ (e y.1 y.2).2) (((List.finRange m).flatMap fun j =>
      [(j, false), (j, true)]).filter fun x => (e x.1 x.2).1 = 0)
  rw [hS] at hsort
  have h1 := List.pairwise_cons.1 (List.pairwise_append.1 hsort).2.1
  have h2 := List.pairwise_append.1 h1.2
  rw [← hS₂, List.map_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
  intro z hz
  have hzj : z.1 ≠ j := fun hzj => hR (by
    rw [← hS₂, ← hzj]
    exact List.mem_map_of_mem hz)
  refine h z.1 hzj z.2 x.2 y.2 ⟨?_, ?_⟩
  · have h3 := h1.1 z (List.mem_append_left _ hz)
    rwa [Fin.ext hx] at h3
  · have h3 := h2.2.2 z hz y List.mem_cons_self
    rwa [Fin.ext hy] at h3

/-- **A chord whose feet are neighbours.** The class of a configuration on a circle in which no
other foot lies between the two feet of the chord `j` is the diagram `Θ` with one chord times the
class of the configuration without this chord. -/
theorem of_ofEndpoints_of_neighbours (R : Type*) [CommRing R] (e : Fin (m + 1) → Bool → Fin 1 × ℝ)
    (j : Fin (m + 1))
    (h : ∀ i, i ≠ j → ∀ b s s', ¬((e j s).2 ≤ (e i b).2 ∧ (e i b).2 ≤ (e j s').2)) :
    Space.of R (ofEndpoints e) = Space.of R (OnCircles.mk ![[0, 0]] (by decide)) *
      Space.of R (ofEndpoints fun i => e (j.succAbove i)) := by
  obtain ⟨P, Q, hW, hP, hQ⟩ := exists_endpointWords_eq_of_neighbours e j h
  have hfilter : (endpointWords e 0).filter (fun a => decide (a ≠ (j : ℕ))) = P ++ Q := by
    have h1 : ∀ {l : List ℕ}, (j : ℕ) ∉ l → l.filter (fun a => decide (a ≠ (j : ℕ))) = l :=
      fun hl => filter_ne_of_notMem hl
    rw [hW, List.filter_append, List.filter_cons_of_neg (by simp),
      List.filter_cons_of_neg (by simp), h1 hP, h1 hQ]
  have hcode : IsCode fun _ : Fin 1 => P ++ Q := by
    have h1 := (isCode_endpointWords e).filterWords fun a => decide (a ≠ (j : ℕ))
    refine (congrArg IsCode (funext fun c => ?_)).mp h1
    rw [Subsingleton.elim c 0]
    exact hfilter
  have hrest : Space.of R (ofEndpoints fun i => e (j.succAbove i)) =
      Space.ofWords R fun _ => P ++ Q := by
    unfold ofEndpoints
    rw [← Space.ofWords_of_isCode R (isCode_endpointWords _),
      ← Space.ofWords_map R (endpointWords fun i => e (j.succAbove i))
        (fun a => if a < (j : ℕ) then a else a + 1)
        fun a _ b _ hab => by split_ifs at hab <;> omega]
    congr 1
    funext c
    rw [← filter_ne_endpointWords, Subsingleton.elim c 0, hfilter]
  rw [hrest, Space.mul_eq_connectedSum, Space.connectedSum_theta_ofWords R (a := (j : ℕ)) _ hcode 0
    P Q rfl]
  · unfold ofEndpoints
    rw [← Space.ofWords_of_isCode R (isCode_endpointWords e)]
    congr 1
    funext c
    rw [Subsingleton.elim c 0, Function.update_self, hW]
  · rw [flat_fin_one, List.mem_append]
    exact fun h => h.elim hP hQ

end Kontsevich.NeighbouringFeet

end
