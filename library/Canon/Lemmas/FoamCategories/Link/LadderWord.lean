/-
The words of cups and caps lead from the object of the word of strands before them to the object
of the word after them.
-/
import Canon.FoamCategories.LadderPiece
import Mathlib.Tactic.Ring

/-!
# The effect of the words of cups and caps on labels

A letter `(σ, i, r)` of divided powers moves `r` units between the uprights `i` and `i + 1`,
leftwards for `σ = 1` and rightwards for `σ = -1`, and is undefined when a label would leave
`0, …, n`.  The words `FoamCat.cupWord` and `FoamCat.capWord` are defined on the objects of the
words of strands before them, at every stage that they fit, and end at the objects after them.

* `FoamCat.rungLabels`, `FoamCat.wordLabels`: the effect of a letter and of a word on labels.
* `FoamCat.wordLabels_leftwardWord`, `FoamCat.wordLabels_rightwardWord`: a label passes a run of
  labels.
* `FoamCat.wordLabels_cupWord`, `FoamCat.wordLabels_capWord`: the landing of cups and caps.
-/

namespace FoamCat

variable {n : ℕ}

/-- The effect of one letter on a sequence of labels: `E` moves `r` units from the upright
`i + 1` to the upright `i` and `F` the other way; `none` when a label would leave `0, …, n` or an
upright is missing. -/
def rungLabels (n : ℕ) (e : ℤˣ × ℕ × ℕ) (l : List ℕ) : Option (List ℕ) :=
  match l[e.2.1]?, l[e.2.1 + 1]? with
  | some a, some b =>
    if e.1 = 1 then
      if e.2.2 ≤ b ∧ a + e.2.2 ≤ n then
        some ((l.set e.2.1 (a + e.2.2)).set (e.2.1 + 1) (b - e.2.2))
      else none
    else if e.2.2 ≤ a ∧ b + e.2.2 ≤ n then
      some ((l.set e.2.1 (a - e.2.2)).set (e.2.1 + 1) (b + e.2.2))
    else none
  | _, _ => none

/-- The effect of a word on a sequence of labels; the last letter acts first. -/
def wordLabels (n : ℕ) (w : List (ℤˣ × ℕ × ℕ)) (l : List ℕ) : Option (List ℕ) :=
  w.foldr (fun e o => o.bind (rungLabels n e)) (some l)

/-- The empty word leaves the labels alone. -/
@[simp] theorem wordLabels_nil (l : List ℕ) : wordLabels n [] l = some l := rfl

/-- The first letter of a word acts last. -/
theorem wordLabels_cons (e : ℤˣ × ℕ × ℕ) (w : List (ℤˣ × ℕ × ℕ)) (l : List ℕ) :
    wordLabels n (e :: w) l = (wordLabels n w l).bind (rungLabels n e) := rfl

/-- A word made of two words acts by the second one first. -/
theorem wordLabels_append (v w : List (ℤˣ × ℕ × ℕ)) (l : List ℕ) :
    wordLabels n (v ++ w) l = (wordLabels n w l).bind (wordLabels n v) := by
  induction v with
  | nil => simp [show wordLabels n [] = some from rfl]
  | cons e v ih =>
    rw [List.cons_append, wordLabels_cons, ih, Option.bind_assoc]
    rfl

/-- `E` moves units leftwards inside a sequence. -/
theorem rungLabels_E (A B : List ℕ) (a b r : ℕ) (hr : r ≤ b) (ha : a + r ≤ n) :
    rungLabels n (1, A.length, r) (A ++ a :: b :: B) = some (A ++ (a + r) :: (b - r) :: B) := by
  simp [rungLabels, List.set_append_right, hr, ha]

/-- `F` moves units rightwards inside a sequence. -/
theorem rungLabels_F (A B : List ℕ) (a b r : ℕ) (hr : r ≤ a) (hb : b + r ≤ n) :
    rungLabels n (-1, A.length, r) (A ++ a :: b :: B) = some (A ++ (a - r) :: (b + r) :: B) := by
  simp [rungLabels, List.set_append_right, hr, hb,
    show ¬ (-1 : ℤˣ) = 1 by decide]

/-- The letter of a transposition exchanges two neighbouring labels. -/
theorem rungLabels_transposeLetter (A B : List ℕ) (v c : ℕ) (hv : v ≤ n) (hc : c ≤ n) :
    rungLabels n (transposeLetter A.length v c) (A ++ v :: c :: B) = some (A ++ c :: v :: B) := by
  unfold transposeLetter
  split
  · rw [rungLabels_F A B v c _ (by omega) (by omega)]
    congr <;> omega
  · rw [rungLabels_E A B v c _ (by omega) (by omega)]
    congr <;> omega

/-- A label passes a run of labels leftwards. -/
theorem wordLabels_leftwardWord (v : ℕ) (hv : v ≤ n) : ∀ (A cs B : List ℕ), (∀ c ∈ cs, c ≤ n) →
    wordLabels n (leftwardWord v A.length cs) (A ++ cs ++ v :: B) = some (A ++ v :: cs ++ B)
  | A, [], B, _ => by simp [leftwardWord]
  | A, c :: cs, B, h => by
    have ih := wordLabels_leftwardWord v hv (A ++ [c]) cs B fun d hd => h d (by simp [hd])
    have e : leftwardWord v A.length (c :: cs) =
        transposeLetter A.length c v :: leftwardWord v (A ++ [c]).length cs := by
      simp [leftwardWord, List.mapIdx_cons, add_comm, add_left_comm]
    rw [e, wordLabels_cons]
    simp only [List.append_assoc, List.cons_append, List.nil_append] at ih ⊢
    rw [ih, Option.bind_some, rungLabels_transposeLetter A _ c v (h c (by simp)) hv]

/-- A label passes a run of labels rightwards. -/
theorem wordLabels_rightwardWord (v : ℕ) (hv : v ≤ n) : ∀ (A cs B : List ℕ), (∀ c ∈ cs, c ≤ n) →
    wordLabels n (rightwardWord v A.length cs) (A ++ v :: cs ++ B) = some (A ++ cs ++ v :: B)
  | A, [], B, _ => by simp [rightwardWord]
  | A, c :: cs, B, h => by
    have ih := wordLabels_rightwardWord v hv (A ++ [c]) cs B fun d hd => h d (by simp [hd])
    have e : rightwardWord v A.length (c :: cs) =
        rightwardWord v (A ++ [c]).length cs ++ [transposeLetter A.length v c] := by
      simp [rightwardWord, List.mapIdx_cons, add_comm, add_left_comm]
    rw [e, wordLabels_append, wordLabels_cons, wordLabels_nil, Option.bind_some]
    simp only [List.append_assoc, List.cons_append, List.nil_append] at ih ⊢
    rw [rungLabels_transposeLetter A _ v c hv (h c (by simp)), Option.bind_some, ih]

/-- Every label of a strand is at most `n`. -/
theorem Strand.label_le (x : Strand n) : x.label ≤ n := by
  have := x.colour_lt
  unfold Strand.label
  split <;> omega

/-- The labels of strands followed by labels `n` are at most `n`. -/
theorem le_of_mem_labels_append (q : List (Strand n)) (j c : ℕ)
    (h : c ∈ q.map Strand.label ++ List.replicate j n) : c ≤ n := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
    exact x.label_le
  · exact (List.eq_of_mem_replicate h).le

/-- **A cup lands.**  At a stage that it fits, the word of a cup leads through labels in
`0, …, n` from the object of the strands `p ++ q` to that of `p ++ [x, x.reverse] ++ q`. -/
theorem wordLabels_cupWord (s : ℕ) (p : List (Strand n)) (x : Strand n) (q : List (Strand n))
    (hs : (p.length + q.length) / 2 < s) :
    wordLabels n (cupWord s p x q) (stageObject s (p ++ q)) =
      some (stageObject s (p ++ [x, x.reverse] ++ q)) := by
  obtain ⟨k, hk⟩ : ∃ k, s - (p.length + q.length) / 2 = k + 1 :=
    ⟨s - (p.length + q.length) / 2 - 1, by omega⟩
  set P := p.map Strand.label
  set Q := q.map Strand.label
  have hP : p.length = P.length := by simp [P]
  have start : stageObject s (p ++ q) =
      P ++ Q ++ n :: (List.replicate k n ++ (0 :: List.replicate k 0)) := by
    simp [stageObject, hk, P, Q, List.replicate_succ]
  have goal : stageObject s (p ++ [x, x.reverse] ++ q) =
      P ++ x.label :: x.reverse.label :: (Q ++ List.replicate k n ++ List.replicate k 0) := by
    have : s - (p.length + (q.length + 1 + 1)) / 2 = k := by omega
    simp [stageObject, this, P, Q]
  have h₁ : wordLabels n (leftwardWord n p.length Q)
      (P ++ Q ++ n :: (List.replicate k n ++ 0 :: List.replicate k 0)) =
      some (P ++ n :: Q ++ (List.replicate k n ++ 0 :: List.replicate k 0)) := by
    rw [hP]
    exact wordLabels_leftwardWord n le_rfl P Q _ fun c hc =>
      le_of_mem_labels_append q 0 c (by simpa [Q] using hc)
  have h₂ : wordLabels n (leftwardWord 0 (p.length + 1) (Q ++ List.replicate k n))
      (P ++ n :: Q ++ (List.replicate k n ++ 0 :: List.replicate k 0)) =
      some (P ++ n :: 0 :: (Q ++ List.replicate k n ++ List.replicate k 0)) := by
    have := wordLabels_leftwardWord 0 (Nat.zero_le n) (P ++ [n]) (Q ++ List.replicate k n)
      (List.replicate k 0) (le_of_mem_labels_append q k)
    simpa [hP] using this
  have h₃ : rungLabels n (-1, p.length, n - x.label)
      (P ++ n :: 0 :: (Q ++ List.replicate k n ++ List.replicate k 0)) =
      some (P ++ x.label :: x.reverse.label :: (Q ++ List.replicate k n ++ List.replicate k 0)) := by
    have := x.label_le
    have hr : x.reverse.label = n - x.label := by
      have := x.colour_lt
      cases hx : x.forward <;> simp [Strand.label, hx]
      omega
    rw [hP, rungLabels_F _ _ n 0 _ (Nat.sub_le _ _) (by omega), hr]
    congr <;> omega
  rw [cupWord, wordLabels_cons, wordLabels_append, start, h₁, Option.bind_some,
    show s - (p.length + q.length) / 2 - 1 = k by omega, h₂, Option.bind_some, h₃, goal]

/-- **A cap lands.**  At a stage that it fits, the word of a cap leads through labels in
`0, …, n` from the object of the strands `p ++ [x.reverse, x] ++ q` to that of `p ++ q`. -/
theorem wordLabels_capWord (s : ℕ) (p : List (Strand n)) (x : Strand n) (q : List (Strand n))
    (hs : (p.length + q.length) / 2 < s) :
    wordLabels n (capWord s p x q) (stageObject s (p ++ [x.reverse, x] ++ q)) =
      some (stageObject s (p ++ q)) := by
  obtain ⟨k, hk⟩ : ∃ k, s - (p.length + q.length) / 2 = k + 1 :=
    ⟨s - (p.length + q.length) / 2 - 1, by omega⟩
  set P := p.map Strand.label
  set Q := q.map Strand.label
  have hP : p.length = P.length := by simp [P]
  have start : stageObject s (p ++ [x.reverse, x] ++ q) =
      P ++ x.reverse.label :: x.label :: (Q ++ List.replicate k n ++ List.replicate k 0) := by
    have : s - (p.length + (q.length + 1 + 1)) / 2 = k := by omega
    simp [stageObject, this, P, Q]
  have goal : stageObject s (p ++ q) =
      P ++ Q ++ n :: (List.replicate k n ++ (0 :: List.replicate k 0)) := by
    simp [stageObject, hk, P, Q, List.replicate_succ]
  have h₁ : rungLabels n (1, p.length, x.label)
      (P ++ x.reverse.label :: x.label :: (Q ++ List.replicate k n ++ List.replicate k 0)) =
      some (P ++ n :: 0 :: (Q ++ List.replicate k n ++ List.replicate k 0)) := by
    have hr : x.reverse.label + x.label = n := by
      have := x.colour_lt
      cases hx : x.forward <;> simp [Strand.label, hx] <;> omega
    rw [hP, rungLabels_E _ _ _ _ _ le_rfl (by omega)]
    congr; omega
  have h₂ : wordLabels n (rightwardWord 0 (p.length + 1) (Q ++ List.replicate k n))
      (P ++ n :: 0 :: (Q ++ List.replicate k n ++ List.replicate k 0)) =
      some (P ++ n :: Q ++ (List.replicate k n ++ 0 :: List.replicate k 0)) := by
    have := wordLabels_rightwardWord 0 (Nat.zero_le n) (P ++ [n]) (Q ++ List.replicate k n)
      (List.replicate k 0) (le_of_mem_labels_append q k)
    simpa [hP] using this
  have h₃ : wordLabels n (rightwardWord n p.length Q)
      (P ++ n :: Q ++ (List.replicate k n ++ 0 :: List.replicate k 0)) =
      some (P ++ Q ++ n :: (List.replicate k n ++ 0 :: List.replicate k 0)) := by
    rw [hP]
    exact wordLabels_rightwardWord n le_rfl P Q _ fun c hc =>
      le_of_mem_labels_append q 0 c (by simpa [Q] using hc)
  rw [capWord, wordLabels_append, wordLabels_cons, wordLabels_nil, Option.bind_some, start, h₁,
    Option.bind_some, wordLabels_append, show s - (p.length + q.length) / 2 - 1 = k by omega, h₂,
    Option.bind_some, h₃, goal]

end FoamCat
