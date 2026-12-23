/-
Two cups or caps side by side are met in either order.
-/
import Canon.FoamCategories.FoamComplex
import Canon.Lemmas.FoamCategories.Invariance.FoamationKilled
import Canon.Lemmas.FoamCategories.Invariance.Passages
import Canon.Lemmas.FoamCategories.Invariance.SingleTerms
import Canon.Lemmas.FoamCategories.Invariance.TurnExchange

/-!
# The interchange of two turns

* `FoamCat.passageWord_cupTail`, `FoamCat.passageWord_capTail`: a cup or a cap without its rung
  is a passage word.
* `FoamCat.nonempty_pathComplex_of_wordsIso`: two pairs of layers with one term each whose words
  are isomorphic have the same complex.
* `FoamCat.nonempty_pathComplex_turns`: two cups or caps side by side are met in either order.
-/

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory Limits KacMoody HomologicalComplex Diagram.Layered

namespace FoamCat

section Labels

variable {n : ℕ}

/-- The passage of a cup: a pair `n`, `0` comes from the end to the place `A.length`. -/
theorem passageWord_cupTail (A cs : List ℕ) (j : ℕ) :
    PassageWord n (leftwardWord 0 (A.length + 1) (cs ++ List.replicate j n) ++
        leftwardWord n A.length cs)
      (A ++ cs ++ List.replicate (j + 1) n ++ List.replicate (j + 1) 0)
      (A ++ n :: 0 :: cs ++ List.replicate j n ++ List.replicate j 0) := by
  have h₁ := PassageWord.leftward (n := n) (.inr rfl) A cs
    (List.replicate j n ++ 0 :: List.replicate j 0)
  have h₂ := PassageWord.leftward (n := n) (.inl rfl) (A ++ [n]) (cs ++ List.replicate j n)
    (List.replicate j 0)
  simpa [List.replicate_succ] using (by simpa [List.replicate_succ] using h₁ :
    PassageWord n _ (A ++ cs ++ List.replicate (j + 1) n ++ List.replicate (j + 1) 0)
      (A ++ n :: cs ++ List.replicate j n ++ 0 :: List.replicate j 0)).append (by simpa using h₂)

/-- The passage of a cap: a pair `n`, `0` at the place `A.length` goes back to the end. -/
theorem passageWord_capTail (A cs : List ℕ) (j : ℕ) :
    PassageWord n (rightwardWord n A.length cs ++
        rightwardWord 0 (A.length + 1) (cs ++ List.replicate j n))
      (A ++ n :: 0 :: cs ++ List.replicate j n ++ List.replicate j 0)
      (A ++ cs ++ List.replicate (j + 1) n ++ List.replicate (j + 1) 0) := by
  have h₁ := PassageWord.rightward (n := n) (.inl rfl) (A ++ [n]) (cs ++ List.replicate j n)
    (List.replicate j 0)
  have h₂ := PassageWord.rightward (n := n) (.inr rfl) A cs
    (List.replicate j n ++ 0 :: List.replicate j 0)
  simpa [List.replicate_succ] using (by simpa using h₁ :
    PassageWord n _ (A ++ n :: 0 :: cs ++ List.replicate j n ++ List.replicate j 0)
      (A ++ n :: cs ++ List.replicate j n ++ 0 :: List.replicate j 0)).append
        (by simpa [List.replicate_succ] using h₂)

/-- The letters of the passage of a cup stand from its place on. -/
theorem le_of_mem_cupTail {i : ℕ} {cs cs' : List ℕ} {e : ℤˣ × ℕ × ℕ}
    (h : e ∈ leftwardWord 0 (i + 1) cs ++ leftwardWord n i cs') : i ≤ e.2.1 := by
  rcases List.mem_append.1 h with h | h <;>
    obtain ⟨t, -, rfl⟩ := List.mem_mapIdx.1 h <;>
    simp only [transposeLetter] <;> split <;> simp <;> omega

/-- The letters of the passage of a cap stand from its place on. -/
theorem le_of_mem_capTail {i : ℕ} {cs cs' : List ℕ} {e : ℤˣ × ℕ × ℕ}
    (h : e ∈ rightwardWord n i cs ++ rightwardWord 0 (i + 1) cs') : i ≤ e.2.1 := by
  rcases List.mem_append.1 h with h | h
  · exact le_of_mem_rightwardWord h
  · exact (Nat.le_succ i).trans (le_of_mem_rightwardWord h)

/-- A last label `n` and a first label `0` form a pair. -/
theorem replicate_labels_succ (j : ℕ) :
    List.replicate (j + 1) n ++ List.replicate (j + 1) 0 =
      List.replicate j n ++ n :: 0 :: List.replicate j 0 := by
  rw [List.replicate_succ', List.replicate_succ, List.append_assoc]
  rfl

/-- The object of a word that leaves room for `t` further pairs. -/
theorem stageObject_eq_of_length {s t : ℕ} (u : List (Strand n)) (h : u.length + 2 * t = 2 * s) :
    stageObject s u = u.map Strand.label ++ List.replicate t n ++ List.replicate t 0 := by
  rw [stageObject, show s - u.length / 2 = t by omega]

/-- The weight of a word at a stage is that of its labels. -/
theorem stageWeight_eq_labelsWeight (s : ℕ) (u : List (Strand n)) :
    stageWeight s u = labelsWeight (2 * s) (stageObject s u) := rfl

/-- The word of a cup that leaves room for `j` further pairs. -/
theorem cupWord_eq_of_length {s j : ℕ} (p : List (Strand n)) (x : Strand n) (q : List (Strand n))
    (h : p.length + q.length + 2 * (j + 1) = 2 * s) :
    cupWord s p x q = (-1, p.length, n - x.label) ::
      (leftwardWord 0 (p.length + 1) (q.map Strand.label ++ List.replicate j n) ++
        leftwardWord n p.length (q.map Strand.label)) := by
  rw [cupWord, show s - (p.length + q.length) / 2 - 1 = j by omega]

/-- The word of a cap that leaves room for `j` further pairs. -/
theorem capWord_eq_of_length {s j : ℕ} (p : List (Strand n)) (x : Strand n) (q : List (Strand n))
    (h : p.length + q.length + 2 * (j + 1) = 2 * s) :
    capWord s p x q = rightwardWord n p.length (q.map Strand.label) ++
      rightwardWord 0 (p.length + 1) (q.map Strand.label ++ List.replicate j n) ++
      [(1, p.length, x.label)] := by
  rw [capWord, show s - (p.length + q.length) / 2 - 1 = j by omega]

variable {k : Type u} [Field k] {s : ℕ} (p : List (Strand n)) (x : Strand n)
  (m : List (Strand n)) (y : Strand n) (q : List (Strand n))

/-- The labels of the object of a word are at most `n`. -/
theorem le_of_mem_stageObject (u : List (Strand n)) {c : ℕ} (hc : c ∈ stageObject s u) :
    c ≤ n := by
  simp only [stageObject, List.mem_append, List.mem_map, List.mem_replicate] at hc
  rcases hc with ((⟨z, -, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩)
  exacts [z.label_le, le_rfl, Nat.zero_le _]

/-- Two cups side by side, as words. -/
theorem labelsIso_cupWord_cupWord (he : Even (p.length + m.length + q.length))
    (hs : p.length + m.length + q.length + 4 ≤ 2 * s) :
    LabelsIso k n (2 * s) (stageObject s (p ++ m ++ q))
      (cupWord s (p ++ [x, x.reverse] ++ m) y q ++ cupWord s p x (m ++ q))
      (cupWord s p x (m ++ [y, y.reverse] ++ q) ++ cupWord s (p ++ m) y q) := by
  obtain ⟨N, hN⟩ := he
  obtain ⟨t, ht⟩ : ∃ t, p.length + m.length + q.length + 2 * (t + 1 + 1) = 2 * s :=
    ⟨s - N - 2, by omega⟩
  have hn : 0 < n := x.colour_pos.trans x.colour_lt
  have hy := y.label_reverse
  rw [cupWord_eq_of_length (j := t) (p ++ [x, x.reverse] ++ m) y q (by simp; omega),
    cupWord_eq_of_length (j := t + 1) p x (m ++ q) (by simp; omega),
    cupWord_eq_of_length (j := t) p x (m ++ [y, y.reverse] ++ q) (by simp; omega),
    cupWord_eq_of_length (j := t + 1) (p ++ m) y q (by simp; omega)]
  have key := labelsIso_cup_cup (k := k) (m := 2 * s) hn (x := (-1, p.length, n - x.label))
    (P := p.map Strand.label) (M := m.map Strand.label)
    (D := q.map Strand.label ++ List.replicate t n) (B := List.replicate t 0)
    (C₀ := q.map Strand.label ++ List.replicate (t + 1 + 1) n ++ List.replicate (t + 1 + 1) 0)
    (b := y.label) (b' := y.reverse.label) (r := n - y.label) (σ := -1) (by simp)
    (Ug := leftwardWord 0 (p.length + 1)
        ((m ++ q).map Strand.label ++ List.replicate (t + 1) n) ++
      leftwardWord n p.length ((m ++ q).map Strand.label))
    (Uh := leftwardWord 0 ((p ++ [x, x.reverse] ++ m).length + 1)
        (q.map Strand.label ++ List.replicate t n) ++
      leftwardWord n (p ++ [x, x.reverse] ++ m).length (q.map Strand.label))
    (Ug' := leftwardWord 0 (p.length + 1)
        ((m ++ [y, y.reverse] ++ q).map Strand.label ++ List.replicate t n) ++
      leftwardWord n p.length ((m ++ [y, y.reverse] ++ q).map Strand.label))
    (Uh' := leftwardWord 0 ((p ++ m).length + 1)
        (q.map Strand.label ++ List.replicate (t + 1) n) ++
      leftwardWord n (p ++ m).length (q.map Strand.label))
    (by simp; omega) (fun c hc => ?_) ?_ ?_ (fun e he => ?_) ?_ ?_ (y.label_le)
    (y.reverse.label_le) (by have := y.label_le; push_cast [this]; ring) (by push_cast; omega)
  · rw [stageObject_eq_of_length (t := t + 1 + 1) (p ++ m ++ q) (by simp; omega)]
    simpa [add_assoc, add_comm, add_left_comm] using key
  · refine le_of_mem_stageObject (s := s) (p ++ m ++ q) ?_
    rw [stageObject_eq_of_length (t := t + 1 + 1) _ (by simp; omega)]
    simpa [or_assoc] using hc
  · simpa [replicate_labels_succ] using passageWord_cupTail (n := n) (p.map Strand.label)
      ((m ++ q).map Strand.label) (t + 1)
  · simpa [replicate_labels_succ, add_assoc, add_comm, add_left_comm] using
      passageWord_cupTail (n := n) (p.map Strand.label ++ n :: 0 :: m.map Strand.label)
        (q.map Strand.label) t
  · have := le_of_mem_cupTail he
    simp at this ⊢
    omega
  · simpa [replicate_labels_succ] using passageWord_cupTail (n := n)
      ((p ++ m).map Strand.label) (q.map Strand.label) (t + 1)
  · simpa [replicate_labels_succ] using passageWord_cupTail (n := n) (p.map Strand.label)
      ((m ++ [y, y.reverse] ++ q).map Strand.label) t

/-- A cup beside a cap, as words. -/
theorem labelsIso_cupWord_capWord (he : Even (p.length + m.length + q.length))
    (hs : p.length + m.length + q.length + 4 ≤ 2 * s) :
    LabelsIso k n (2 * s) (stageObject s (p ++ m ++ [y.reverse, y] ++ q))
      (capWord s (p ++ [x, x.reverse] ++ m) y q ++ cupWord s p x (m ++ [y.reverse, y] ++ q))
      (cupWord s p x (m ++ q) ++ capWord s (p ++ m) y q) := by
  obtain ⟨N, hN⟩ := he
  obtain ⟨t, ht⟩ : ∃ t, p.length + m.length + q.length + 2 * (t + 1 + 1) = 2 * s :=
    ⟨s - N - 2, by omega⟩
  have hn : 0 < n := x.colour_pos.trans x.colour_lt
  have hy := y.label_reverse
  rw [capWord_eq_of_length (j := t) (p ++ [x, x.reverse] ++ m) y q (by simp; omega),
    cupWord_eq_of_length (j := t) p x (m ++ [y.reverse, y] ++ q) (by simp; omega),
    cupWord_eq_of_length (j := t + 1) p x (m ++ q) (by simp; omega),
    capWord_eq_of_length (j := t + 1) (p ++ m) y q (by simp; omega)]
  have key := labelsIso_cup_cap (k := k) (m := 2 * s) hn (x := (-1, p.length, n - x.label))
    (P := p.map Strand.label) (M := m.map Strand.label)
    (D := q.map Strand.label ++ List.replicate t n) (B := List.replicate t 0)
    (C₀ := q.map Strand.label ++ List.replicate (t + 1 + 1) n ++ List.replicate (t + 1 + 1) 0)
    (b := y.reverse.label) (b' := y.label) (r := y.label) (σ := 1) (by simp)
    (Ug := leftwardWord 0 (p.length + 1)
        ((m ++ [y.reverse, y] ++ q).map Strand.label ++ List.replicate t n) ++
      leftwardWord n p.length ((m ++ [y.reverse, y] ++ q).map Strand.label))
    (Uh := rightwardWord n (p ++ [x, x.reverse] ++ m).length (q.map Strand.label) ++
      rightwardWord 0 ((p ++ [x, x.reverse] ++ m).length + 1)
        (q.map Strand.label ++ List.replicate t n))
    (Ug' := leftwardWord 0 (p.length + 1)
        ((m ++ q).map Strand.label ++ List.replicate (t + 1) n) ++
      leftwardWord n p.length ((m ++ q).map Strand.label))
    (Uh' := rightwardWord n (p ++ m).length (q.map Strand.label) ++
      rightwardWord 0 ((p ++ m).length + 1) (q.map Strand.label ++ List.replicate (t + 1) n))
    (by simp; omega) (fun c hc => ?_) ?_ ?_ (fun e he => ?_) ?_ ?_
    (by push_cast; omega) (by simp)
  · rw [stageObject_eq_of_length (t := t + 1) _ (by simp; omega)]
    simpa [replicate_labels_succ, add_assoc, add_comm, add_left_comm] using key
  · refine le_of_mem_stageObject (s := s) (p ++ m ++ [y.reverse, y] ++ q) ?_
    rw [stageObject_eq_of_length (t := t + 1) _ (by simp; omega)]
    simpa [replicate_labels_succ, or_assoc] using hc
  · simpa [replicate_labels_succ] using passageWord_cupTail (n := n) (p.map Strand.label)
      ((m ++ [y.reverse, y] ++ q).map Strand.label) t
  · simpa [replicate_labels_succ, add_assoc, add_comm, add_left_comm] using
      passageWord_capTail (n := n) (p.map Strand.label ++ n :: 0 :: m.map Strand.label)
        (q.map Strand.label) t
  · have := le_of_mem_capTail he
    simp at this ⊢
    omega
  · simpa [replicate_labels_succ] using passageWord_capTail (n := n)
      ((p ++ m).map Strand.label) (q.map Strand.label) (t + 1)
  · simpa [replicate_labels_succ] using passageWord_cupTail (n := n) (p.map Strand.label)
      ((m ++ q).map Strand.label) (t + 1)

/-- A cap beside a cup, as words. -/
theorem labelsIso_capWord_cupWord (he : Even (p.length + m.length + q.length))
    (hs : p.length + m.length + q.length + 4 ≤ 2 * s) :
    LabelsIso k n (2 * s) (stageObject s (p ++ [x.reverse, x] ++ m ++ q))
      (cupWord s (p ++ m) y q ++ capWord s p x (m ++ q))
      (capWord s p x (m ++ [y, y.reverse] ++ q) ++
        cupWord s (p ++ [x.reverse, x] ++ m) y q) := by
  obtain ⟨N, hN⟩ := he
  obtain ⟨t, ht⟩ : ∃ t, p.length + m.length + q.length + 2 * (t + 1 + 1) = 2 * s :=
    ⟨s - N - 2, by omega⟩
  have hn : 0 < n := x.colour_pos.trans x.colour_lt
  have hx := x.label_reverse
  have hy := y.label_reverse
  rw [cupWord_eq_of_length (j := t + 1) (p ++ m) y q (by simp; omega),
    capWord_eq_of_length (j := t + 1) p x (m ++ q) (by simp; omega),
    capWord_eq_of_length (j := t) p x (m ++ [y, y.reverse] ++ q) (by simp; omega),
    cupWord_eq_of_length (j := t) (p ++ [x.reverse, x] ++ m) y q (by simp; omega)]
  have hrung := wordLabels_rung (n := n) 1 x.label (a := x.reverse.label) (b := x.label)
    (a' := n) (b' := 0) (p.map Strand.label) (m.map Strand.label ++ (q.map Strand.label ++
      List.replicate t n) ++ n :: 0 :: List.replicate t 0) le_rfl (Nat.zero_le n)
    (by push_cast; omega) (by simp)
  have key := labelsIso_cap_cup (k := k) (m := 2 * s) hn (x := (1, p.length, x.label))
    (P := p.map Strand.label) (M := m.map Strand.label)
    (D := q.map Strand.label ++ List.replicate t n) (B := List.replicate t 0)
    (C₀ := q.map Strand.label ++ List.replicate (t + 1 + 1) n ++ List.replicate (t + 1 + 1) 0)
    (b := y.label) (b' := y.reverse.label) (r := n - y.label) (σ := -1) (by simp)
    (Ug := rightwardWord n p.length ((m ++ q).map Strand.label) ++
      rightwardWord 0 (p.length + 1) ((m ++ q).map Strand.label ++ List.replicate (t + 1) n))
    (Uh := leftwardWord 0 ((p ++ m).length + 1)
        (q.map Strand.label ++ List.replicate (t + 1) n) ++
      leftwardWord n (p ++ m).length (q.map Strand.label))
    (Ug' := rightwardWord n p.length ((m ++ [y, y.reverse] ++ q).map Strand.label) ++
      rightwardWord 0 (p.length + 1)
        ((m ++ [y, y.reverse] ++ q).map Strand.label ++ List.replicate t n))
    (Uh' := leftwardWord 0 ((p ++ [x.reverse, x] ++ m).length + 1)
        (q.map Strand.label ++ List.replicate t n) ++
      leftwardWord n (p ++ [x.reverse, x] ++ m).length (q.map Strand.label))
    (l := stageObject s (p ++ [x.reverse, x] ++ m ++ q))
    (length_stageObject ⟨N + 1, by simp; omega⟩ (by simp; omega))
    ?_ (fun c hc => ?_) ?_ ?_ ?_ (fun e he => ?_) ?_ (y.label_le)
    (y.reverse.label_le) (by have := y.label_le; push_cast [this]; ring) (by push_cast; omega)
  · simpa [add_assoc, add_comm, add_left_comm] using key
  · rw [stageObject_eq_of_length (t := t + 1) _ (by simp; omega)]
    simpa [replicate_labels_succ] using hrung
  · simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_replicate] at hc
    rcases hc with (((⟨z, -, rfl⟩ | (rfl | rfl | ⟨z, -, rfl⟩)) | (⟨z, -, rfl⟩ | ⟨-, rfl⟩)) |
      (rfl | rfl | ⟨-, rfl⟩))
    all_goals first
      | exact z.label_le
      | exact le_rfl
      | exact Nat.zero_le _
  · simpa [replicate_labels_succ] using passageWord_capTail (n := n) (p.map Strand.label)
      ((m ++ q).map Strand.label) (t + 1)
  · simpa [replicate_labels_succ] using passageWord_cupTail (n := n)
      ((p ++ m).map Strand.label) (q.map Strand.label) (t + 1)
  · simpa [replicate_labels_succ, add_assoc, add_comm, add_left_comm] using
      passageWord_cupTail (n := n) (p.map Strand.label ++ n :: 0 :: m.map Strand.label)
        (q.map Strand.label) t
  · have := le_of_mem_cupTail he
    simp at this ⊢
    omega
  · simpa [replicate_labels_succ] using passageWord_capTail (n := n) (p.map Strand.label)
      ((m ++ [y, y.reverse] ++ q).map Strand.label) t

/-- Two caps side by side, as words. -/
theorem labelsIso_capWord_capWord (he : Even (p.length + m.length + q.length))
    (hs : p.length + m.length + q.length + 4 ≤ 2 * s) :
    LabelsIso k n (2 * s) (stageObject s (p ++ [x.reverse, x] ++ m ++ [y.reverse, y] ++ q))
      (capWord s (p ++ m) y q ++ capWord s p x (m ++ [y.reverse, y] ++ q))
      (capWord s p x (m ++ q) ++ capWord s (p ++ [x.reverse, x] ++ m) y q) := by
  obtain ⟨N, hN⟩ := he
  obtain ⟨t, ht⟩ : ∃ t, p.length + m.length + q.length + 2 * (t + 1 + 1) = 2 * s :=
    ⟨s - N - 2, by omega⟩
  have hn : 0 < n := x.colour_pos.trans x.colour_lt
  have hx := x.label_reverse
  have hy := y.label_reverse
  rw [capWord_eq_of_length (j := t + 1) (p ++ m) y q (by simp; omega),
    capWord_eq_of_length (j := t) p x (m ++ [y.reverse, y] ++ q) (by simp; omega),
    capWord_eq_of_length (j := t + 1) p x (m ++ q) (by simp; omega),
    capWord_eq_of_length (j := t) (p ++ [x.reverse, x] ++ m) y q (by simp; omega)]
  have hrung := wordLabels_rung (n := n) 1 x.label (a := x.reverse.label) (b := x.label)
    (a' := n) (b' := 0) (p.map Strand.label) (m.map Strand.label ++ y.reverse.label :: y.label ::
      (q.map Strand.label ++ List.replicate t n) ++ List.replicate t 0) le_rfl (Nat.zero_le n)
    (by push_cast; omega) (by simp)
  have key := labelsIso_cap_cap (k := k) (m := 2 * s) hn (x := (1, p.length, x.label))
    (P := p.map Strand.label) (M := m.map Strand.label)
    (D := q.map Strand.label ++ List.replicate t n) (B := List.replicate t 0)
    (C₀ := q.map Strand.label ++ List.replicate (t + 1 + 1) n ++ List.replicate (t + 1 + 1) 0)
    (b := y.reverse.label) (b' := y.label) (r := y.label) (σ := 1) (by simp)
    (Ug := rightwardWord n p.length ((m ++ [y.reverse, y] ++ q).map Strand.label) ++
      rightwardWord 0 (p.length + 1)
        ((m ++ [y.reverse, y] ++ q).map Strand.label ++ List.replicate t n))
    (Uh := rightwardWord n (p ++ m).length (q.map Strand.label) ++
      rightwardWord 0 ((p ++ m).length + 1) (q.map Strand.label ++ List.replicate (t + 1) n))
    (Ug' := rightwardWord n p.length ((m ++ q).map Strand.label) ++
      rightwardWord 0 (p.length + 1) ((m ++ q).map Strand.label ++ List.replicate (t + 1) n))
    (Uh' := rightwardWord n (p ++ [x.reverse, x] ++ m).length (q.map Strand.label) ++
      rightwardWord 0 ((p ++ [x.reverse, x] ++ m).length + 1)
        (q.map Strand.label ++ List.replicate t n))
    (l := stageObject s (p ++ [x.reverse, x] ++ m ++ [y.reverse, y] ++ q))
    (length_stageObject ⟨N + 2, by simp; omega⟩ (by simp; omega))
    ?_ (fun c hc => ?_) ?_ ?_ ?_ (fun e he => ?_) ?_ (by push_cast; omega) (by simp)
  · simpa [add_assoc, add_comm, add_left_comm] using key
  · rw [stageObject_eq_of_length (t := t) _ (by simp; omega)]
    simpa using hrung
  · simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_replicate] at hc
    rcases hc with (((⟨z, -, rfl⟩ | (rfl | rfl | ⟨z, -, rfl⟩)) |
      (rfl | rfl | (⟨z, -, rfl⟩ | ⟨-, rfl⟩))) | ⟨-, rfl⟩)
    all_goals first
      | exact z.label_le
      | exact Strand.label_le _
      | exact le_rfl
      | exact Nat.zero_le _
  · simpa [replicate_labels_succ] using passageWord_capTail (n := n) (p.map Strand.label)
      ((m ++ [y.reverse, y] ++ q).map Strand.label) t
  · simpa [replicate_labels_succ] using passageWord_capTail (n := n)
      ((p ++ m).map Strand.label) (q.map Strand.label) (t + 1)
  · simpa [replicate_labels_succ, add_assoc, add_comm, add_left_comm] using
      passageWord_capTail (n := n) (p.map Strand.label ++ n :: 0 :: m.map Strand.label)
        (q.map Strand.label) t
  · have := le_of_mem_capTail he
    simp at this ⊢
    omega
  · simpa [replicate_labels_succ] using passageWord_capTail (n := n) (p.map Strand.label)
      ((m ++ q).map Strand.label) (t + 1)

end Labels

section Pairs

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [∀ a b : B, HasZeroObject (a ⟶ b)]
  [LocallyPreadditive B]

/-- The complex of two layers with one term each is the composite of the terms in degree `0`. -/
theorem nonempty_pathComplex_two_single {n : ℕ} (o : List (Strand n) → B)
    (piece : ∀ l : LinkLayer n, BoundedHomComplex (o (l.dom Strand.reverse PEmpty.elim))
      (o (l.cod Strand.reverse PEmpty.elim))) {l₁ l₂ : LinkLayer n}
    {u v w : List (Strand n)}
    (h₁ : l₁.dom Strand.reverse PEmpty.elim = u) (h₂ : l₁.cod Strand.reverse PEmpty.elim = v)
    (h₃ : l₂.dom Strand.reverse PEmpty.elim = v) (h₄ : l₂.cod Strand.reverse PEmpty.elim = w)
    (h : IsTanglePath u [l₁, l₂] w) {X : o u ⟶ o v} {Y : o v ⟶ o w}
    (e₁ : Nonempty (HomotopyEquiv
      (castHomComplex (congrArg o h₁) (congrArg o h₂) (piece l₁)).1
      ((single _ (ComplexShape.up ℤ) 0).obj X)))
    (e₂ : Nonempty (HomotopyEquiv
      (castHomComplex (congrArg o h₃) (congrArg o h₄) (piece l₂)).1
      ((single _ (ComplexShape.up ℤ) 0).obj Y))) :
    Nonempty (HomotopyEquiv (pathComplex o piece [l₁, l₂] u w h).1
      ((single _ (ComplexShape.up ℤ) 0).obj (X ≫ Y))) := by
  have key : ∀ {a b c a₁ b₁ b₂ c₂ : B} (K : BoundedHomComplex a₁ b₁)
      (L : BoundedHomComplex b₂ c₂) (p₁ : a₁ = a) (p₂ : b₁ = b) (p₃ : b₂ = b) (p₄ : c₂ = c)
      (q₁ : b₂ = b₁) (q₂ : c₂ = c) {X : a ⟶ b} {Y : b ⟶ c},
      Nonempty (HomotopyEquiv (castHomComplex p₁ p₂ K).1
        ((single _ (ComplexShape.up ℤ) 0).obj X)) →
      Nonempty (HomotopyEquiv (castHomComplex p₃ p₄ L).1
        ((single _ (ComplexShape.up ℤ) 0).obj Y)) →
      Nonempty (HomotopyEquiv (hcompComplex (castHomComplex p₁ rfl K)
        (hcompComplex (castHomComplex q₁ rfl L) (castHomComplex rfl q₂ (identityComplex c₂)))).1
          ((single _ (ComplexShape.up ℤ) 0).obj (X ≫ Y))) := by
    intro a b c a₁ b₁ b₂ c₂ K L p₁ p₂ p₃ p₄ q₁ q₂ X Y eK eL
    subst p₁ p₂ p₃ p₄
    obtain ⟨f⟩ := nonempty_hcompComplex_single eK
      (nonempty_hcompComplex_single eL ⟨HomotopyEquiv.refl ((single _ (ComplexShape.up ℤ) 0).obj
        (𝟙 c₂))⟩ (K := L) (L := ⟨_, isBounded_single _ 0⟩))
    exact ⟨f.trans (.ofIso ((single _ (ComplexShape.up ℤ) 0).mapIso (whiskerLeftIso X (ρ_ Y))))⟩
  exact key (piece l₁) (piece l₂) (congrArg o h₁) (congrArg o h₂) (congrArg o h₃) (congrArg o h₄)
    (congrArg o (h₃.trans h₂.symm)) (congrArg o h.2.2) e₁ e₂

end Pairs

section Turns

variable {k : Type u} [Field k] {n s : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- Two pairs of layers with one term each whose words are isomorphic without unbounded weights
have the same complex. -/
theorem nonempty_pathComplex_of_wordsIso (hΦ : IsFoamation n Φ) {l₁ l₂ l₁' l₂' : LinkLayer n}
    {u v v' w : List (Strand n)} (h : IsTanglePath u [l₁, l₂] w)
    (h' : IsTanglePath u [l₁', l₂'] w)
    (h₁ : l₁.dom Strand.reverse PEmpty.elim = u) (h₂ : l₁.cod Strand.reverse PEmpty.elim = v)
    (h₃ : l₂.dom Strand.reverse PEmpty.elim = v) (h₄ : l₂.cod Strand.reverse PEmpty.elim = w)
    (h₁' : l₁'.dom Strand.reverse PEmpty.elim = u) (h₂' : l₁'.cod Strand.reverse PEmpty.elim = v')
    (h₃' : l₂'.dom Strand.reverse PEmpty.elim = v') (h₄' : l₂'.cod Strand.reverse PEmpty.elim = w)
    {W₁ W₂ W₁' W₂' : List (ℤˣ × Fin (2 * s - 1) × ℕ)}
    (hl₁ : glLayerComplex (k := k) s l₁ = glWordComplex W₁ _ _)
    (hl₂ : glLayerComplex (k := k) s l₂ = glWordComplex W₂ _ _)
    (hl₁' : glLayerComplex (k := k) s l₁' = glWordComplex W₁' _ _)
    (hl₂' : glLayerComplex (k := k) s l₂' = glWordComplex W₂' _ _)
    (hw₁ : stageWeight s u + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) W₁ = stageWeight s v)
    (hw₂ : stageWeight s v + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) W₂ = stageWeight s w)
    (hw₁' : stageWeight s u + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) W₁' = stageWeight s v')
    (hw₂' : stageWeight s v' + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) W₂' = stageWeight s w)
    (e : WordsIso k n (stageWeight s u) (W₂ ++ W₁) (W₂' ++ W₁')) :
    Nonempty (HomotopyEquiv
      (pathComplex (fun x => completedObj Φ (stageWeight s x))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) [l₁, l₂] u w h).1
      (pathComplex (fun x => completedObj Φ (stageWeight s x))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) [l₁', l₂'] u w h').1) := by
  have : ∀ a b : LocalIdempotentCompletion (NFoam k n), HasZeroObject (a ⟶ b) :=
    fun _ _ => hasZeroObject_of_hasFiniteBiproducts _
  have hW : stageWeight s u + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) (W₂ ++ W₁) =
      stageWeight s w := by
    rw [wtDiv_append_gl, add_comm (QuantumGroup.Udot.wtDiv _ W₂), ← add_assoc, hw₁, hw₂]
  have hW' : stageWeight s u + QuantumGroup.Udot.wtDiv (glRoot (2 * s)) (W₂' ++ W₁') =
      stageWeight s w := by
    rw [wtDiv_append_gl, add_comm (QuantumGroup.Udot.wtDiv _ W₂'), ← add_assoc, hw₁', hw₂']
  obtain ⟨f⟩ := nonempty_pathComplex_two_single (fun x => completedObj Φ (stageWeight s x))
    (layerComplex Φ hΦ.additive hΦ.rickardBounded) h₁ h₂ h₃ h₄ h
    (nonempty_layerComplex_word Φ hΦ.additive hΦ.rickardBounded h₁ h₂ hl₁ hw₁)
    (nonempty_layerComplex_word Φ hΦ.additive hΦ.rickardBounded h₃ h₄ hl₂ hw₂)
  obtain ⟨f'⟩ := nonempty_pathComplex_two_single (fun x => completedObj Φ (stageWeight s x))
    (layerComplex Φ hΦ.additive hΦ.rickardBounded) h₁' h₂' h₃' h₄' h'
    (nonempty_layerComplex_word Φ hΦ.additive hΦ.rickardBounded h₁' h₂' hl₁' hw₁')
    (nonempty_layerComplex_word Φ hΦ.additive hΦ.rickardBounded h₃' h₄' hl₂' hw₂')
  obtain ⟨c⟩ := nonempty_completedFunctor_glDividedPower_comp Φ W₂ W₁ hw₁ hw₂ hW
  obtain ⟨c'⟩ := nonempty_completedFunctor_glDividedPower_comp Φ W₂' W₁' hw₁' hw₂' hW'
  obtain ⟨i⟩ := hΦ.nonempty_iso_of_killed (e.nonempty_iso hW hW')
  exact ⟨f.trans ((HomotopyEquiv.ofIso ((single _ (ComplexShape.up ℤ) 0).mapIso
    (c ≪≫ i ≪≫ c'.symm))).trans f'.symm)⟩

/-- **Two turns side by side are met in either order.** -/
theorem nonempty_pathComplex_turns (hΦ : IsFoamation n Φ) {g h : Piece (Strand n) PEmpty.{1}}
    (hg : ∃ x, g = Piece.cup x ∨ g = Piece.cap x) (hh : ∃ y, h = Piece.cup y ∨ h = Piece.cap y)
    (m p q w w' : List (Strand n))
    (hw : IsTanglePath w ([(([], g, m ++ h.dom Strand.reverse PEmpty.elim) : LinkLayer n),
      (g.cod Strand.reverse PEmpty.elim ++ m, h, [])].map (Layer.whisker p q)) w')
    (hw' : IsTanglePath w ([((g.dom Strand.reverse PEmpty.elim ++ m, h, []) : LinkLayer n),
      ([], g, m ++ h.cod Strand.reverse PEmpty.elim)].map (Layer.whisker p q)) w')
    (he : Even w.length)
    (hfit : FitsStage s ([(([], g, m ++ h.dom Strand.reverse PEmpty.elim) : LinkLayer n),
      (g.cod Strand.reverse PEmpty.elim ++ m, h, [])].map (Layer.whisker p q)))
    (hfit' : FitsStage s ([((g.dom Strand.reverse PEmpty.elim ++ m, h, []) : LinkLayer n),
      ([], g, m ++ h.cod Strand.reverse PEmpty.elim)].map (Layer.whisker p q))) :
    Nonempty (HomotopyEquiv
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' hw).1
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' hw').1) := by
  obtain rfl := hw.1
  obtain rfl := hw.2.2
  have ha := hfit _ (List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  have hb := hfit' _ (List.mem_map_of_mem (List.mem_cons_self ..))
  obtain ⟨x, rfl | rfl⟩ := hg <;> obtain ⟨y, rfl | rfl⟩ := hh
  all_goals
    simp [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod,
      Nat.even_add_one, ← add_assoc] at ha hb he
    have he' : Even (p.length + m.length + q.length) := by
      obtain ⟨N, hN⟩ := he
      exact ⟨N, by omega⟩
    obtain ⟨hab, hbb⟩ := ha
    have hs : p.length + m.length + q.length + 4 ≤ 2 * s := by
      obtain ⟨N, hN⟩ := he'
      omega
    have hpar := Nat.even_iff.1 he'
    refine nonempty_pathComplex_of_wordsIso hΦ hw hw' rfl rfl hw.2.1.symm hw.2.2 hw'.1.symm rfl
      hw'.2.1.symm hw'.2.2 rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_
  · simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod] using
      stageWeight_cup (s := s) p x (m ++ q)
        (Nat.even_iff.2 (by simp; omega)) (by simp; omega)
  · simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod] using
      stageWeight_cup (s := s) (p ++ [x, x.reverse] ++ m) y q
        (Nat.even_iff.2 (by simp; omega)) (by simp; omega)
  · simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod] using
      stageWeight_cup (s := s) (p ++ m) y q
        (Nat.even_iff.2 (by simp; omega)) (by simp; omega)
  · simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod] using
      stageWeight_cup (s := s) p x (m ++ [y, y.reverse] ++ q)
        (Nat.even_iff.2 (by simp; omega)) (by simp; omega)
  · simpa [LabelsIso, stageWeight_eq_labelsWeight, nodeWord_append, Layer.whisker, Layer.dom,
      Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod] using
      (labelsIso_cupWord_cupWord p x m y q he' hs : LabelsIso k n (2 * s) _ _ _)
  · simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod] using
      stageWeight_cup (s := s) p x (m ++ [y.reverse, y] ++ q)
        (Nat.even_iff.2 (by simp; omega)) (by simp; omega)
  · simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod] using
      stageWeight_cap (s := s) (p ++ [x, x.reverse] ++ m) y q
        (Nat.even_iff.2 (by simp; omega)) (by simp; omega)
  · simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod] using
      stageWeight_cap (s := s) (p ++ m) y q
        (Nat.even_iff.2 (by simp; omega)) (by simp; omega)
  · simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod] using
      stageWeight_cup (s := s) p x (m ++ q)
        (Nat.even_iff.2 (by simp; omega)) (by simp; omega)
  · simpa [LabelsIso, stageWeight_eq_labelsWeight, nodeWord_append, Layer.whisker, Layer.dom,
      Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod] using
      (labelsIso_cupWord_capWord p x m y q he' hs : LabelsIso k n (2 * s) _ _ _)
  · simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod] using
      stageWeight_cap (s := s) p x (m ++ q)
        (Nat.even_iff.2 (by simp; omega)) (by simp; omega)
  · simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod] using
      stageWeight_cup (s := s) (p ++ m) y q
        (Nat.even_iff.2 (by simp; omega)) (by simp; omega)
  · simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod] using
      stageWeight_cup (s := s) (p ++ [x.reverse, x] ++ m) y q
        (Nat.even_iff.2 (by simp; omega)) (by simp; omega)
  · simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod] using
      stageWeight_cap (s := s) p x (m ++ [y, y.reverse] ++ q)
        (Nat.even_iff.2 (by simp; omega)) (by simp; omega)
  · simpa [LabelsIso, stageWeight_eq_labelsWeight, nodeWord_append, Layer.whisker, Layer.dom,
      Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod] using
      (labelsIso_capWord_cupWord p x m y q he' hs : LabelsIso k n (2 * s) _ _ _)
  · simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod] using
      stageWeight_cap (s := s) p x (m ++ [y.reverse, y] ++ q)
        (Nat.even_iff.2 (by simp; omega)) (by simp; omega)
  · simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod] using
      stageWeight_cap (s := s) (p ++ m) y q
        (Nat.even_iff.2 (by simp; omega)) (by simp; omega)
  · simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod] using
      stageWeight_cap (s := s) (p ++ [x.reverse, x] ++ m) y q
        (Nat.even_iff.2 (by simp; omega)) (by simp; omega)
  · simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod] using
      stageWeight_cap (s := s) p x (m ++ q)
        (Nat.even_iff.2 (by simp; omega)) (by simp; omega)
  · simpa [LabelsIso, stageWeight_eq_labelsWeight, nodeWord_append, Layer.whisker, Layer.dom,
      Layer.cod, Piece.cup, Piece.cap, Piece.dom, Piece.cod] using
      (labelsIso_capWord_capWord p x m y q he' hs : LabelsIso k n (2 * s) _ _ _)

end Turns

end FoamCat

end
