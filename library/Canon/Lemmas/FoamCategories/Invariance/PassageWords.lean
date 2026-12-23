/-
Words of extremal transpositions are determined by their ends.
-/
import Canon.Lemmas.FoamCategories.Invariance.LabelsIso

/-!
# Words of extremal transpositions

A passage word exchanges neighbouring labels, one of each pair being `0` or `n`.  Two passage
words with the same ends are isomorphic once the weights that are not `n`-bounded are killed:
each is the word that sorts its source followed by the inverse of the one that sorts its target.

## Main results

* `FoamCat.PassageWord`: passage words.
* `FoamCat.PassageWord.labelsIso`: coherence.
* `FoamCat.labelsIso_slide_leftward`: a rung slides through a passage.
-/

universe u

noncomputable section

namespace FoamCat

/-- A word that exchanges neighbouring labels, one of them `0` or `n`, and leads from the labels
`l` to the labels `l'`. -/
inductive PassageWord (n : ℕ) : List (ℤˣ × ℕ × ℕ) → List ℕ → List ℕ → Prop
  | nil (l : List ℕ) : PassageWord n [] l l
  | cons {w : List (ℤˣ × ℕ × ℕ)} {l : List ℕ} (A B : List ℕ) (a b : ℕ)
      (h : PassageWord n w l (A ++ a :: b :: B)) (hext : a = 0 ∨ a = n ∨ b = 0 ∨ b = n) :
      PassageWord n (transposeLetter A.length a b :: w) l (A ++ b :: a :: B)

variable {n : ℕ}

namespace PassageWord

/-- A passage word permutes the labels. -/
theorem perm {w : List (ℤˣ × ℕ × ℕ)} {l l' : List ℕ} (h : PassageWord n w l l') :
    l'.Perm l := by
  induction h with
  | nil l => exact List.Perm.refl l
  | cons A B a b _ _ ih => exact ((List.Perm.swap a b B).append_left A).trans ih

/-- Passage words compose. -/
theorem append {w v : List (ℤˣ × ℕ × ℕ)} {l l' l'' : List ℕ} (hw : PassageWord n w l l')
    (hv : PassageWord n v l' l'') : PassageWord n (v ++ w) l l'' := by
  induction hv with
  | nil l => exact hw
  | cons A B a b _ hext ih => exact .cons A B a b (ih hw) hext

/-- A passage word leads from the one sequence of labels to the other. -/
theorem wordLabels_eq {w : List (ℤˣ × ℕ × ℕ)} {l l' : List ℕ} (h : PassageWord n w l l')
    (hb : ∀ c ∈ l, c ≤ n) : wordLabels n w l = some l' := by
  induction h with
  | nil l => rfl
  | cons A B a b h _ ih =>
    rw [wordLabels_cons, ih hb, Option.bind_some, rungLabels_transposeLetter A B a b
      (hb _ (h.perm.mem_iff.1 (by simp))) (hb _ (h.perm.mem_iff.1 (by simp)))]

/-- A label `0` or `n` passes leftwards. -/
theorem leftward {z : ℕ} (hz : z = 0 ∨ z = n) : ∀ (A cs B : List ℕ),
    PassageWord n (leftwardWord z A.length cs) (A ++ cs ++ z :: B) (A ++ z :: cs ++ B)
  | A, [], B => by simpa [leftwardWord] using PassageWord.nil _
  | A, c :: cs, B => by
    have ih := leftward hz (A ++ [c]) cs B
    rw [leftwardWord_cons]
    simpa using PassageWord.cons (n := n) (w := leftwardWord z (A.length + 1) cs)
      (l := A ++ c :: (cs ++ z :: B)) A (cs ++ B) c z (by simpa using ih)
      (by rcases hz with h | h <;> simp [h])

/-- A label `0` or `n` passes rightwards. -/
theorem rightward {z : ℕ} (hz : z = 0 ∨ z = n) : ∀ (A cs B : List ℕ),
    PassageWord n (rightwardWord z A.length cs) (A ++ z :: cs ++ B) (A ++ cs ++ z :: B)
  | A, [], B => by simpa [rightwardWord] using PassageWord.nil _
  | A, c :: cs, B => by
    have ih := rightward hz (A ++ [c]) cs B
    have h₁ : PassageWord n [transposeLetter A.length z c] (A ++ z :: c :: (cs ++ B))
        (A ++ c :: z :: (cs ++ B)) :=
      .cons A (cs ++ B) z c (.nil _) (by rcases hz with h | h <;> simp [h])
    rw [rightwardWord_cons]
    simpa using h₁.append (by simpa using ih)

end PassageWord

/-- The labels other than `0` and `n`, in their order. -/
def keptLabels (n : ℕ) (l : List ℕ) : List ℕ := l.filter fun c => decide (c ≠ 0 ∧ c ≠ n)

/-- The labels other than `0` and `n`, then the labels `n`, then the labels `0`. -/
def sortedLabels (n : ℕ) (l : List ℕ) : List ℕ :=
  keptLabels n l ++ List.replicate (l.count n) n ++ List.replicate (l.count 0) 0

/-- The labels that `c` passes when it is put into its place among the sorted `rest`. -/
def passedLabels (n c : ℕ) (rest : List ℕ) : List ℕ :=
  if c = 0 then keptLabels n rest ++ List.replicate (rest.count n) n
  else if c = n then keptLabels n rest else []

/-- The passage word that sorts the labels that stand from the upright `i` on. -/
def sortWord (n : ℕ) : ℕ → List ℕ → List (ℤˣ × ℕ × ℕ)
  | _, [] => []
  | i, c :: rest => rightwardWord c i (passedLabels n c rest) ++ sortWord n (i + 1) rest

/-- A label is put into its place among sorted labels. -/
theorem exists_sortedLabels_cons (hn : 0 < n) (c : ℕ) (rest : List ℕ) :
    ∃ post, sortedLabels n rest = passedLabels n c rest ++ post ∧
      sortedLabels n (c :: rest) = passedLabels n c rest ++ c :: post := by
  rcases eq_or_ne c 0 with rfl | hc0
  · exact ⟨List.replicate (rest.count 0) 0, by simp [sortedLabels, passedLabels],
      by simp [sortedLabels, passedLabels, keptLabels, hn.ne, List.replicate_succ]⟩
  rcases eq_or_ne c n with rfl | hcn
  · exact ⟨List.replicate (rest.count c) c ++ List.replicate (rest.count 0) 0,
      by simp [sortedLabels, passedLabels, hc0],
      by simp [sortedLabels, passedLabels, keptLabels, hc0, List.replicate_succ]⟩
  · exact ⟨sortedLabels n rest, by simp [passedLabels, hc0, hcn],
      by simp [sortedLabels, passedLabels, keptLabels, hc0, hcn]⟩

/-- The sorting word is a passage word. -/
theorem passageWord_sortWord (hn : 0 < n) : ∀ (A l : List ℕ),
    PassageWord n (sortWord n A.length l) (A ++ l) (A ++ sortedLabels n l)
  | A, [] => by simpa [sortWord, sortedLabels, keptLabels] using PassageWord.nil _
  | A, c :: rest => by
    have ih : PassageWord n (sortWord n (A.length + 1) rest) (A ++ c :: rest)
        (A ++ c :: sortedLabels n rest) := by
      simpa using passageWord_sortWord hn (A ++ [c]) rest
    obtain ⟨post, h₁, h₂⟩ := exists_sortedLabels_cons hn c rest
    rw [h₁] at ih
    rw [sortWord, h₂]
    rcases eq_or_ne c 0 with hc | hc
    · simpa using ih.append (by
        simpa using PassageWord.rightward (n := n) (.inl hc) A (passedLabels n c rest) post)
    rcases eq_or_ne c n with hc' | hc'
    · simpa using ih.append (by
        simpa using PassageWord.rightward (n := n) (.inr hc') A (passedLabels n c rest) post)
    · simpa [passedLabels, hc, hc', rightwardWord] using ih

/-- The letters of a rightward passage stand at the nodes from its start on. -/
theorem le_of_mem_rightwardWord {z i : ℕ} {cs : List ℕ} {e : ℤˣ × ℕ × ℕ}
    (h : e ∈ rightwardWord z i cs) : i ≤ e.2.1 := by
  obtain ⟨t, -, rfl⟩ := List.mem_mapIdx.1 (List.mem_reverse.1 h)
  simp only [transposeLetter]
  split <;> simp

/-- The letters of the sorting word stand at the nodes from its start on. -/
theorem le_of_mem_sortWord : ∀ {i : ℕ} {l : List ℕ} {e : ℤˣ × ℕ × ℕ},
    e ∈ sortWord n i l → i ≤ e.2.1
  | _, [], _, h => by simp [sortWord] at h
  | i, c :: rest, e, h => by
    rcases List.mem_append.1 h with h | h
    · exact le_of_mem_rightwardWord h
    · exact (Nat.le_succ i).trans (le_of_mem_sortWord h)

variable {k : Type u} [Field k] {m : ℕ}

/-- The letters of a passage word from a bounded sequence lead where it says, inside
congruences. -/
theorem LabelsIso.congr_passage {l l₁ : List ℕ} {u v w w' : List (ℤˣ × ℕ × ℕ)}
    (hl : l.length = m) (hb : ∀ c ∈ l, c ≤ n) (hv : PassageWord n v l l₁)
    (h : LabelsIso k n m l₁ w w') : LabelsIso k n m l (u ++ (w ++ v)) (u ++ (w' ++ v)) :=
  LabelsIso.congr hl (hv.wordLabels_eq hb) h

/-- A passage word has an inverse. -/
theorem PassageWord.exists_inverse {w : List (ℤˣ × ℕ × ℕ)} {l l' : List ℕ}
    (h : PassageWord n w l l') (hl : l.length = m) (hb : ∀ c ∈ l, c ≤ n) :
    ∃ v, PassageWord n v l' l ∧ LabelsIso k n m l (v ++ w) [] := by
  induction h with
  | nil l => exact ⟨[], .nil l, LabelsIso.refl _ _⟩
  | @cons w l A B a b h hext ih =>
    obtain ⟨v, hv, hvw⟩ := ih hl hb
    have hlen : (A ++ a :: b :: B).length = m := h.perm.length_eq.trans hl
    have hcancel := labelsIso_transpose (k := k) (n := n) A B a b hlen
      (hb _ (h.perm.mem_iff.1 (by simp))) hext
    refine ⟨v ++ [transposeLetter A.length b a], ?_, ?_⟩
    · exact (PassageWord.cons A B b a (.nil _) (by tauto)).append hv
    · have := LabelsIso.congr_passage (u := v) hl hb h hcancel
      exact (by simpa using this : LabelsIso k n m l _ _).trans hvw

/-- **The exchange of a pair `n`, `0` before sorted labels.** -/
theorem labelsIso_sort_pair (hn : 0 < n) (t : ℕ) (Z : List ℕ) (hZ : ∀ c ∈ Z, c ≤ n) :
    ∀ (C A : List ℕ), (∀ c ∈ C, c ≤ n) → (∀ c ∈ A, c ≤ n) →
      (A ++ n :: 0 :: (C ++ List.replicate t n ++ Z)).length = m →
      LabelsIso k n m (A ++ n :: 0 :: (C ++ List.replicate t n ++ Z))
        (rightwardWord 0 A.length (C ++ List.replicate (t + 1) n) ++
          (rightwardWord n (A.length + 1) C ++ [transposeLetter A.length n 0]))
        (rightwardWord n A.length C ++
          rightwardWord 0 (A.length + 1) (C ++ List.replicate t n))
  | [], A, _, _, hl => by
    have h := LabelsIso.congr (u := rightwardWord 0 (A.length + 1) (List.replicate t n)) (v := [])
      hl (wordLabels_nil _) (labelsIso_transpose (k := k) (n := n) A (List.replicate t n ++ Z) n 0
        (by simpa using hl) (Nat.zero_le n) (by simp))
    rw [List.nil_append, List.nil_append, List.replicate_succ, rightwardWord_cons]
    simpa [rightwardWord] using h
  | c :: C, A, hC, hA, hl => by
    set i := A.length
    set X := C ++ List.replicate (t + 1) n
    set Xt := C ++ List.replicate t n
    set R := C ++ List.replicate t n ++ Z with hR
    have hcn : c ≤ n := hC c (by simp)
    have hRb : ∀ d ∈ R, d ≤ n := by
      intro d hd
      simp only [hR, List.mem_append, List.mem_replicate] at hd
      rcases hd with (hd | hd) | hd
      · exact hC d (by simp [hd])
      · exact hd.2.le
      · exact hZ d hd
    have hl₀ : (A ++ n :: 0 :: c :: R).length = m := by simpa [hR] using hl
    have hb₀ : ∀ d ∈ A ++ n :: 0 :: c :: R, d ≤ n := by
      intro d hd
      simp only [List.mem_append, List.mem_cons] at hd
      rcases hd with hd | rfl | rfl | rfl | hd
      exacts [hA d hd, le_rfl, Nat.zero_le _, hcn, hRb d hd]
    have t₁ : PassageWord n [transposeLetter (i + 1) 0 c] (A ++ n :: 0 :: c :: R)
        (A ++ n :: c :: 0 :: R) := by
      simpa using PassageWord.cons (n := n) (A ++ [n]) R 0 c (by simpa using PassageWord.nil _)
        (by simp)
    have t₂ : PassageWord n [transposeLetter i n c, transposeLetter (i + 1) 0 c]
        (A ++ n :: 0 :: c :: R) (A ++ c :: n :: 0 :: R) :=
      .cons A (0 :: R) n c t₁ (by simp)
    have t₃ : PassageWord n
        [transposeLetter (i + 1) n 0, transposeLetter i n c, transposeLetter (i + 1) 0 c]
        (A ++ n :: 0 :: c :: R) (A ++ c :: 0 :: n :: R) := by
      simpa using PassageWord.cons (n := n) (A ++ [c]) R n 0 (by simpa using t₂) (by simp)
    have t₄ : PassageWord n [transposeLetter (i + 1) n c, transposeLetter i n 0]
        (A ++ n :: 0 :: c :: R) (A ++ 0 :: c :: n :: R) := by
      have h₁ : PassageWord n [transposeLetter i n 0] (A ++ n :: 0 :: c :: R)
          (A ++ 0 :: n :: c :: R) := .cons A (c :: R) n 0 (.nil _) (by simp)
      have h₂ : PassageWord n [transposeLetter i n 0] (A ++ n :: 0 :: c :: R)
          ((A ++ [0]) ++ n :: c :: R) := by simpa using h₁
      simpa [i] using PassageWord.cons (A ++ [0]) R n c h₂ (by simp)
    -- the hexagon
    have hex : LabelsIso k n m (A ++ n :: 0 :: c :: R)
        [transposeLetter i 0 c, transposeLetter (i + 1) n c, transposeLetter i n 0]
        [transposeLetter (i + 1) n 0, transposeLetter i n c, transposeLetter (i + 1) 0 c] := by
      have hs := labelsIso_slide (k := k) (-1) (n - c) A R (a := n) (b := c) (a' := c) (b' := n)
        (z := 0) (.inl rfl) (m := m) (n := n) (by simpa using hl₀) le_rfl hcn hcn le_rfl
        (by simp; omega) (by simp; omega)
      have e : ((-1 : ℤˣ), i + 1, n - c) = transposeLetter (i + 1) n c := by
        simp [transposeLetter, hcn]
      have e' : ((-1 : ℤˣ), i, n - c) = transposeLetter i n c := by simp [transposeLetter, hcn]
      rw [e, e', leftwardWord_cons, leftwardWord_cons, leftwardWord_cons, leftwardWord_cons] at hs
      have h₁ := LabelsIso.congr_passage (u := [transposeLetter i 0 c]) hl₀ hb₀ t₁ hs
      have c₁ : LabelsIso k n m (A ++ n :: 0 :: c :: R)
          [transposeLetter (i + 1) c 0, transposeLetter (i + 1) 0 c] [] := by
        simpa using labelsIso_transpose (k := k) (n := n) (A ++ [n]) R 0 c (by simpa using hl₀)
          hcn (by simp)
      have h₀ := LabelsIso.congr (u := [transposeLetter i 0 c, transposeLetter (i + 1) n c,
        transposeLetter i n 0]) (v := []) hl₀ (wordLabels_nil _) c₁
      have c₂ := labelsIso_transpose (k := k) (n := n) A (n :: R) c 0 (by simpa using hl₀)
        (Nat.zero_le n) (by simp)
      have h₂ := LabelsIso.congr_passage (u := []) hl₀ hb₀ t₃ c₂
      exact ((by simpa using h₀ : LabelsIso k n m _ _ _).symm.trans
        (by simpa [leftwardWord] using h₁)).trans (by simpa [leftwardWord] using h₂)
    -- the far exchanges and the induction
    have f₁ := LabelsIso.congr_passage (u := rightwardWord 0 (i + 1) X) hl₀ hb₀ t₄
      (labelsIso_distant (k := k) (n := n) (m := m) _ (rightwardWord n (i + 1 + 1) C)
        [transposeLetter i 0 c] fun s hs t ht => by
          obtain rfl := List.mem_singleton.1 ht
          have := le_of_mem_rightwardWord hs
          refine .inr ?_
          simp only [transposeLetter]
          split <;> (simp; omega))
    have f₂ := LabelsIso.congr (u := rightwardWord 0 (i + 1) X ++ rightwardWord n (i + 1 + 1) C)
      (v := []) hl₀ (wordLabels_nil _) hex
    have ih := labelsIso_sort_pair hn t Z hZ C (A ++ [c]) (fun d hd => hC d (by simp [hd]))
      (by intro d hd; simp at hd; rcases hd with hd | rfl; exacts [hA d hd, hcn])
      (by simpa [hR] using hl₀)
    have f₃ := LabelsIso.congr_passage (u := []) hl₀ hb₀ t₂ (by simpa [hR] using ih :
      LabelsIso k n m (A ++ c :: n :: 0 :: R) (rightwardWord 0 (i + 1) X ++
        (rightwardWord n (i + 1 + 1) C ++ [transposeLetter (i + 1) n 0]))
        (rightwardWord n (i + 1) C ++ rightwardWord 0 (i + 1 + 1) Xt))
    have f₄ := LabelsIso.congr_passage (u := rightwardWord n (i + 1) C) hl₀ hb₀ t₁
      (labelsIso_distant (k := k) (n := n) (m := m) _ [transposeLetter i n c]
        (rightwardWord 0 (i + 1 + 1) Xt) fun s hs t ht => by
          obtain rfl := List.mem_singleton.1 hs
          have := le_of_mem_rightwardWord ht
          refine .inl ?_
          simp only [transposeLetter]
          split <;> (simp; omega))
    have e₁ : rightwardWord 0 i (c :: C ++ List.replicate (t + 1) n) =
        rightwardWord 0 (i + 1) X ++ [transposeLetter i 0 c] := by
      rw [List.cons_append, rightwardWord_cons]
    have e₂ : rightwardWord 0 (i + 1) (c :: C ++ List.replicate t n) =
        rightwardWord 0 (i + 1 + 1) Xt ++ [transposeLetter (i + 1) 0 c] := by
      rw [List.cons_append, rightwardWord_cons]
    rw [e₁, e₂, rightwardWord_cons, rightwardWord_cons,
      show A ++ n :: 0 :: (c :: C ++ List.replicate t n ++ Z) = A ++ n :: 0 :: c :: R by simp [hR]]
    have g₁ : LabelsIso k n m (A ++ n :: 0 :: c :: R)
        (rightwardWord 0 (i + 1) X ++ [transposeLetter i 0 c] ++
          (rightwardWord n (i + 1 + 1) C ++ [transposeLetter (i + 1) n c] ++
            [transposeLetter i n 0]))
        (rightwardWord 0 (i + 1) X ++ (rightwardWord n (i + 1 + 1) C ++
          [transposeLetter i 0 c, transposeLetter (i + 1) n c, transposeLetter i n 0])) := by
      simpa using f₁
    have g₂ : LabelsIso k n m (A ++ n :: 0 :: c :: R) _
        (rightwardWord 0 (i + 1) X ++ (rightwardWord n (i + 1 + 1) C ++
          [transposeLetter (i + 1) n 0, transposeLetter i n c, transposeLetter (i + 1) 0 c])) :=
      g₁.trans (by simpa using f₂)
    have g₃ : LabelsIso k n m (A ++ n :: 0 :: c :: R) _
        (rightwardWord n (i + 1) C ++ (rightwardWord 0 (i + 1 + 1) Xt ++
          [transposeLetter i n c, transposeLetter (i + 1) 0 c])) :=
      g₂.trans (by simpa using f₃)
    exact g₃.trans (by simpa using f₄)

/-- A swap of a label `0` or `n` with a neighbour keeps what is kept and what is passed. -/
theorem passedLabels_swap (c : ℕ) (P B : List ℕ) {a b : ℕ}
    (hext : a = 0 ∨ a = n ∨ b = 0 ∨ b = n) :
    passedLabels n c (P ++ b :: a :: B) = passedLabels n c (P ++ a :: b :: B) := by
  have hk : keptLabels n (P ++ b :: a :: B) = keptLabels n (P ++ a :: b :: B) := by
    rcases hext with h | h | h | h <;> simp [keptLabels, List.filter_cons, h]
  have hc : (P ++ b :: a :: B).count n = (P ++ a :: b :: B).count n :=
    ((List.Perm.swap a b B).append_left P).count_eq n
  simp [passedLabels, hk, hc]

/-- **Sorting absorbs a transposition.** -/
theorem labelsIso_sortWord_transpose (hn : 0 < n) : ∀ (P A B : List ℕ) (a b : ℕ),
    (a = 0 ∨ a = n ∨ b = 0 ∨ b = n) → (A ++ (P ++ a :: b :: B)).length = m →
    (∀ c ∈ A ++ (P ++ a :: b :: B), c ≤ n) →
    LabelsIso k n m (A ++ (P ++ a :: b :: B))
      (sortWord n A.length (P ++ b :: a :: B) ++ [transposeLetter (A.length + P.length) a b])
      (sortWord n A.length (P ++ a :: b :: B))
  | c :: P, A, B, a, b, hext, hl, hb => by
    have ih := labelsIso_sortWord_transpose hn P (A ++ [c]) B a b hext (by simpa using hl)
      (by simpa using hb)
    simp only [List.cons_append, sortWord, passedLabels_swap c P B hext]
    have h₁ := LabelsIso.congr (u := rightwardWord c A.length (passedLabels n c (P ++ a :: b :: B)))
      (v := []) hl (wordLabels_nil _) (by
        simpa [add_assoc, add_comm, add_left_comm] using ih :
      LabelsIso k n m (A ++ c :: (P ++ a :: b :: B))
        (sortWord n (A.length + 1) (P ++ b :: a :: B) ++
          [transposeLetter (A.length + (P.length + 1)) a b])
        (sortWord n (A.length + 1) (P ++ a :: b :: B)))
    simpa [add_comm, add_left_comm, add_assoc] using h₁
  | [], A, B, a, b, hext, hl, hb => by
    set i := A.length
    simp only [List.nil_append, List.length_nil, add_zero, sortWord] at *
    set S := sortedLabels n B
    set K := sortWord n (i + 1 + 1) B
    -- the transposition passes the part beyond it
    have hK : PassageWord n K (A ++ a :: b :: B) (A ++ a :: b :: S) := by
      simpa [K, i, add_assoc] using passageWord_sortWord hn (A ++ [a, b]) B
    have hlS : (A ++ a :: b :: S).length = m := hK.perm.length_eq.trans hl
    have hbS : ∀ c ∈ A ++ a :: b :: S, c ≤ n := fun c hc => hb c (hK.perm.mem_iff.1 hc)
    have far : LabelsIso k n m (A ++ a :: b :: B) (K ++ [transposeLetter i a b])
        ([transposeLetter i a b] ++ K) := by
      refine labelsIso_distant _ [transposeLetter i a b] K fun s hs t ht => .inl ?_
      obtain rfl := List.mem_singleton.1 hs
      have := le_of_mem_sortWord ht
      simp only [transposeLetter]
      split <;> (simp; omega)
    have moved := LabelsIso.congr
      (u := rightwardWord b i (passedLabels n b (a :: B)) ++
        rightwardWord a (i + 1) (passedLabels n a B))
      (v := []) hl (wordLabels_nil _) far
    suffices core : LabelsIso k n m (A ++ a :: b :: S)
        (rightwardWord b i (passedLabels n b (a :: B)) ++
          (rightwardWord a (i + 1) (passedLabels n a B) ++ [transposeLetter i a b]))
        (rightwardWord a i (passedLabels n a (b :: B)) ++
          rightwardWord b (i + 1) (passedLabels n b B)) by
      have hfin := LabelsIso.congr_passage (u := []) hl hb hK core
      have h₁ : LabelsIso k n m (A ++ a :: b :: B)
          (rightwardWord b i (passedLabels n b (a :: B)) ++
            (rightwardWord a (i + 1) (passedLabels n a B) ++ K) ++ [transposeLetter i a b])
          (rightwardWord b i (passedLabels n b (a :: B)) ++
            (rightwardWord a (i + 1) (passedLabels n a B) ++ (transposeLetter i a b :: K))) := by
        simpa using moved
      exact h₁.trans (by simpa using hfin)
    by_cases hab : a = b
    · subst hab
      have hT : transposeLetter i a a = ((-1 : ℤˣ), i, 0) := by simp [transposeLetter]
      have := LabelsIso.congr (u := rightwardWord a i (passedLabels n a (a :: B)) ++
        rightwardWord a (i + 1) (passedLabels n a B)) (v := []) hlS (wordLabels_nil _)
        (labelsIso_zero (k := k) (n := n) (m := m) _ (-1) i)
      rw [hT]
      simpa using this
    by_cases ha : a = 0 ∨ a = n
    · by_cases hbx : b = 0 ∨ b = n
      · -- both labels are `0` or `n`
        have hC : ∀ c ∈ keptLabels n B, c ≤ n := fun c hc =>
          hb c (by simp [List.mem_of_mem_filter hc])
        have hA : ∀ c ∈ A, c ≤ n := fun c hc => hb c (by simp [hc])
        have hZ : ∀ c ∈ List.replicate (B.count 0) 0, c ≤ n := fun c hc => by
          simp [(List.mem_replicate.1 hc).2]
        have pair := labelsIso_sort_pair (k := k) (m := m) hn (B.count n)
          (List.replicate (B.count 0) 0) hZ (keptLabels n B) A hC hA
        have hS : S = keptLabels n B ++ List.replicate (B.count n) n ++
          List.replicate (B.count 0) 0 := rfl
        rcases ha with rfl | rfl
        · obtain rfl : b = n := by rcases hbx with h | h <;> [exact absurd h.symm hab; exact h]
          -- `0`, `n`: the pair the other way round
          have t₁ : PassageWord b [transposeLetter i 0 b] (A ++ 0 :: b :: S) (A ++ b :: 0 :: S) :=
            .cons A S 0 b (.nil _) (by simp)
          have h₁ := LabelsIso.congr_passage (u := []) hlS hbS t₁
            (pair (by rw [← hS]; simpa using hlS)).symm
          have h₂ := LabelsIso.congr
            (u := rightwardWord 0 i (keptLabels b B ++ List.replicate (B.count b + 1) b) ++
              rightwardWord b (i + 1) (keptLabels b B)) (v := []) hlS (wordLabels_nil _)
            (labelsIso_transpose (k := k) (n := b) A S 0 b hlS le_rfl (by simp))
          simp only [passedLabels, keptLabels, List.filter_cons] at *
          simp [hn.ne'] at *
          refine LabelsIso.trans ?_ (by simpa [List.replicate_succ] using h₂)
          simpa [hS, List.replicate_succ] using h₁
        · obtain rfl : b = 0 := by rcases hbx with h | h <;> [exact h; exact absurd h.symm hab]
          have h₁ := pair (by rw [← hS]; simpa using hlS)
          simp only [passedLabels, keptLabels, List.filter_cons] at *
          simp [hn.ne', hS, List.replicate_succ] at *
          exact h₁
      · -- only the first label is `0` or `n`
        have e₁ : passedLabels n b (a :: B) = [] := by simp [passedLabels, not_or.1 hbx]
        have e₂ : passedLabels n b B = [] := by simp [passedLabels, not_or.1 hbx]
        have e₃ : passedLabels n a (b :: B) = b :: passedLabels n a B := by
          simp only [passedLabels]
          rcases ha with rfl | rfl <;>
            simp [keptLabels, not_or.1 hbx, hn.ne', List.count_cons_of_ne]
        rw [e₁, e₂, e₃, rightwardWord_cons]
        simpa [rightwardWord] using LabelsIso.refl _ _
    · -- only the second label is `0` or `n`
      have hbx : b = 0 ∨ b = n := by tauto
      have e₁ : passedLabels n a (b :: B) = [] := by simp [passedLabels, not_or.1 ha]
      have e₂ : passedLabels n a B = [] := by simp [passedLabels, not_or.1 ha]
      have e₃ : passedLabels n b (a :: B) = a :: passedLabels n b B := by
        simp only [passedLabels]
        rcases hbx with rfl | rfl <;>
          simp [keptLabels, not_or.1 ha, hn.ne', List.count_cons_of_ne]
      have := LabelsIso.congr (u := rightwardWord b (i + 1) (passedLabels n b B)) (v := []) hlS
        (wordLabels_nil _) (labelsIso_transpose (k := k) (n := n) A S a b hlS
          (hbS b (by simp)) (by tauto))
      rw [e₁, e₂, e₃, rightwardWord_cons]
      simpa [rightwardWord] using this

/-- **Sorting absorbs a passage word.** -/
theorem PassageWord.labelsIso_sortWord (hn : 0 < n) {w : List (ℤˣ × ℕ × ℕ)} {l l' : List ℕ}
    (h : PassageWord n w l l') (hl : l.length = m) (hb : ∀ c ∈ l, c ≤ n) :
    LabelsIso k n m l (sortWord n 0 l' ++ w) (sortWord n 0 l) := by
  induction h with
  | nil l => simpa using LabelsIso.refl l (sortWord n 0 l)
  | @cons w l A B a b h hext ih =>
    have hT := labelsIso_sortWord_transpose (k := k) (m := m) hn A [] B a b hext
      (h.perm.length_eq.trans hl) fun c hc => hb c (h.perm.mem_iff.1 hc)
    have := LabelsIso.congr_passage (u := []) hl hb h (by simpa using hT :
      LabelsIso k n m (A ++ a :: b :: B) (sortWord n 0 (A ++ b :: a :: B) ++
        [transposeLetter A.length a b]) (sortWord n 0 (A ++ a :: b :: B)))
    exact LabelsIso.trans (by simpa using this) (ih hl hb)

/-- **Coherence.**  Two passage words with the same ends are isomorphic. -/
theorem PassageWord.labelsIso (hn : 0 < n) {w w' : List (ℤˣ × ℕ × ℕ)} {l l' : List ℕ}
    (h : PassageWord n w l l') (h' : PassageWord n w' l l') (hl : l.length = m)
    (hb : ∀ c ∈ l, c ≤ n) : LabelsIso k n m l w w' := by
  have hl' : l'.length = m := h.perm.length_eq.trans hl
  have hb' : ∀ c ∈ l', c ≤ n := fun c hc => hb c (h.perm.mem_iff.1 hc)
  obtain ⟨v, -, hv⟩ := (by simpa using passageWord_sortWord hn [] l' :
    PassageWord n (sortWord n 0 l') l' (sortedLabels n l')).exists_inverse (k := k) hl' hb'
  have key : ∀ {x : List (ℤˣ × ℕ × ℕ)}, PassageWord n x l l' →
      LabelsIso k n m l x (v ++ sortWord n 0 l) := fun {x} hx => by
    have h₁ := LabelsIso.congr_passage (u := []) hl hb hx hv.symm
    have h₂ := LabelsIso.congr (u := v) (v := []) hl (wordLabels_nil _)
      (hx.labelsIso_sortWord (k := k) hn hl hb)
    exact (by simpa using h₁ : LabelsIso k n m l x (v ++ (sortWord n 0 l' ++ x))).trans
      (by simpa using h₂)
  exact (key h).trans (key h').symm

/-- **A rung slides through a passage.**  With `z` one of `0`, `n`, a rung after the passage of
`z` past the labels `cs` and two more is the passage after the rung. -/
theorem labelsIso_slide_leftward (σ : ℤˣ) (r : ℕ) {a b a' b' z : ℕ} (hz : z = 0 ∨ z = n)
    (A cs ds B : List ℕ) (hl : (A ++ cs ++ a :: b :: ds ++ z :: B).length = m)
    (hbd : ∀ c ∈ A ++ cs ++ a :: b :: ds ++ z :: B, c ≤ n) (han : a' ≤ n) (hbn : b' ≤ n)
    (ha : (a' : ℤ) = a + σ * r) (hb : (b' : ℤ) = b - σ * r) :
    LabelsIso k n m (A ++ cs ++ a :: b :: ds ++ z :: B)
      ((σ, A.length + cs.length + 1, r) :: leftwardWord z A.length (cs ++ a :: b :: ds))
      (leftwardWord z A.length (cs ++ a' :: b' :: ds) ++ [(σ, A.length + cs.length, r)]) := by
  have split : ∀ (cs : List ℕ) (i x y : ℕ), leftwardWord z i (cs ++ x :: y :: ds) =
      leftwardWord z i cs ++ (leftwardWord z (i + cs.length) [x, y] ++
        leftwardWord z (i + cs.length + 2) ds) := by
    intro cs i x y
    simp [leftwardWord, List.mapIdx_append, List.mapIdx_cons, add_assoc, add_comm,
      add_left_comm]
  have mem : ∀ {cs : List ℕ} {i : ℕ} {e : ℤˣ × ℕ × ℕ}, e ∈ leftwardWord z i cs →
      i ≤ e.2.1 ∧ e.2.1 < i + cs.length := by
    intro cs i e he
    obtain ⟨t, ht, rfl⟩ := List.mem_mapIdx.1 he
    simp only [transposeLetter]
    split <;> simp [ht]
  rw [split, split]
  set i := A.length
  set j := i + cs.length
  set L₁ := leftwardWord z i cs
  set L₂ := leftwardWord z (j + 2) ds
  have p₂ : PassageWord n L₂ (A ++ cs ++ a :: b :: ds ++ z :: B)
      (A ++ cs ++ a :: b :: z :: (ds ++ B)) := by
    simpa [L₂, j, i, add_assoc] using PassageWord.leftward hz (A ++ cs ++ [a, b]) ds B
  have p₁ : PassageWord n (leftwardWord z j [a, b] ++ L₂) (A ++ cs ++ a :: b :: ds ++ z :: B)
      (A ++ cs ++ z :: a :: b :: (ds ++ B)) :=
    p₂.append (by simpa [j, i] using PassageWord.leftward hz (A ++ cs) [a, b] (ds ++ B))
  have f₁ := LabelsIso.congr_passage (u := []) hl hbd p₁
    (labelsIso_distant (k := k) (n := n) (m := m) _ L₁ [(σ, j + 1, r)] fun s hs t ht => by
      obtain rfl := List.mem_singleton.1 ht
      have := mem hs
      exact .inl (by simp only [j]; omega))
  have slide := labelsIso_slide (k := k) (n := n) (m := m) σ r (A ++ cs) (ds ++ B) hz
    (p₂.perm.length_eq.trans hl) (hbd a (by simp)) (hbd b (by simp)) han hbn ha hb
  simp only [List.length_append] at slide
  have f₂ := LabelsIso.congr_passage (u := L₁) hl hbd p₂ slide
  have f₃ := LabelsIso.congr (u := L₁ ++ leftwardWord z j [a', b']) (v := []) hl (wordLabels_nil _)
    (labelsIso_distant (k := k) (n := n) (m := m) (A ++ cs ++ a :: b :: ds ++ z :: B) L₂
      [(σ, j, r)] fun s hs t ht => by
        obtain rfl := List.mem_singleton.1 ht
        have := mem hs
        exact .inr this.1)
  have g₁ : LabelsIso k n m (A ++ cs ++ a :: b :: ds ++ z :: B)
      ((σ, j + 1, r) :: (L₁ ++ (leftwardWord z j [a, b] ++ L₂)))
      (L₁ ++ ((σ, j + 1, r) :: leftwardWord z j [a, b] ++ L₂)) := by
    simpa using f₁
  have g₂ : LabelsIso k n m (A ++ cs ++ a :: b :: ds ++ z :: B) _
      (L₁ ++ (leftwardWord z j [a', b'] ++ ((σ, j, r) :: L₂))) := g₁.trans (by simpa using f₂)
  exact g₂.trans (by simpa using f₃)

end FoamCat

end
