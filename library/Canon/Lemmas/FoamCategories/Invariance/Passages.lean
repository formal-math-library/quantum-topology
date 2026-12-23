/-
A label `0` or `n` that passes a run of labels and comes back, and the two zig-zags.
-/
import Canon.Lemmas.FoamCategories.Invariance.GlExtremal

/-!
# Passages and zig-zags as words

* `FoamCat.HasFactorialMultiplicity.insertPassage`: a label `0` or `n` that passes a run of
  labels and comes back may be inserted.
* `FoamCat.HasFactorialMultiplicity.moveRight`, `FoamCat.HasFactorialMultiplicity.moveLeft`: a
  letter moves past letters of the opposite sign at other nodes.
* `FoamCat.hasFactorialMultiplicity_zigzag`, `FoamCat.hasFactorialMultiplicity_zagzig`: the words
  of a cup followed by a cap on the other side of a strand.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup

noncomputable section

namespace FoamCat

variable {k : Type u} [Field k] {m n : ℕ} {lam : Fin m → ℤ}

/-- The word of a leftward passage past one more label. -/
theorem leftwardWord_cons (z i c : ℕ) (cs : List ℕ) :
    leftwardWord z i (c :: cs) = transposeLetter i c z :: leftwardWord z (i + 1) cs := by
  simp [leftwardWord, List.mapIdx_cons, add_comm, add_left_comm]

/-- The word of a rightward passage past one more label. -/
theorem rightwardWord_cons (z i c : ℕ) (cs : List ℕ) :
    rightwardWord z i (c :: cs) = rightwardWord z (i + 1) cs ++ [transposeLetter i z c] := by
  simp [rightwardWord, List.mapIdx_cons, add_comm, add_left_comm]

/-- The letters of a leftward passage of the label `0` lower. -/
theorem sign_of_mem_leftwardWord_zero {i : ℕ} {cs : List ℕ} {e : ℤˣ × ℕ × ℕ}
    (h : e ∈ leftwardWord 0 i cs) : e.1 = -1 ∧ i ≤ e.2.1 := by
  obtain ⟨t, ht, rfl⟩ := List.mem_mapIdx.1 h
  simp [transposeLetter]

/-- The letters of a rightward passage of the label `0` raise. -/
theorem sign_of_mem_rightwardWord_zero {i : ℕ} {cs : List ℕ} {e : ℤˣ × ℕ × ℕ}
    (h : e ∈ rightwardWord 0 i cs) : (e.1 = 1 ∨ e.2.2 = 0) ∧ i ≤ e.2.1 := by
  obtain ⟨t, ht, rfl⟩ := List.mem_mapIdx.1 (List.mem_reverse.1 h)
  rcases Nat.eq_zero_or_pos cs[t] with hc | hc
  · simp [transposeLetter, hc]
  · simp [transposeLetter, Nat.ne_of_gt hc]

namespace HasFactorialMultiplicity

/-- **A passage.**  Where the labels after `u` are `A ++ cs ++ z :: B` with `z` one of `0`, `n`,
the label `z` may pass `cs` leftwards and come back. -/
theorem insertPassage (h0 : UnitSurvives k n lam) {l : List ℕ} (hl : l.length = m)
    (hlam : lam = fun i : Fin m => ((l.getD i 0 : ℕ) : ℤ)) {z : ℕ} (hz : z = 0 ∨ z = n) :
    ∀ (A cs B : List ℕ) (p u : List (ℤˣ × ℕ × ℕ)), (∀ c ∈ cs, c ≤ n) →
      wordLabels n u l = some (A ++ cs ++ z :: B) →
      HasFactorialMultiplicity k n lam (p ++ u) →
      HasFactorialMultiplicity k n lam
        (p ++ rightwardWord z A.length cs ++ leftwardWord z A.length cs ++ u)
  | A, [], B, p, u, _, _, h => by simpa [leftwardWord, rightwardWord] using h
  | A, c :: cs, B, p, u, hcs, hu, h => by
    have hzn : z ≤ n := by omega
    have ih := insertPassage h0 hl hlam hz (A ++ [c]) cs B p u
      (fun d hd => hcs d (by simp [hd])) (by simpa using hu) h
    have hafter : wordLabels n (leftwardWord z (A ++ [c]).length cs ++ u) l =
        some ((A ++ [c]) ++ z :: cs ++ B) := by
      rw [wordLabels_append, hu, Option.bind_some,
        ← wordLabels_leftwardWord z hzn (A ++ [c]) cs B fun d hd => hcs d (by simp [hd])]
      simp
    obtain ⟨-, hlen⟩ := weight_of_wordLabels hl hafter
    simp at hlen
    have hwt := wordAct_plainWord_nodeWord (lam := lam) _ hl hlam hafter
    have := insertTranspose h0 (p ++ rightwardWord z (A ++ [c]).length cs)
      (leftwardWord z (A ++ [c]).length cs ++ u) (i := A.length) (c := c) (d := z) (by omega) hzn
      (by omega) (by rw [hwt]; simp [List.getD_eq_getElem?_getD])
      (by rw [hwt]; simp [List.getD_eq_getElem?_getD]) (by simpa using ih)
    simpa [leftwardWord_cons, rightwardWord_cons] using this

/-- A letter moves rightwards past letters of the opposite sign at other nodes. -/
theorem moveRight (x : ℤˣ × ℕ × ℕ) : ∀ (ys p v : List (ℤˣ × ℕ × ℕ)),
    (∀ y ∈ ys, x.2.1 ≠ y.2.1 ∧ (x.1 = -y.1 ∨ x.2.2 = 0 ∨ y.2.2 = 0)) →
    HasFactorialMultiplicity k n lam (p ++ x :: (ys ++ v)) →
    HasFactorialMultiplicity k n lam (p ++ (ys ++ x :: v))
  | [], p, v, _, h => h
  | y :: ys, p, v, hys, h => by
    have h₁ := commute p (ys ++ v) (hys y (by simp)).1 (hys y (by simp)).2 (by simpa using h)
    have h₂ := moveRight x ys (p ++ [y]) v (fun z hz => hys z (by simp [hz])) (by simpa using h₁)
    simpa using h₂

/-- A letter moves leftwards past letters of the opposite sign at other nodes. -/
theorem moveLeft (x : ℤˣ × ℕ × ℕ) : ∀ (ys p v : List (ℤˣ × ℕ × ℕ)),
    (∀ y ∈ ys, x.2.1 ≠ y.2.1 ∧ (x.1 = -y.1 ∨ x.2.2 = 0 ∨ y.2.2 = 0)) →
    HasFactorialMultiplicity k n lam (p ++ (ys ++ x :: v)) →
    HasFactorialMultiplicity k n lam (p ++ x :: (ys ++ v))
  | [], p, v, _, h => h
  | y :: ys, p, v, hys, h => by
    have h₂ := moveLeft x ys (p ++ [y]) v (fun z hz => hys z (by simp [hz])) (by simpa using h)
    have hy := hys y (by simp)
    have h₁ := commute p (ys ++ v) (x := y) (y := x) hy.1.symm
      (hy.2.imp (fun e => by rw [e, neg_neg]) Or.symm) (by simpa using h₂)
    simpa using h₁

end HasFactorialMultiplicity

variable {s : ℕ}

/-- The label of a reversed strand is the complement. -/
theorem Strand.label_reverse (x : Strand n) :
    x.reverse.label = n - x.label ∧ 0 < x.label ∧ x.label < n := by
  have := x.colour_lt
  have := x.colour_pos
  cases hx : x.forward <;> simp [Strand.label, hx] <;> omega

/-- The labels of the object of a word with a spare pair `n`, `0`. -/
theorem stageObject_eq {p q : List (Strand n)} {y : Strand n} {j : ℕ}
    (hj : s - (p.length + q.length + 1) / 2 = j + 1) :
    stageObject s (p ++ [y] ++ q) =
      p.map Strand.label ++ y.label :: q.map Strand.label ++
        (List.replicate (j + 1) n ++ List.replicate (j + 1) 0) := by
  have : s - (p.length + (q.length + 1)) / 2 = j + 1 := by omega
  simp [stageObject, this]

/-- The two passages that both zig-zags share. -/
theorem hasFactorialMultiplicity_passages {p q : List (Strand n)} {y : Strand n} {j : ℕ}
    (hj : s - (p.length + q.length + 1) / 2 = j + 1)
    (he : Even (p.length + q.length + 1)) (hs : p.length + q.length + 1 ≤ 2 * s)
    {v : List (ℤˣ × ℕ × ℕ)}
    (hv : v = leftwardWord 0 (p.length + 2) (q.map Strand.label ++ List.replicate j n) ++
      leftwardWord n (p.length + 1) (q.map Strand.label))
    (h0 : UnitSurvives k n (stageWeight s (p ++ [y] ++ q))) :
    wordLabels n v (stageObject s (p ++ [y] ++ q)) =
        some (p.map Strand.label ++ [y.label, n, 0] ++
          (q.map Strand.label ++ List.replicate j n ++ List.replicate j 0)) ∧
      HasFactorialMultiplicity k n (stageWeight s (p ++ [y] ++ q))
        ((rightwardWord n (p.length + 1) (q.map Strand.label) ++
          rightwardWord 0 (p.length + 2) (q.map Strand.label ++ List.replicate j n)) ++ v) := by
  have hl : (stageObject s (p ++ [y] ++ q)).length = 2 * s :=
    length_stageObject (by simpa [add_comm, add_left_comm, add_assoc] using he) (by simp; omega)
  set P := p.map Strand.label
  set Q := q.map Strand.label
  have hP : P.length = p.length := by simp [P]
  have hQ : ∀ c ∈ Q, c ≤ n := fun c hc => le_of_mem_labels_append q 0 c
      (by simp [Q] at hc ⊢; exact hc)
  have start : stageObject s (p ++ [y] ++ q) =
      (P ++ [y.label]) ++ Q ++ n :: (List.replicate j n ++ 0 :: List.replicate j 0) := by
    rw [stageObject_eq hj]
    simp [P, Q, List.replicate_succ]
  have h₁ : wordLabels n (leftwardWord n (p.length + 1) Q) (stageObject s (p ++ [y] ++ q)) =
      some ((P ++ [y.label, n]) ++ (Q ++ List.replicate j n) ++ 0 :: List.replicate j 0) := by
    rw [start]
    have := wordLabels_leftwardWord n le_rfl (P ++ [y.label]) Q
      (List.replicate j n ++ 0 :: List.replicate j 0) hQ
    simpa [hP] using this
  have h₂ : wordLabels n v (stageObject s (p ++ [y] ++ q)) =
      some (P ++ [y.label, n, 0] ++ (Q ++ List.replicate j n ++ List.replicate j 0)) := by
    rw [hv, wordLabels_append, h₁, Option.bind_some]
    have := wordLabels_leftwardWord 0 (Nat.zero_le n) (P ++ [y.label, n]) (Q ++ List.replicate j n)
      (List.replicate j 0) (le_of_mem_labels_append q j)
    simpa [hP] using this
  refine ⟨h₂, ?_⟩
  have a₁ := HasFactorialMultiplicity.insertPassage h0 hl rfl (Or.inr rfl) (P ++ [y.label]) Q
    (List.replicate j n ++ 0 :: List.replicate j 0) [] [] hQ (by rw [wordLabels_nil, start])
    (hasFactorialMultiplicity_nil n _)
  have a₂ := HasFactorialMultiplicity.insertPassage h0 hl rfl (Or.inl rfl) (P ++ [y.label, n])
    (Q ++ List.replicate j n) (List.replicate j 0) (rightwardWord n (p.length + 1) Q)
    (leftwardWord n (p.length + 1) Q) (le_of_mem_labels_append q j) h₁
    (by simpa [hP] using a₁)
  simpa [hv, hP] using a₂

/-- A pair of transpositions at labels given by the word before it. -/
theorem HasFactorialMultiplicity.insertTranspose_labels (h0 : UnitSurvives k n lam) {l : List ℕ}
    (hl : l.length = m) (hlam : lam = fun i : Fin m => ((l.getD i 0 : ℕ) : ℤ))
    (p v : List (ℤˣ × ℕ × ℕ)) {A B : List ℕ} {c d : ℕ} (hd : d ≤ n)
    (hext : c = 0 ∨ c = n ∨ d = 0 ∨ d = n) (hv : wordLabels n v l = some (A ++ c :: d :: B))
    (h : HasFactorialMultiplicity k n lam (p ++ v)) :
    HasFactorialMultiplicity k n lam
      (p ++ transposeLetter A.length d c :: transposeLetter A.length c d :: v) := by
  obtain ⟨-, hlen⟩ := weight_of_wordLabels hl hv
  simp at hlen
  have hwt := wordAct_plainWord_nodeWord (lam := lam) _ hl hlam hv
  exact insertTranspose h0 p v (by omega) hd hext
    (by rw [hwt]; simp [List.getD_eq_getElem?_getD])
    (by rw [hwt]; simp [List.getD_eq_getElem?_getD]) h

/-- The word of a cup opened before a strand and closed after it. -/
theorem hasFactorialMultiplicity_zigzag (p q : List (Strand n)) (x : Strand n)
    (he : Even (p.length + q.length + 1)) (hs : p.length + q.length + 3 ≤ 2 * s)
    (h0 : UnitSurvives k n (stageWeight s (p ++ [x] ++ q))) :
    HasFactorialMultiplicity k n (stageWeight s (p ++ [x] ++ q))
      (capWord s (p ++ [x]) x q ++ cupWord s p x (x :: q)) := by
  obtain ⟨j, hj⟩ : ∃ j, s - (p.length + q.length + 1) / 2 = j + 1 :=
    ⟨s - (p.length + q.length + 1) / 2 - 1, by obtain ⟨t, ht⟩ := he; omega⟩
  have hl : (stageObject s (p ++ [x] ++ q)).length = 2 * s :=
    length_stageObject (by simpa [add_comm, add_left_comm, add_assoc] using he) (by simp; omega)
  obtain ⟨hvl, h₀⟩ := hasFactorialMultiplicity_passages (k := k) (y := x) hj he (by omega) rfl h0
  set P := p.map Strand.label
  set Q := q.map Strand.label
  set a := x.label
  obtain ⟨-, ha₀, han⟩ := Strand.label_reverse x
  have hP : P.length = p.length := by simp [P]
  set Rn := rightwardWord n (p.length + 1) Q
  set R0 := rightwardWord 0 (p.length + 2) (Q ++ List.replicate j n)
  set L0 := leftwardWord 0 (p.length + 2) (Q ++ List.replicate j n)
  set Ln := leftwardWord n (p.length + 1) Q
  have t₁ : transposeLetter p.length a n = (1, p.length, n - a) := if_neg (by omega)
  have t₂ : transposeLetter p.length n a = (-1, p.length, n - a) := if_pos han.le
  have t₃ : transposeLetter (p.length + 1) a 0 = (-1, p.length + 1, a) := by
    simp [transposeLetter]
  have t₄ : transposeLetter (p.length + 1) 0 a = (1, p.length + 1, a) := by
    simp [transposeLetter, show ¬ a = 0 from ha₀.ne']
  have h₁ := HasFactorialMultiplicity.insertTranspose_labels h0 hl rfl (Rn ++ R0) (L0 ++ Ln)
    (A := P) (B := 0 :: (Q ++ List.replicate j n ++ List.replicate j 0)) (c := a) (d := n) le_rfl
    (Or.inr (Or.inr (Or.inr rfl))) (by simpa using hvl) h₀
  rw [hP, t₁, t₂] at h₁
  have hvl₁ : wordLabels n ((1, p.length, n - a) :: (L0 ++ Ln)) (stageObject s (p ++ [x] ++ q)) =
      some ((P ++ [n]) ++ a :: 0 :: (Q ++ List.replicate j n ++ List.replicate j 0)) := by
    rw [wordLabels_cons, hvl, Option.bind_some, ← t₁, ← hP,
      show P ++ [a, n, 0] ++ (Q ++ List.replicate j n ++ List.replicate j 0) = P ++ a :: n :: 0 ::
          (Q ++ List.replicate j n ++ List.replicate j 0) by simp,
      show P ++ [n] ++ a :: 0 :: (Q ++ List.replicate j n ++ List.replicate j 0) = P ++ n :: a ::
          0 :: (Q ++ List.replicate j n ++ List.replicate j 0) by simp]
    exact rungLabels_transposeLetter P (0 :: (Q ++ List.replicate j n ++ List.replicate j 0)) a n
        han.le le_rfl
  have h₂ := HasFactorialMultiplicity.insertTranspose_labels h0 hl rfl
    ((Rn ++ R0) ++ [(-1, p.length, n - a)]) ((1, p.length, n - a) :: (L0 ++ Ln))
    (Nat.zero_le n) (by simp) hvl₁ (by simpa using h₁)
  simp only [List.length_append, List.length_singleton, hP, t₃, t₄] at h₂
  have h₃ := HasFactorialMultiplicity.commute (Rn ++ R0)
    ((-1, p.length + 1, a) :: (1, p.length, n - a) :: (L0 ++ Ln)) (by simp) (by simp)
    (by simpa using h₂ : HasFactorialMultiplicity k n _ ((Rn ++ R0) ++ (-1, p.length, n - a) ::
      (1, p.length + 1, a) :: (-1, p.length + 1, a) :: (1, p.length, n - a) :: (L0 ++ Ln)))
  have h₄ := HasFactorialMultiplicity.moveRight (1, p.length, n - a) L0
    ((Rn ++ R0) ++ [(1, p.length + 1, a), (-1, p.length, n - a), (-1, p.length + 1, a)]) Ln
    (fun y hy => by
      obtain ⟨hy₁, hy₂⟩ := sign_of_mem_leftwardWord_zero hy
      exact ⟨by show p.length ≠ _; omega, Or.inl (by simp [hy₁])⟩) (by simpa using h₃)
  have hk₁ : s - (p.length + 1 + q.length) / 2 - 1 = j := by omega
  have hk₂ : s - (p.length + (q.length + 1)) / 2 - 1 = j := by omega
  have hk₃ : s - (p.length + (1 + q.length)) / 2 - 1 = j := by omega
  simpa [capWord, cupWord, hk₁, hk₂, hk₃, leftwardWord_cons, t₁, t₃, Rn, R0, L0, Ln, P, Q, a,
    add_assoc] using h₄

/-- The word of a cup opened after a strand and closed before it. -/
theorem hasFactorialMultiplicity_zagzig (p q : List (Strand n)) (x : Strand n)
    (he : Even (p.length + q.length + 1)) (hs : p.length + q.length + 3 ≤ 2 * s)
    (h0 : UnitSurvives k n (stageWeight s (p ++ [x.reverse] ++ q))) :
    HasFactorialMultiplicity k n (stageWeight s (p ++ [x.reverse] ++ q))
      (capWord s p x (x.reverse :: q) ++ cupWord s (p ++ [x.reverse]) x q) := by
  obtain ⟨j, hj⟩ : ∃ j, s - (p.length + q.length + 1) / 2 = j + 1 :=
    ⟨s - (p.length + q.length + 1) / 2 - 1, by obtain ⟨t, ht⟩ := he; omega⟩
  have hl : (stageObject s (p ++ [x.reverse] ++ q)).length = 2 * s :=
    length_stageObject (by simpa [add_comm, add_left_comm, add_assoc] using he) (by simp; omega)
  obtain ⟨hvl, h₀⟩ := hasFactorialMultiplicity_passages (k := k) (y := x.reverse) hj he (by omega)
    rfl h0
  set P := p.map Strand.label
  set Q := q.map Strand.label
  set a := x.label
  obtain ⟨hb, ha₀, han⟩ := Strand.label_reverse x
  set b := x.reverse.label with hbdef
  have hP : P.length = p.length := by simp [P]
  set Rn := rightwardWord n (p.length + 1) Q
  set R0 := rightwardWord 0 (p.length + 2) (Q ++ List.replicate j n)
  set L0 := leftwardWord 0 (p.length + 2) (Q ++ List.replicate j n)
  set Ln := leftwardWord n (p.length + 1) Q
  have t₁ : transposeLetter p.length b n = (1, p.length, a) := by
    rw [transposeLetter, if_neg (by omega)]
    congr; omega
  have t₂ : transposeLetter p.length n b = (-1, p.length, a) := by
    rw [transposeLetter, if_pos (by omega)]
    congr; omega
  have t₃ : transposeLetter (p.length + 1) b 0 = (-1, p.length + 1, n - a) := by
    simp [transposeLetter, hb, a]
  have t₄ : transposeLetter (p.length + 1) 0 b = (1, p.length + 1, n - a) := by
    rw [transposeLetter, if_neg (by omega)]
    simp [hb, a]
  have h₁ := HasFactorialMultiplicity.insertTranspose_labels h0 hl rfl (Rn ++ R0) (L0 ++ Ln)
    (A := P) (B := 0 :: (Q ++ List.replicate j n ++ List.replicate j 0)) (c := b) (d := n) le_rfl
    (Or.inr (Or.inr (Or.inr rfl))) (by simpa using hvl) h₀
  rw [hP, t₁, t₂] at h₁
  have hvl₁ : wordLabels n ((1, p.length, a) :: (L0 ++ Ln))
      (stageObject s (p ++ [x.reverse] ++ q)) =
      some ((P ++ [n]) ++ b :: 0 :: (Q ++ List.replicate j n ++ List.replicate j 0)) := by
    rw [wordLabels_cons, hvl, Option.bind_some, ← t₁, ← hP,
      show P ++ [b, n, 0] ++ (Q ++ List.replicate j n ++ List.replicate j 0) = P ++ b :: n :: 0 ::
          (Q ++ List.replicate j n ++ List.replicate j 0) by simp,
      show P ++ [n] ++ b :: 0 :: (Q ++ List.replicate j n ++ List.replicate j 0) = P ++ n :: b ::
          0 :: (Q ++ List.replicate j n ++ List.replicate j 0) by simp]
    exact rungLabels_transposeLetter P (0 :: (Q ++ List.replicate j n ++ List.replicate j 0)) b n
        (by omega) le_rfl
  have h₂ := HasFactorialMultiplicity.insertTranspose_labels h0 hl rfl
    ((Rn ++ R0) ++ [(-1, p.length, a)]) ((1, p.length, a) :: (L0 ++ Ln))
    (Nat.zero_le n) (by simp) hvl₁ (by simpa using h₁)
  simp only [List.length_append, List.length_singleton, hP, t₃, t₄] at h₂
  have h₃ := HasFactorialMultiplicity.commute
    ((Rn ++ R0) ++ [(-1, p.length, a), (1, p.length + 1, n - a)]) (L0 ++ Ln)
    (x := (-1, p.length + 1, n - a)) (y := (1, p.length, a)) (by simp) (by simp)
    (by simpa using h₂)
  have h₄ := HasFactorialMultiplicity.moveLeft (-1, p.length, a) R0 Rn
    ((1, p.length + 1, n - a) :: (1, p.length, a) :: (-1, p.length + 1, n - a) :: (L0 ++ Ln))
    (fun y hy => by
      obtain ⟨hy₁, hy₂⟩ := sign_of_mem_rightwardWord_zero hy
      exact ⟨by show p.length ≠ _; omega, hy₁.imp (fun e => by simp [e]) Or.inr⟩)
    (by simpa using h₃)
  have hk₁ : s - (p.length + (q.length + 1)) / 2 - 1 = j := by omega
  have hk₂ : s - (p.length + 1 + q.length) / 2 - 1 = j := by omega
  have hk₃ : s - (p.length + (1 + q.length)) / 2 - 1 = j := by omega
  simpa [capWord, cupWord, hk₁, hk₂, hk₃, rightwardWord_cons, t₂, t₄, Rn, R0, L0, Ln, P, Q, a, b,
    ← hbdef, add_assoc] using h₄

end FoamCat

end
