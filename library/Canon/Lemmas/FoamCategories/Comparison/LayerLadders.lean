/-
The ladders of the layers of a diagram are the words of its stage.
-/
import Canon.Lemmas.FoamCategories.Comparison.StageWords
import Canon.Lemmas.FoamCategories.Invariance.LabelsIso
import Canon.Lemmas.FoamCategories.Comparison.ThickWords
import Canon.Lemmas.FoamCategories.Link.StageWeight

/-!
# The ladders of the layers

Read as ladders of thick rungs, the words of divided powers of a layer at a stage are the words
of its tokens: a rung at a label `0` disappears, a passage of a label `n` past a strand is a
split and a merge, and the two rungs of a crossing are those of its state.

* `FoamCat.thickWord_cupWord`, `FoamCat.thickWord_capWord`: cups and caps.
* `FoamCat.thickWord_crossing`: **a crossing at a state**.
* `FoamCat.thickWord_nodeWord_append`: sequences of layers.
-/

noncomputable section

namespace FoamCat

open PresentedBicategory KacMoody Diagram.Layered

variable {n m : ℕ}

/-- The labels of the weight with given coordinates. -/
theorem labels_labelsWeight {l : List ℕ} (hl : l.length = m) : labels (labelsWeight m l) = l := by
  subst hl
  refine List.ext_getElem (by simp [labels]) fun a h₁ h₂ => ?_
  simp [labels, List.getD_eq_getElem?_getD]

/-- **The ladders of composite words.** -/
theorem thickWord_nodeWord_append {u v : List (ℤˣ × ℕ × ℕ)} {l l₁ : List ℕ} (hl : l.length = m)
    (h : wordLabels n v l = some l₁) :
    thickWord (nodeWord m (u ++ v)) (labelsWeight m l) =
      thickWord (nodeWord m u) (labelsWeight m l₁) ++
        thickWord (nodeWord m v) (labelsWeight m l) := by
  rw [nodeWord_append, thickWord_append, wordAct_plainWord_nodeWord v hl rfl h]

/-- The ladder of an upward letter. -/
theorem thickWord_letter_up (A B : List ℕ) (a b r : ℕ) (hm : (A ++ a :: b :: B).length = m) :
    thickWord (nodeWord m [(1, A.length, r)]) (labelsWeight m (A ++ a :: b :: B)) =
      eRung A a (b - r) r := by
  subst hm
  rw [nodeWord_cons 1 (by simp) r, show nodeWord _ [] = [] from rfl, thickWord_cons,
    thickWord_nil, List.append_nil]
  simp [plainWord, thickRung, labels_labelsWeight rfl, wordAct_nil, leftUpright, rightUpright]

/-- The ladder of a downward letter. -/
theorem thickWord_letter_down (A B : List ℕ) (a b r : ℕ) (hm : (A ++ a :: b :: B).length = m) :
    thickWord (nodeWord m [(-1, A.length, r)]) (labelsWeight m (A ++ a :: b :: B)) =
      fRung A (a - r) b r := by
  subst hm
  rw [nodeWord_cons (-1) (by simp) r, show nodeWord _ [] = [] from rfl, thickWord_cons,
    thickWord_nil, List.append_nil]
  simp [plainWord, thickRung, labels_labelsWeight rfl, wordAct_nil, leftUpright, rightUpright,
    show ¬ (-1 : ℤˣ) = 1 by decide]

/-- A label `0` changes places without a vertex. -/
theorem thickWord_transpose_zero (A B : List ℕ) (v c : ℕ) (h : v = 0 ∨ c = 0)
    (hm : (A ++ v :: c :: B).length = m) :
    thickWord (nodeWord m [transposeLetter A.length v c]) (labelsWeight m (A ++ v :: c :: B)) =
      [] := by
  rcases h with rfl | rfl
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp only [transposeLetter, le_refl, if_true, Nat.sub_zero,
        thickWord_letter_down A B 0 0 0 hm]
      simp [fRung, mergeWord, splitWord]
    · simp only [transposeLetter, if_neg (by omega : ¬ c ≤ 0), Nat.sub_zero,
        thickWord_letter_up A B 0 c c hm, Nat.sub_self]
      simp [eRung, mergeWord, splitWord]
  · simp only [transposeLetter, Nat.zero_le, if_true, Nat.sub_zero,
      thickWord_letter_down A B v 0 v hm, Nat.sub_self]
    simp [fRung, mergeWord, splitWord]

/-- A label `0` passes leftwards without a vertex. -/
theorem thickWord_leftwardWord_zero : ∀ (cs A B : List ℕ), (∀ c ∈ cs, c ≤ n) →
    (A ++ cs ++ 0 :: B).length = m →
    thickWord (nodeWord m (leftwardWord 0 A.length cs))
      (labelsWeight m (A ++ cs ++ 0 :: B)) = []
  | [], _, _, _, _ => rfl
  | c :: cs, A, B, h, hm => by
    have hcs : ∀ d ∈ cs, d ≤ n := fun d hd => h d (by simp [hd])
    have e : A ++ c :: cs ++ 0 :: B = A ++ [c] ++ cs ++ 0 :: B := by simp
    rw [leftwardWord_cons, show A.length + 1 = (A ++ [c]).length by simp, e,
      ← List.singleton_append, thickWord_nodeWord_append (e ▸ hm)
        (wordLabels_leftwardWord (n := n) 0 (Nat.zero_le n) (A ++ [c]) cs B hcs),
      thickWord_leftwardWord_zero cs (A ++ [c]) B hcs (e ▸ hm), List.append_nil]
    simp only [List.append_assoc, List.singleton_append] at hm ⊢
    exact thickWord_transpose_zero A (cs ++ B) c 0 (Or.inr rfl) (by simp at hm ⊢; omega)

/-- A label `0` passes rightwards without a vertex. -/
theorem thickWord_rightwardWord_zero : ∀ (cs A B : List ℕ), (∀ c ∈ cs, c ≤ n) →
    (A ++ 0 :: cs ++ B).length = m →
    thickWord (nodeWord m (rightwardWord 0 A.length cs))
      (labelsWeight m (A ++ 0 :: cs ++ B)) = []
  | [], _, _, _, _ => rfl
  | c :: cs, A, B, h, hm => by
    have h₁ : wordLabels n [transposeLetter A.length 0 c] (A ++ 0 :: c :: (cs ++ B)) =
        some (A ++ c :: 0 :: (cs ++ B)) := by
      rw [wordLabels_cons, wordLabels_nil, Option.bind_some,
        rungLabels_transposeLetter A _ 0 c (Nat.zero_le n) (h c (by simp))]
    simp only [List.cons_append, List.append_assoc] at hm ⊢
    rw [rightwardWord_cons, thickWord_nodeWord_append hm h₁,
      thickWord_transpose_zero A _ 0 c (Or.inl rfl) hm, List.append_nil,
      show A.length + 1 = (A ++ [c]).length by simp,
      show A ++ c :: 0 :: (cs ++ B) = A ++ [c] ++ 0 :: cs ++ B by simp]
    exact thickWord_rightwardWord_zero cs (A ++ [c]) B (fun d hd => h d (by simp [hd]))
      (by simp at hm ⊢; omega)

/-- The length of the labels of tokens once the zeros are erased. -/
theorem length_eraseZeros_tokenLabel (hn : 0 < n) (u : List (Option (Strand n))) :
    (eraseZeros (u.map tokenLabel)).length = u.length := by
  rw [eraseZeros_map_tokenLabel hn, List.length_map]

/-- A label `n` steps left past a strand by a cup and a cap. -/
theorem thickWord_transpose_left (hn : 0 < n) (pre : List (Option (Strand n))) (z : Strand n)
    (B : List ℕ) (hm : (pre.map tokenLabel ++ z.label :: n :: B).length = m) :
    thickWord (nodeWord m [transposeLetter pre.length z.label n])
        (labelsWeight m (pre.map tokenLabel ++ z.label :: n :: B)) =
      [.merge pre.length, .split (pre.length + 1) z.reverse.label] := by
  obtain ⟨e, h₁, h₂⟩ := z.label_reverse
  have key := thickWord_letter_up (pre.map tokenLabel) B z.label n (n - z.label) hm
  rw [List.length_map] at key
  rw [transposeLetter, if_neg (by omega : ¬ n ≤ z.label), key, Nat.sub_sub_self h₂.le]
  simp only [eRung, mergeWord, splitWord, if_neg (by omega : ¬ (z.label = 0 ∨ n - z.label = 0)),
    if_neg (by omega : ¬ (n - z.label = 0 ∨ z.label = 0)), eraseZeros_append,
    length_eraseZeros_tokenLabel hn, List.length_append, eraseZeros_cons h₁.ne']
  simp [eraseZeros, e]

/-- A label `n` steps right past a strand by a cup and a cap. -/
theorem thickWord_transpose_right (hn : 0 < n) (pre : List (Option (Strand n))) (z : Strand n)
    (B : List ℕ) (hm : (pre.map tokenLabel ++ n :: z.label :: B).length = m) :
    thickWord (nodeWord m [transposeLetter pre.length n z.label])
        (labelsWeight m (pre.map tokenLabel ++ n :: z.label :: B)) =
      [.merge (pre.length + 1), .split pre.length z.label] := by
  obtain ⟨-, h₁, h₂⟩ := z.label_reverse
  have key := thickWord_letter_down (pre.map tokenLabel) B n z.label (n - z.label) hm
  rw [List.length_map] at key
  rw [transposeLetter, if_pos h₂.le, key, Nat.sub_sub_self h₂.le]
  simp only [fRung, mergeWord, splitWord, if_neg (by omega : ¬ (z.label = 0 ∨ n - z.label = 0)),
    if_neg (by omega : ¬ (n - z.label = 0 ∨ z.label = 0)), eraseZeros_append,
    length_eraseZeros_tokenLabel hn, List.length_append, eraseZeros_cons h₁.ne']
  simp [eraseZeros]

/-- The word of two sequences of layers, the second one first. -/
theorem exists_stageWord_append : ∀ (ls ls' : List (TokenLayer n)) (τ : StageStates (ls ++ ls')),
    ∃ τ₁ τ₂, stageWord (ls ++ ls') τ = stageWord ls' τ₂ ++ stageWord ls τ₁
  | [], ls', τ => ⟨fun i => i.elim0, τ, by simp [stageWord]⟩
  | l :: ls, ls', τ => by
    obtain ⟨τ₁, τ₂, e⟩ := exists_stageWord_append ls ls' fun i => τ i.succ
    refine ⟨fun | ⟨0, _⟩ => τ ⟨0, Nat.succ_pos _⟩ | ⟨j + 1, h⟩ => τ₁ ⟨j, Nat.lt_of_succ_lt_succ h⟩,
      τ₂, ?_⟩
    refine (congrArg (· ++ TokenLayer.word l (τ ⟨0, Nat.succ_pos _⟩)) e).trans ?_
    rw [List.append_assoc]
    rfl

/-- **A label `n` that passes strands leftwards is a sequence of cups and caps.** -/
theorem thickWord_passLeft (hn : 0 < n) : ∀ (q : List (Strand n))
    (pre post : List (Option (Strand n))) (B : List ℕ),
    (pre.map tokenLabel ++ q.map Strand.label ++ n :: B).length = m →
    ∀ τ : StageStates (passLeft pre q post),
      thickWord (nodeWord m (leftwardWord n pre.length (q.map Strand.label)))
          (labelsWeight m (pre.map tokenLabel ++ q.map Strand.label ++ n :: B)) =
        stageWord (passLeft pre q post) τ
  | [], _, _, _, _, _ => rfl
  | z :: q, pre, post, B, hm, τ => by
    obtain ⟨τ₁, τ₂, e⟩ := exists_stageWord_append (passLeft (pre ++ [some z]) q post) _ τ
    simp only [passLeft] at τ e ⊢
    rw [e]
    have eA : pre.map tokenLabel ++ (z :: q).map Strand.label ++ n :: B =
        (pre ++ [some z]).map tokenLabel ++ q.map Strand.label ++ n :: B := by
      simp [tokenLabel]
    have hw := wordLabels_leftwardWord (n := n) n le_rfl ((pre ++ [some z]).map tokenLabel)
      (q.map Strand.label) B fun c hc => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc
        exact x.label_le
    rw [eA, List.map_cons, leftwardWord_cons,
      show pre.length + 1 = (pre ++ [some z]).length by simp]
    rw [List.length_map] at hw
    rw [← List.singleton_append (l := leftwardWord n _ _), thickWord_nodeWord_append (eA ▸ hm) hw,
      thickWord_passLeft hn q (pre ++ [some z]) post B (eA ▸ hm) τ₁]
    congr 1
    simp only [List.map_append, List.map_cons, List.map_nil, tokenLabel, List.append_assoc,
      List.cons_append, List.nil_append]
    rw [thickWord_transpose_left hn pre z _ (by simp at hm ⊢; omega)]
    simp [stageWord, TokenLayer.word, Piece.cup, Piece.cap]

/-- **A label `n` that passes strands rightwards is a sequence of cups and caps.** -/
theorem thickWord_passRight (hn : 0 < n) : ∀ (q : List (Strand n))
    (pre post : List (Option (Strand n))) (B : List ℕ),
    (pre.map tokenLabel ++ n :: q.map Strand.label ++ B).length = m →
    ∀ τ : StageStates (passRight pre q post),
      thickWord (nodeWord m (rightwardWord n pre.length (q.map Strand.label)))
          (labelsWeight m (pre.map tokenLabel ++ n :: q.map Strand.label ++ B)) =
        stageWord (passRight pre q post) τ
  | [], _, _, _, _, _ => rfl
  | z :: q, pre, post, B, hm, τ => by
    obtain ⟨τ₁, τ₂, e⟩ := exists_stageWord_append
      [(pre, Piece.cup z, some z :: q.map some ++ post),
        (pre ++ [some z], Piece.cap z, q.map some ++ post)] (passRight (pre ++ [some z]) q post) τ
    simp only [passRight] at τ e ⊢
    rw [e]
    have h₁ : wordLabels n [transposeLetter pre.length n z.label]
        (pre.map tokenLabel ++ n :: z.label :: (q.map Strand.label ++ B)) =
        some (pre.map tokenLabel ++ z.label :: n :: (q.map Strand.label ++ B)) := by
      have := rungLabels_transposeLetter (n := n) (pre.map tokenLabel) (q.map Strand.label ++ B) n
        z.label le_rfl z.label_le
      rw [List.length_map] at this
      rw [wordLabels_cons, wordLabels_nil, Option.bind_some, this]
    simp only [List.map_cons, List.cons_append, List.append_assoc] at hm ⊢
    rw [rightwardWord_cons, thickWord_nodeWord_append hm h₁,
      thickWord_transpose_right hn pre z _ hm,
      show pre.length + 1 = (pre ++ [some z]).length by simp]
    have ih := thickWord_passRight hn q (pre ++ [some z]) post B
      (by simp [tokenLabel] at hm ⊢; omega) τ₂
    simp only [List.map_append, List.map_cons, List.map_nil, tokenLabel, List.append_assoc,
      List.cons_append, List.nil_append] at ih
    rw [ih]
    simp [stageWord, TokenLayer.word, Piece.cup, Piece.cap]

/-- The word of a single layer. -/
theorem stageWord_singleton (l : TokenLayer n) (τ : StageStates [l]) :
    stageWord [l] τ = TokenLayer.word l (τ ⟨0, Nat.one_pos⟩) :=
  List.nil_append _

/-- **The ladder of a cup is its tokens.** -/
theorem thickWord_cupWord (hn : 0 < n) (s : ℕ) (p : List (Strand n)) (x : Strand n)
    (q : List (Strand n)) (hs : (p.length + q.length) / 2 < s)
    (hm : (stageObject s (p ++ q)).length = m)
    (τ : StageStates (layerTokens s (p, Piece.cup x, q))) :
    thickWord (nodeWord m (cupWord s p x q)) (labelsWeight m (stageObject s (p ++ q))) =
      stageWord (layerTokens s (p, Piece.cup x, q)) τ := by
  obtain ⟨j, hj⟩ : ∃ j, s - (p.length + q.length) / 2 = j + 1 :=
    ⟨s - (p.length + q.length) / 2 - 1, by omega⟩
  revert τ
  rw [show layerTokens s (p, Piece.cup x, q) = passLeft (p.map some) q (List.replicate j none) ++
      [(p.map some, Piece.cup x, q.map some ++ List.replicate j none)] by
    simp [layerTokens, Piece.cup, hj]]
  rw [cupWord, hj, Nat.add_sub_cancel]
  intro τ
  set P := p.map Strand.label
  set Q := q.map Strand.label
  have hP : p.length = P.length := by simp [P]
  have e0 : stageObject s (p ++ q) =
      (p.map some).map tokenLabel ++ Q ++
        n :: (List.replicate j n ++ List.replicate (j + 1) 0) := by
    simp [stageObject, hj, Q, List.replicate_succ, Function.comp_def, tokenLabel]
  have h₁ : wordLabels n (leftwardWord n p.length Q) (stageObject s (p ++ q)) =
      some (P ++ [n] ++ (Q ++ List.replicate j n) ++ 0 :: List.replicate j 0) := by
    rw [e0, show (p.map some).map tokenLabel = P by simp [P, Function.comp_def, tokenLabel],
      hP, wordLabels_leftwardWord n le_rfl P Q _ fun c hc => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hc
      exact z.label_le]
    simp [List.replicate_succ, P]
  have hl₁ := (weight_of_wordLabels hm h₁).2
  have h₂ : wordLabels n (leftwardWord 0 (p.length + 1) (Q ++ List.replicate j n))
      (P ++ [n] ++ (Q ++ List.replicate j n) ++ 0 :: List.replicate j 0) =
      some (P ++ [n] ++ 0 :: (Q ++ List.replicate j n) ++ List.replicate j 0) := by
    rw [show p.length + 1 = (P ++ [n]).length by simp [P]]
    exact wordLabels_leftwardWord 0 (Nat.zero_le n) _ _ _ (le_of_mem_labels_append q j)
  have h₁₂ : wordLabels n (leftwardWord 0 (p.length + 1) (Q ++ List.replicate j n) ++
      leftwardWord n p.length Q) (stageObject s (p ++ q)) =
      some (P ++ n :: 0 :: (Q ++ List.replicate j n ++ List.replicate j 0)) := by
    rw [wordLabels_append, h₁, Option.bind_some, h₂]
    simp
  obtain ⟨τ₁, τ₂, e⟩ := exists_stageWord_append
    (passLeft (p.map some) q (List.replicate j none))
    [(p.map some, Piece.cup x, q.map some ++ List.replicate j none)] τ
  refine Eq.trans ?_ e.symm
  obtain ⟨-, hx, hxn⟩ := x.label_reverse
  rw [← List.singleton_append (l := _ ++ _),
    thickWord_nodeWord_append hm h₁₂, thickWord_nodeWord_append hm h₁, hP,
    thickWord_letter_down P _ n 0 (n - x.label) (weight_of_wordLabels hm h₁₂).2,
    show P.length + 1 = (P ++ [n]).length by simp,
    thickWord_leftwardWord_zero (n := n) _ _ _ (le_of_mem_labels_append q j) hl₁,
    List.nil_append, e0]
  congr 1
  · rw [stageWord_singleton]
    simp only [fRung, mergeWord, splitWord, Nat.sub_sub_self hxn.le,
      if_neg (by omega : ¬ (x.label = 0 ∨ n - x.label = 0))]
    have := length_eraseZeros_tokenLabel hn (p.map some)
    simp only [List.map_map, List.length_map] at this
    simp [TokenLayer.word, Piece.cup, P, ← this, Function.comp_def, tokenLabel]
  · have := thickWord_passLeft (m := m) hn q (p.map some)
      (List.replicate j none)
      (List.replicate j n ++ List.replicate (j + 1) 0) (e0 ▸ hm) τ₁
    rwa [List.length_map, hP] at this

/-- **The ladder of a cap is its tokens.** -/
theorem thickWord_capWord (hn : 0 < n) (s : ℕ) (p : List (Strand n)) (x : Strand n)
    (q : List (Strand n)) (hs : (p.length + q.length) / 2 < s)
    (hm : (stageObject s (p ++ [x.reverse, x] ++ q)).length = m)
    (τ : StageStates (layerTokens s (p, Piece.cap x, q))) :
    thickWord (nodeWord m (capWord s p x q))
        (labelsWeight m (stageObject s (p ++ [x.reverse, x] ++ q))) =
      stageWord (layerTokens s (p, Piece.cap x, q)) τ := by
  obtain ⟨j, hj⟩ : ∃ j, s - (p.length + q.length) / 2 = j + 1 :=
    ⟨s - (p.length + q.length) / 2 - 1, by omega⟩
  revert τ
  rw [show layerTokens s (p, Piece.cap x, q) =
      [(p.map some, Piece.cap x, q.map some ++ List.replicate j none)] ++
        passRight (p.map some) q (List.replicate j none) by
    simp [layerTokens, Piece.cap, hj]]
  rw [capWord, hj, Nat.add_sub_cancel]
  intro τ
  set P := p.map Strand.label
  set Q := q.map Strand.label
  have hP : p.length = P.length := by simp [P]
  obtain ⟨ex, hx, hxn⟩ := x.label_reverse
  have e0 : stageObject s (p ++ [x.reverse, x] ++ q) =
      P ++ (n - x.label) :: x.label :: (Q ++ List.replicate j n ++ List.replicate j 0) := by
    have : s - (p.length + (q.length + 1 + 1)) / 2 = j := by omega
    simp [stageObject, this, P, Q, ex]
  have h₁ : wordLabels n [(1, p.length, x.label)] (stageObject s (p ++ [x.reverse, x] ++ q)) =
      some (P ++ [n] ++ 0 :: (Q ++ List.replicate j n) ++ List.replicate j 0) := by
    rw [e0, hP, wordLabels_cons, wordLabels_nil, Option.bind_some,
      rungLabels_E P _ _ _ _ le_rfl (by omega)]
    simp
    omega
  have hl₁ := (weight_of_wordLabels hm h₁).2
  have h₂ : wordLabels n (rightwardWord 0 (p.length + 1) (Q ++ List.replicate j n))
      (P ++ [n] ++ 0 :: (Q ++ List.replicate j n) ++ List.replicate j 0) =
      some (P ++ [n] ++ (Q ++ List.replicate j n) ++ 0 :: List.replicate j 0) := by
    rw [show p.length + 1 = (P ++ [n]).length by simp [P]]
    exact wordLabels_rightwardWord 0 (Nat.zero_le n) _ _ _ (le_of_mem_labels_append q j)
  have h₁₂ : wordLabels n (rightwardWord 0 (p.length + 1) (Q ++ List.replicate j n) ++
      [(1, p.length, x.label)]) (stageObject s (p ++ [x.reverse, x] ++ q)) =
      some ((p.map some).map tokenLabel ++ n :: Q ++
        (List.replicate j n ++ 0 :: List.replicate j 0)) := by
    rw [wordLabels_append, h₁, Option.bind_some, h₂]
    simp [P, Function.comp_def, tokenLabel]
  have hl₂ := (weight_of_wordLabels hm h₁₂).2
  obtain ⟨τ₁, τ₂, e⟩ := exists_stageWord_append
    [(p.map some, Piece.cap x, q.map some ++ List.replicate j none)]
    (passRight (p.map some) q (List.replicate j none)) τ
  refine Eq.trans ?_ e.symm
  rw [List.append_assoc, thickWord_nodeWord_append hm h₁₂,
    thickWord_nodeWord_append hm h₁]
  congr 1
  · have := thickWord_passRight (m := m) hn q (p.map some)
      (List.replicate j none)
      (List.replicate j n ++ 0 :: List.replicate j 0) hl₂ τ₂
    rwa [List.length_map] at this
  · rw [hP, show P.length + 1 = (P ++ [n]).length by simp,
      thickWord_rightwardWord_zero (n := n) _ _ _ (le_of_mem_labels_append q j) hl₁,
      List.nil_append, e0, thickWord_letter_up P _ _ _ _ (e0 ▸ hm), stageWord_singleton]
    simp only [eRung, mergeWord, splitWord, Nat.sub_self,
      if_neg (by omega : ¬ (n - x.label = 0 ∨ x.label = 0))]
    have := length_eraseZeros_tokenLabel hn (p.map some)
    simp only [List.map_map, List.length_map] at this
    simp [TokenLayer.word, Piece.cap, P, ← this, Function.comp_def, tokenLabel]

/-- **The ladder of a crossing at a state is its tokens**: of the two forms of a term of the
Rickard complexes that in which `E` acts last. -/
theorem thickWord_crossing (s : ℕ) (p : List (Strand n)) (x y : Strand n) (over : Bool)
    (q : List (Strand n)) (q' : List (Option (Strand n))) (hx : x.forward = true)
    (hy : y.forward = true) (t : CrossingState y.colour x.colour) (ht : y.colour + t.1 ≤ n)
    (hm : (stageObject s (p ++ [x, y] ++ q)).length = m) :
    thickWord
        (nodeWord m [(1, p.length, y.colour + t.1 - x.colour), (-1, p.length, (t.1 : ℕ))])
        (labelsWeight m (stageObject s (p ++ [x, y] ++ q))) =
      TokenLayer.word (p.map some, Piece.cross x y over, q') t := by
  set P := p.map Strand.label
  obtain ⟨R, e0⟩ : ∃ R, stageObject s (p ++ [x, y] ++ q) = P ++ x.colour :: y.colour :: R :=
    ⟨_, by simp [stageObject, P, Strand.label, hx, hy]; rfl⟩
  have h₁ : (t.1 : ℕ) ≤ x.colour := Nat.lt_succ_iff.mp t.1.isLt
  have h₂ := t.2
  have hP : p.length = P.length := by simp [P]
  have hw : wordLabels n [(-1, p.length, (t.1 : ℕ))] (stageObject s (p ++ [x, y] ++ q)) =
      some (P ++ (x.colour - t.1) :: (y.colour + t.1) :: R) := by
    rw [e0, hP, wordLabels_cons, wordLabels_nil, Option.bind_some,
      rungLabels_F P R _ _ _ h₁ ht]
  rw [← List.singleton_append, thickWord_nodeWord_append hm hw, e0, hP,
    thickWord_letter_up P R _ _ _ (weight_of_wordLabels hm hw).2,
    thickWord_letter_down P R _ _ _ (e0 ▸ hm),
    Nat.sub_sub_self (by omega : x.colour ≤ y.colour + t.1)]
  simp [TokenLayer.word, Piece.cross, P, Function.comp_def, tokenLabel]

/-- The word of a crossing at a state leads from the object before it to that after it. -/
theorem wordLabels_crossing (s : ℕ) (p : List (Strand n)) (x y : Strand n) (q : List (Strand n))
    (hx : x.forward = true) (hy : y.forward = true) (t : CrossingState y.colour x.colour)
    (ht : y.colour + t.1 ≤ n) :
    wordLabels n [(1, p.length, y.colour + t.1 - x.colour), (-1, p.length, (t.1 : ℕ))]
        (stageObject s (p ++ [x, y] ++ q)) = some (stageObject s (p ++ [y, x] ++ q)) := by
  obtain ⟨R, e0, e1⟩ : ∃ R,
      stageObject s (p ++ [x, y] ++ q) = p.map Strand.label ++ x.colour :: y.colour :: R ∧
      stageObject s (p ++ [y, x] ++ q) = p.map Strand.label ++ y.colour :: x.colour :: R :=
    ⟨_, by simp [stageObject, Strand.label, hx, hy]; rfl,
      by simp [stageObject, Strand.label, hx, hy]⟩
  have h₁ : (t.1 : ℕ) ≤ x.colour := Nat.lt_succ_iff.mp t.1.isLt
  have h₂ := t.2
  have := y.colour_lt
  have hP : p.length = (p.map Strand.label).length := by simp
  rw [e0, e1, hP, wordLabels_cons, wordLabels_cons, wordLabels_nil, Option.bind_some,
    rungLabels_F _ R _ _ _ h₁ ht, Option.bind_some,
    rungLabels_E _ R _ _ _ (by omega) (by omega)]
  congr <;> omega

end FoamCat
