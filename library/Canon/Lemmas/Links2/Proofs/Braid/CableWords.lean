/-
Cabled braid words, crossings and strands of words whose letters are natural numbers.
-/
import Canon.KnotsQuivers.CabledWord
import Canon.Lemmas.LMOV.Cable.Refinement
import Canon.Lemmas.LMOV.Cable.WritheParity
import Canon.Published2.Braid.CrossingChange
import Canon.Published2.Braid.Strands
import Canon.Published2.Braid.WordMove

/-!
# Braid words with natural numbers as letters

The namespace `LMOV.Cable` writes a braid word on `n` strands with letters in `ℕ × Bool`, and
attaches sizes and classes to all natural numbers.  The official notions use letters in
`Fin (n - 1) × Bool`, and sizes and sets of the `n` places.  `letters` turns a word of the second
kind into one of the first, and carries the official notions to those of `LMOV.Cable`.

## Main statements

* `Published2.Links.CableWords.signFlip_iff`: crossing changes.
* `Published2.Links.CableWords.eqvGen_wordMove`: the moves between braid words.
* `Published2.Links.CableWords.classWrithe_letters`: the signed number of crossings of two classes.
* `Published2.Links.CableWords.classWord_letters`: the word of the strands of one class.
* `Published2.Links.CableWords.letters_labelledCableWord`: the cabled word.
* `Published2.Links.CableWords.wordBraid_letters`: the cabled braid.
-/

open Finset KnotsQuivers LMOV.Cable Published2.Braid

namespace Published2.Links.CableWords

variable {n N : ℕ}

/-- The braid word with the same letters, written with natural numbers. -/
def letters (w : List (Fin (n - 1) × Bool)) : List (ℕ × Bool) := w.map (Prod.map Fin.val id)

/-- The letters determine the word. -/
theorem letters_injective : Function.Injective (letters (n := n)) :=
  List.map_injective_iff.2 (Fin.val_injective.prodMap Function.injective_id)

/-- **Crossing changes are the same in the two forms**: two braid words on `n` strands differ by a
`LMOV.Cable.SignFlip` exactly if they differ by a `Published2.Braid.IsCrossingChange`. -/
theorem signFlip_iff (v w : List (Fin (n - 1) × Bool)) :
    SignFlip (letters v) (letters w) ↔ IsCrossingChange v w := by
  constructor
  · intro h
    generalize hv : letters v = v' at h
    generalize hw : letters w = w' at h
    obtain ⟨u, u', i, b⟩ := h
    obtain ⟨u₁, v₁, rfl, hu, hv⟩ := List.map_eq_append_iff.1 hv
    obtain ⟨⟨j, c⟩, u₁', rfl, hj, hu'⟩ := List.map_eq_cons_iff.1 hv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hj
    refine ⟨u₁, u₁', j, _, rfl, letters_injective (hw.trans ?_)⟩
    subst hu hu'
    simp [letters]
  · rintro ⟨u, u', i, b, rfl, rfl⟩
    simpa [letters] using SignFlip.flip (letters u) (letters u') i.val b

/-- A word whose letters exchange places below `N` is a braid word on `N` strands. -/
theorem exists_letters {u : List (ℕ × Bool)} (h : IsWordOn N u) :
    ∃ v : List (Fin (N - 1) × Bool), letters v = u := by
  induction u with
  | nil => exact ⟨[], rfl⟩
  | cons l u ih =>
    obtain ⟨v, rfl⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hl := h l List.mem_cons_self
    exact ⟨(⟨l.1, by omega⟩, l.2) :: v, rfl⟩

/-! ### Moves -/

/-- A move remains one with a letter put in front of the words. -/
theorem isWordMove_cons {v w : List (Fin (n - 1) × Bool)} (h : IsWordMove v w)
    (l : Fin (n - 1) × Bool) : IsWordMove (l :: v) (l :: w) := by
  cases h with
  | cancel u v i b => exact .cancel (l :: u) v i b
  | exchange u v h => exact .exchange (l :: u) v h
  | braid u v h => exact .braid (l :: u) v h

/-- Putting a generator in front of a word permutes the words up to moves. -/
def prepend (i : Fin (n - 1)) : Equiv.Perm (Quot (IsWordMove (n := n))) where
  toFun := Quot.map ((i, true) :: ·) fun _ _ h => isWordMove_cons h _
  invFun := Quot.map ((i, false) :: ·) fun _ _ h => isWordMove_cons h _
  left_inv := Quot.ind fun w => Quot.sound (.cancel [] w i false)
  right_inv := Quot.ind fun w => Quot.sound (.cancel [] w i true)

/-- The action of a generator, where the generators after the last one act trivially. -/
def act (n i : ℕ) : Equiv.Perm (Quot (IsWordMove (n := n))) :=
  if h : i < n - 1 then prepend ⟨i, h⟩ else 1

/-- The action of a letter. -/
def actLetter (n : ℕ) (l : ℕ × Bool) : Equiv.Perm (Quot (IsWordMove (n := n))) :=
  cond l.2 (act n l.1) (act n l.1)⁻¹

/-- A word takes the empty word to itself. -/
theorem prod_actLetter (w : List (Fin (n - 1) × Bool)) :
    ((letters w).map (actLetter n)).prod (Quot.mk _ []) = Quot.mk _ w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    rw [letters, List.map_cons, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    refine (congrArg _ ih).trans ?_
    have hi : act n i.val = prepend i := dif_pos i.2
    cases b
    · show (act n i.val)⁻¹ _ = _
      rw [hi]
      rfl
    · show act n i.val _ = _
      rw [hi]
      rfl

/-- Distant generators act by commuting permutations. -/
theorem commute_act {i j : ℕ} (h : i + 2 ≤ j) : Commute (act n i) (act n j) := by
  by_cases hj : j < n - 1
  · rw [act, act, dif_pos hj, dif_pos (by omega)]
    exact Equiv.ext (Quot.ind fun v => Quot.sound (.exchange [] v h))
  · rw [act, act, dif_neg hj]
    exact Commute.one_right _

/-- Neighbouring generators act by permutations with the braid relation. -/
theorem act_braid {i : ℕ} (h : i + 1 < n - 1) :
    act n i * act n (i + 1) * act n i = act n (i + 1) * act n i * act n (i + 1) := by
  rw [act, act, dif_pos h, dif_pos (by omega)]
  exact Equiv.ext (Quot.ind fun v => Quot.sound (.braid [] v rfl))

/-- Words that differ by a `LMOV.Cable.WordMove` act in the same way, if all their letters are
generators of the braid group on `n` strands. -/
theorem prod_actLetter_eq {v w : List (ℕ × Bool)} (h : WordMove n v w)
    (hv : ∀ l ∈ v, l.1 < n - 1) :
    (v.map (actLetter n)).prod = (w.map (actLetter n)).prod := by
  have key : ∀ (u v : List (ℕ × Bool)) (i : ℕ) (b : Bool), i + 1 < n - 1 →
      ((u ++ (i, b) :: (i + 1, b) :: (i, b) :: v).map (actLetter n)).prod =
        ((u ++ (i + 1, b) :: (i, b) :: (i + 1, b) :: v).map (actLetter n)).prod := by
    intro u v i b hi
    have hb := act_braid (n := n) hi
    have hb' : actLetter n (i, b) * (actLetter n (i + 1, b) * actLetter n (i, b)) =
        actLetter n (i + 1, b) * (actLetter n (i, b) * actLetter n (i + 1, b)) := by
      cases b
      · simpa [actLetter, mul_assoc] using congrArg (·⁻¹) hb
      · simpa [actLetter, mul_assoc] using hb
    have hv := congrArg (· * (v.map (actLetter n)).prod) hb'
    simp only [mul_assoc] at hv
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, hv]
  cases h with
  | comm u v l l' h =>
    have hc : Commute (act n l.1) (act n l'.1) :=
      h.elim commute_act fun h => (commute_act h).symm
    have hc' : Commute (actLetter n l) (actLetter n l') := by
      unfold actLetter
      cases l.2 <;> cases l'.2 <;> simpa using hc
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    rw [← mul_assoc (actLetter n l), hc'.eq, mul_assoc]
  | braid u v i b => exact key u v i b (hv (i + 1, b) (by simp))
  | braid_symm u v i b => exact (key u v i b (hv (i + 1, b) (by simp))).symm
  | cancel u v i b =>
    have hc : actLetter n (i, b) * actLetter n (i, !b) = 1 := by
      cases b <;> simp [actLetter]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    rw [← mul_assoc (actLetter n (i, b)), hc, one_mul]

/-- **The moves between braid words generate the same equivalence of words in the two forms**: two
words on `n` strands are joined by a chain of moves `LMOV.Cable.WordMove` exactly if they are joined
by a chain of moves `Published2.Braid.IsWordMove`, where moves may be used in both directions. -/
theorem eqvGen_wordMove (v w : List (Fin (n - 1) × Bool)) :
    Relation.EqvGen (fun v w => WordMove n (letters v) (letters w)) v w ↔
      Relation.EqvGen IsWordMove v w := by
  constructor
  · intro h
    refine Quot.eqvGen_exact ?_
    induction h with
    | rel v w h =>
      rw [← prod_actLetter v, ← prod_actLetter w, prod_actLetter_eq h]
      rintro _ hl
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hl
      exact l.1.2
    | refl v => rfl
    | symm v w _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'
  · refine fun h => h.mono fun v w h => ?_
    cases h with
    | cancel u v i b => simpa [letters] using WordMove.cancel (k := n) (letters u) (letters v) i b
    | @exchange u v i j h =>
      simpa [letters] using
        WordMove.comm (k := n) (letters u) (letters v) (i, true) (j, true) (Or.inl h)
    | @braid u v i j h =>
      simpa [letters, ← h] using WordMove.braid (k := n) (letters u) (letters v) i true

/-! ### Classes of strands -/

/-- The exchange of two neighbouring places is the same for the `n` places as for all natural
numbers. -/
theorem swapPos_val (i : Fin (n - 1)) (j : Fin n) :
    swapPos i.val j.val = (Braid.BraidGroup.adjSwap n i j).val :=
  Fin.val_injective.swap_apply (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩ j

/-- The places of a class after a crossing. -/
theorem afterCrossing_filter (lab : ℕ → ℕ) (a : ℕ) (i : Fin (n - 1)) :
    afterCrossing {j : Fin n | lab j = a} i =
      ({j : Fin n | (lab ∘ swapPos i) j = a} : Finset (Fin n)) := by
  ext j
  have h : (Braid.BraidGroup.adjSwap n i).symm = Braid.BraidGroup.adjSwap n i := Equiv.symm_swap _ _
  rw [afterCrossing, mem_map_equiv, h]
  simp [swapPos_val]

/-- **The crossings of two classes of strands are counted in the same way in the two forms**:
`LMOV.Cable.classWrithe a b`, for places labelled by `lab`, is the number
`Published2.Braid.crossingSum` of the sets of places with the labels `a` and `b`. -/
theorem classWrithe_letters (a b : ℕ) (w : List (Fin (n - 1) × Bool)) (lab : ℕ → ℕ) :
    classWrithe a b (letters w) lab =
      crossingSum {i : Fin n | lab i = a} {i : Fin n | lab i = b} w := by
  induction w generalizing lab with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨i, s⟩ := l
    rw [crossingSum, afterCrossing_filter, afterCrossing_filter, ← ih]
    simp [letters, classWrithe]

/-- The word of a set of places depends only on the set. -/
theorem subword_congr {m : ℕ} {s t : Finset (Fin n)} (hs : s.card = m) (ht : t.card = m)
    (h : s = t) (w : List (Fin (n - 1) × Bool)) : subword s hs w = subword t ht w := by
  subst h
  rfl

/-- **The word of the strands of a class is the same in the two forms**: `LMOV.Cable.classWord c`,
for places labelled by `lab`, is the word `Published2.Braid.subword` of the set of places with the
label `c`. -/
theorem classWord_letters (c : ℕ) (w : List (Fin (n - 1) × Bool)) (lab : ℕ → ℕ) {m : ℕ}
    (h : ({i : Fin n | lab i = c} : Finset (Fin n)).card = m) :
    classWord c (letters w) lab = letters (subword {i : Fin n | lab i = c} h w) := by
  induction w generalizing lab with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨i, s⟩ := l
    have h' : ({j : Fin n | (lab ∘ swapPos i) j = c} : Finset (Fin n)).card = m := by
      rw [← afterCrossing_filter, afterCrossing, card_map, h]
    have hw : subword (afterCrossing {j : Fin n | lab j = c} i) ((card_map _).trans h) w =
        subword {j : Fin n | (lab ∘ swapPos i) j = c} h' w :=
      subword_congr _ _ (afterCrossing_filter lab c i) w
    have hr : classRank c lab i =
        (({j : Fin n | lab j = c} : Finset (Fin n)).filter (· < ⟨i, by omega⟩)).card := by
      rw [classRank, ← card_map Fin.valEmbedding]
      congr 1
      ext p
      simp only [mem_filter, mem_range, mem_map, mem_univ, true_and, Fin.valEmbedding_apply]
      constructor
      · rintro ⟨hp, hc⟩
        exact ⟨⟨p, by omega⟩, ⟨hc, hp⟩, rfl⟩
      · rintro ⟨j, ⟨hc, hj⟩, rfl⟩
        exact ⟨hj, hc⟩
    rw [subword, hw]
    show classWord c ((i.val, s) :: letters w) lab = _
    rw [classWord, ih _ h']
    simp only [mem_filter, mem_univ, true_and]
    split
    · exact congrArg (fun q => (q, s) :: _) hr
    · rfl

/-! ### Cables -/

/-- The number of strands before a place is the same in the two forms. -/
theorem sum_Iio_eq_offset (sz : ℕ → ℕ) (p : Fin n) : ∑ i ∈ Iio p, sz i = offset sz p := by
  refine sum_nbij Fin.val (fun j hj => mem_range.2 (Fin.lt_def.1 (mem_Iio.1 hj)))
    Fin.val_injective.injOn (fun q hq => ?_) fun _ _ => rfl
  have hq : q < p := mem_range.1 (mem_coe.1 hq)
  exact ⟨⟨q, hq.trans p.2⟩, mem_coe.2 (mem_Iio.2 hq), rfl⟩

/-- The letters of the crossing of two neighbouring bundles, with any change of their signs. -/
theorem map_labelledLetter (sz : ℕ → ℕ) (i : Fin (n - 1)) (f : Bool → Bool) :
    (labelledLetter (fun j : Fin n => sz j) i).map (fun x => (x.1.val, f x.2)) =
      (gridWord (offset sz i) (sz (i + 1)) (sz i)).map fun k => (k, f true) := by
  rw [labelledLetter, List.map_flatMap, gridWord, List.map_flatMap,
    ← List.map_coe_finRange_eq_range (n := sz (i + 1)), List.flatMap_map,
    ← sum_Iio_eq_offset sz (⟨i, by omega⟩ : Fin n)]
  refine List.flatMap_congr fun a _ => ?_
  rw [List.map_map, ← List.map_coe_finRange_eq_range, ← List.map_reverse, List.map_map,
    List.map_map]
  rfl

/-- **The cabled word is the same in the two forms**: `LMOV.Cable.expandWord` replaces the strand at
the place `i` by `sz i` strands, as the official cabled word does. -/
theorem letters_labelledCableWord (w : List (Fin (n - 1) × Bool)) (sz : ℕ → ℕ) :
    letters (labelledCableWord (fun i : Fin n => sz i) w) = expandWord (letters w) sz := by
  induction w generalizing sz with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    have e : (fun j : Fin n => sz j) ∘ Braid.BraidGroup.adjSwap n i =
        fun j : Fin n => (sz ∘ swapPos i) j :=
      funext fun j => congrArg sz (swapPos_val i j).symm
    have h := ih (sz ∘ swapPos i)
    rw [← e] at h
    rw [labelledCableWord, letters, List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) ?_ h
    cases b
    · rw [if_neg Bool.false_ne_true, List.map_map, List.map_reverse]
      have h1 := map_labelledLetter (n := n) (sz ∘ swapPos i) i fun _ => false
      rw [← e] at h1
      refine (congrArg List.reverse h1).trans ?_
      rw [offset_comp_swapPos sz i i (by omega), ← List.map_reverse]
      simp [swapPos, expandLetter]
    · exact map_labelledLetter sz i id

/-- On bundles of one strand a word represents its own braid. -/
theorem wordBraid_one (w : List (Fin (n - 1) × Bool)) :
    wordBraid n (letters w) (fun _ => 1) = Braid.BraidGroup.mk n (FreeGroup.mk w) := by
  induction w with
  | nil => exact (map_one _).symm
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, ← ih]
    refine congrArg (· * _) ?_
    have h : ArtinFamily.blockProd (ArtinFamily.shift (offset (fun _ => 1) i)
        (Braid.BraidGroup.σNat n)) 1 1 = Braid.BraidGroup.σ i := by
      simp [offset, ArtinFamily.blockProd, ArtinFamily.descProd, ArtinFamily.shift]
    cases b
    · exact congrArg (·⁻¹) h
    · exact h

/-- **The cabled braid is the same in the two forms**: the braid `LMOV.Cable.wordBraid` of a word,
where the place `i` has `sz i` strands, is the braid of the official cabled word. -/
theorem wordBraid_letters (w : List (Fin (n - 1) × Bool)) (sz : ℕ → ℕ) :
    wordBraid _ (letters w) sz =
      Braid.BraidGroup.mk _ (FreeGroup.mk (labelledCableWord (fun i : Fin n => sz i) w)) := by
  rw [← wordBraid_one, letters_labelledCableWord]
  refine (wordBraid_expandWord (k := n) (fun l hl => ?_) (sum_range _).le fun p _ => ?_).symm
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hl
    have := x.1.2
    simp only [Prod.map_fst]
    omega
  · simp [offset]

end Published2.Links.CableWords
