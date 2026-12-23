import Canon.Other.Proofs.FiniteType.WKnot.GaussDiagram
import Canon.WKnot.FiniteType
import Canon.Lemmas.WKnot.GaussDiagram
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Long w-knots from diagrams with named and with numbered arrows

Long w-knots are classes of signed Gauss diagrams on a line, and the library has them twice. In
`Canon.FiniteType.WKnot.LongWKnot` the arrows of a diagram carry names, renaming the arrows is one
of the steps, and the places of a Reidemeister move are given by cutting the line into segments. In
`WKnot.LongWKnot` the arrows are numbered in the order of their tails, and the moves exchange or
delete letters of the word that one reads along the line.

Numbering the arrows turns a diagram of the first kind into one of the second (`toLong`). Two
diagrams give the same numbered diagram when they differ by a renaming, every numbered diagram
arises (`toLong_ofLong`), and the steps and the moves correspond. So the two kinds of long w-knots
are in bijection.

## Main results

* `Published.Links.WKnot.longWKnotEquiv`: the two kinds of long w-knots are in bijection.
* `Published.Links.WKnot.longWKnotEquiv_knot`: the bijection on the class of a diagram.
-/

namespace Published.Links.WKnot

open Canon.FiniteType.WKnot (ArrowEnd EndPoint GaussDiagram IsArrowWord insertAt rename)
open _root_.WKnot (LongGaussDiagram Valid Adjacent orderSign swapLetters triangleSwap deleteArrow)

/-! ### Signed words -/

/-- The letter of an end point: the name of its arrow together with the sign of that arrow, on the
left for a tail and on the right for a head. -/
def letter (s : ℕ → ℤˣ) : EndPoint ℕ → (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ)
  | (a, .tail) => Sum.inl (a, s a)
  | (a, .head) => Sum.inr (a, s a)

/-- The end point of a letter: the sign is forgotten. -/
def endPoint : (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ) → EndPoint ℕ
  | Sum.inl a => (a.1, .tail)
  | Sum.inr a => (a.1, .head)

@[simp] theorem letter_tail (s : ℕ → ℤˣ) (a : ℕ) :
    letter s (a, ArrowEnd.tail) = Sum.inl (a, s a) := rfl

@[simp] theorem letter_head (s : ℕ → ℤˣ) (a : ℕ) :
    letter s (a, ArrowEnd.head) = Sum.inr (a, s a) := rfl

@[simp] theorem endPoint_letter (s : ℕ → ℤˣ) (e : EndPoint ℕ) : endPoint (letter s e) = e := by
  rcases e with ⟨a, _ | _⟩ <;> rfl

theorem letter_injective (s : ℕ → ℤˣ) : Function.Injective (letter s) :=
  Function.LeftInverse.injective (endPoint_letter s)

theorem tails_map_letter (s : ℕ → ℤˣ) (w : List (EndPoint ℕ)) :
    _root_.WKnot.tails (w.map (letter s)) =
      (Canon.FiniteType.WKnot.tails w).map fun a => (a, s a) := by
  induction w with
  | nil => rfl
  | cons e w ih => rcases e with ⟨a, _ | _⟩ <;> simp [ih, Canon.FiniteType.WKnot.tails]

theorem mem_map_letter_inl {s : ℕ → ℤˣ} {w : List (EndPoint ℕ)} {a : ℕ × ℤˣ} :
    Sum.inl a ∈ w.map (letter s) ↔ (a.1, ArrowEnd.tail) ∈ w ∧ a.2 = s a.1 := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨b, _ | _⟩, hb, e⟩
    · simp only [letter_tail, Sum.inl.injEq] at e
      subst e
      exact ⟨hb, rfl⟩
    · simp at e
  · rintro ⟨h, e⟩
    exact ⟨_, h, by rw [letter_tail, ← e]⟩

theorem mem_map_letter_inr {s : ℕ → ℤˣ} {w : List (EndPoint ℕ)} {a : ℕ × ℤˣ} :
    Sum.inr a ∈ w.map (letter s) ↔ (a.1, ArrowEnd.head) ∈ w ∧ a.2 = s a.1 := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨b, _ | _⟩, hb, e⟩
    · simp at e
    · simp only [letter_head, Sum.inr.injEq] at e
      subst e
      exact ⟨hb, rfl⟩
  · rintro ⟨h, e⟩
    exact ⟨_, h, by rw [letter_head, ← e]⟩

/-- The signed word of an arrow word is valid. -/
theorem valid_map_letter (s : ℕ → ℤˣ) {w : List (EndPoint ℕ)} (h : IsArrowWord w) :
    Valid (w.map (letter s)) := by
  have hn : (w.map (letter s)).Nodup := h.nodup.map (letter_injective s)
  have ht : (_root_.WKnot.tails (w.map (letter s))).Nodup := by
    rw [tails_map_letter]
    exact h.nodup_tails.map fun a b e => congrArg Prod.fst e
  have hh : (_root_.WKnot.heads (w.map (letter s))).Nodup := by
    refine hn.filterMap fun a b c hb hc => ?_
    rw [Option.mem_def, Sum.getRight?_eq_some_iff] at hb hc
    rw [hb, hc]
  refine ⟨ht, (List.perm_ext_iff_of_nodup hh ht).2 fun a => ?_⟩
  rw [_root_.WKnot.mem_heads, _root_.WKnot.mem_tails, mem_map_letter_inl, mem_map_letter_inr,
    h.tail_mem_iff]

/-- The signed word of a Gauss diagram. -/
def signedWord (D : GaussDiagram) : List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ)) :=
  D.ends.map (letter D.sign)

theorem valid_signedWord (D : GaussDiagram) : Valid (signedWord D) :=
  valid_map_letter D.sign D.isArrowWord

/-- The Gauss diagram with numbered arrows of a Gauss diagram with named arrows. -/
def toLong (D : GaussDiagram) : LongGaussDiagram :=
  LongGaussDiagram.ofWord (signedWord D)

/-- The sign of the crossing with a given number; it is `1` if there is no such crossing. -/
def signOf (G : LongGaussDiagram) (i : ℕ) : ℤˣ :=
  ((_root_.WKnot.tails G.word).lookup i).getD 1

theorem signOf_fst (G : LongGaussDiagram) {a : ℕ × ℤˣ} (ha : a ∈ _root_.WKnot.tails G.word) :
    signOf G a.1 = a.2 := by
  rw [signOf, G.lookup_fst ha, Option.getD_some]

theorem map_letter_map_endPoint (G : LongGaussDiagram) :
    (G.word.map endPoint).map (letter (signOf G)) = G.word := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id G.word]
  refine List.map_congr_left fun x hx => ?_
  rcases x with a | a
  · change Sum.inl (a.1, signOf G a.1) = Sum.inl a
    rw [signOf_fst G (_root_.WKnot.mem_tails.2 hx)]
  · change Sum.inr (a.1, signOf G a.1) = Sum.inr a
    rw [signOf_fst G (_root_.WKnot.mem_tails.2 (G.valid_word.inr_mem_iff.1 hx))]

theorem isArrowWord_map_endPoint (G : LongGaussDiagram) : IsArrowWord (G.word.map endPoint) := by
  refine ⟨List.Nodup.of_map (letter (signOf G)) ?_, fun a => ?_⟩
  · rw [map_letter_map_endPoint]
    exact G.valid_word.nodup
  · have h1 := mem_map_letter_inl (s := signOf G) (w := G.word.map endPoint) (a := (a, signOf G a))
    have h2 := mem_map_letter_inr (s := signOf G) (w := G.word.map endPoint) (a := (a, signOf G a))
    rw [map_letter_map_endPoint] at h1 h2
    simp only [and_true] at h1 h2
    rw [← h1, ← h2, G.valid_word.inr_mem_iff]

/-- A Gauss diagram with numbered arrows, its numbers being taken as names. -/
def ofLong (G : LongGaussDiagram) : GaussDiagram where
  ends := G.word.map endPoint
  sign := signOf G
  isArrowWord := isArrowWord_map_endPoint G

theorem signedWord_ofLong (G : LongGaussDiagram) : signedWord (ofLong G) = G.word :=
  map_letter_map_endPoint G

/-- Every Gauss diagram with numbered arrows comes from one with named arrows. -/
@[simp] theorem toLong_ofLong (G : LongGaussDiagram) : toLong (ofLong G) = G := by
  rw [toLong, signedWord_ofLong, G.ofWord_word]

/-! ### Renaming -/

/-- The Gauss diagram `D'` arises from `D` by renaming the arrows with `f`: the names of different
arrows stay different and the arrows keep their signs. -/
structure IsRenaming (f : ℕ → ℕ) (D D' : GaussDiagram) : Prop where
  injOn : Set.InjOn f D.arrows
  ends_eq : D'.ends = rename f D.ends
  sign_eq : ∀ a ∈ D.arrows, D'.sign (f a) = D.sign a

theorem mem_arrows_iff {D : GaussDiagram} {a : ℕ} :
    a ∈ D.arrows ↔ (a, ArrowEnd.tail) ∈ D.ends := by
  rw [GaussDiagram.arrows, List.mem_toFinset, Canon.FiniteType.WKnot.mem_tails]

theorem fst_mem_arrows {D : GaussDiagram} {e : EndPoint ℕ} (he : e ∈ D.ends) :
    e.1 ∈ D.arrows := by
  rw [GaussDiagram.arrows, List.mem_toFinset]
  exact D.isArrowWord.mem_tails_fst he

theorem arrows_signedWord (D : GaussDiagram) :
    _root_.WKnot.arrows (signedWord D) = (fun a => (a, D.sign a)) '' ↑D.arrows := by
  ext a
  rw [(valid_signedWord D).mem_arrows_iff, _root_.WKnot.mem_tails, signedWord, mem_map_letter_inl,
    Set.mem_image]
  constructor
  · rintro ⟨h, e⟩
    exact ⟨a.1, mem_arrows_iff.2 h, by rw [← e]⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨mem_arrows_iff.1 hb, rfl⟩

theorem IsRenaming.signedWord_eq {f : ℕ → ℕ} {D D' : GaussDiagram} (h : IsRenaming f D D') :
    signedWord D' =
      (signedWord D).map (Sum.map (fun a => (f a.1, a.2)) fun a => (f a.1, a.2)) := by
  rw [signedWord, signedWord, h.ends_eq, rename, List.map_map, List.map_map]
  refine List.map_congr_left fun e he => ?_
  have hs := h.sign_eq _ (fst_mem_arrows he)
  rcases e with ⟨a, _ | _⟩ <;> simp [hs]

/-- Renaming the arrows of a diagram does not change the diagram with numbered arrows. -/
theorem IsRenaming.toLong_eq {f : ℕ → ℕ} {D D' : GaussDiagram} (h : IsRenaming f D D') :
    toLong D' = toLong D := by
  rw [toLong, h.signedWord_eq, toLong]
  refine LongGaussDiagram.ofWord_map (fun a : ℕ × ℤˣ => (f a.1, a.2)) (fun _ => rfl) _ ?_
  rw [arrows_signedWord]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
  rw [h.injOn ha hb (congrArg Prod.fst e)]

/-- The number of an arrow of `D` in the diagram with numbered arrows. -/
def number (D : GaussDiagram) (a : ℕ) : ℕ :=
  (Canon.FiniteType.WKnot.tails D.ends).idxOf a

theorem idxOf_tails_signedWord (D : GaussDiagram) (a : ℕ) :
    (_root_.WKnot.tails (signedWord D)).idxOf (a, D.sign a) = number D a := by
  rw [signedWord, tails_map_letter, number]
  exact _root_.WKnot.idxOf_map_of_injOn (f := fun a => (a, D.sign a)) fun b _ e =>
    congrArg Prod.fst e

theorem word_toLong (D : GaussDiagram) :
    (toLong D).word = (signedWord D).map
      (Sum.map (fun a => (number D a.1, a.2)) fun a => (number D a.1, a.2)) := by
  rw [toLong, LongGaussDiagram.word_ofWord_eq_map (valid_signedWord D)]
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
  rcases e with ⟨a, _ | _⟩ <;> simp [idxOf_tails_signedWord]

theorem number_injOn (D : GaussDiagram) : Set.InjOn (number D) D.arrows := by
  intro a ha b hb e
  rw [Finset.mem_coe, GaussDiagram.arrows, List.mem_toFinset] at ha
  exact (List.idxOf_inj ha).1 e

/-- Numbering the arrows of a diagram in the order of their tails is a renaming. -/
theorem isRenaming_ofLong_toLong (D : GaussDiagram) :
    IsRenaming (number D) D (ofLong (toLong D)) := by
  refine ⟨number_injOn D, ?_, fun a ha => ?_⟩
  · change (toLong D).word.map endPoint = _
    rw [word_toLong, signedWord, rename, List.map_map, List.map_map]
    refine List.map_congr_left fun e _ => ?_
    rcases e with ⟨a, _ | _⟩ <;> rfl
  · refine signOf_fst (toLong D) (a := (number D a, D.sign a)) ?_
    rw [_root_.WKnot.mem_tails, word_toLong, List.mem_map]
    exact ⟨Sum.inl (a, D.sign a), List.mem_map.2 ⟨_, mem_arrows_iff.1 ha, rfl⟩, rfl⟩

/-! ### Marked places of a word -/

/-- Two consecutive letters different from two other consecutive ones stand before or after
them. -/
theorem pair_infix_or {α : Type*} {u v : List α} {x y p q : α}
    (h : [p, q] <:+: u ++ x :: y :: v) (hpx : p ≠ x) (hpy : p ≠ y) (hqx : q ≠ x) :
    [p, q] <:+: u ∨ [p, q] <:+: v := by
  induction u with
  | nil =>
    right
    rcases List.infix_cons_iff.1 h with h | h
    · exact absurd (List.cons_prefix_cons.1 h).1 hpx
    rcases List.infix_cons_iff.1 h with h | h
    · exact absurd (List.cons_prefix_cons.1 h).1 hpy
    · exact h
  | cons z u ih =>
    rw [List.cons_append] at h
    rcases List.infix_cons_iff.1 h with h | h
    · obtain ⟨rfl, h'⟩ := List.cons_prefix_cons.1 h
      rcases u with _ | ⟨z, u⟩
      · exact absurd (List.cons_prefix_cons.1 h').1 hqx
      · obtain ⟨rfl, -⟩ := List.cons_prefix_cons.1 h'
        exact Or.inl ⟨[], u, rfl⟩
    · exact (ih h).imp_left List.infix_cons

theorem exists_perm_three : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j ∧ σ 2 = k := by
  decide

/-- Three pairs of consecutive end points without common elements are three marked places. -/
theorem exists_insertAt {w : List (EndPoint ℕ)} {p q : Fin 3 → EndPoint ℕ}
    (h : ∀ i, [p i, q i] <:+: w)
    (hd : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ q j ∧ q i ≠ p j) :
    ∃ outer order, w = insertAt outer order fun i => [p i, q i] := by
  have split : ∀ {u v : List (EndPoint ℕ)} (i j : Fin 3), i ≠ j →
      [p i, q i] <:+: u ++ p j :: q j :: v → [p i, q i] <:+: u ∨ [p i, q i] <:+: v :=
    fun i j hij h => pair_infix_or h (hd i j hij).1 (hd i j hij).2.1 (hd i j hij).2.2
  have fill : ∀ (i j k : Fin 3) (a b c d : List (EndPoint ℕ)), i ≠ j → i ≠ k → j ≠ k →
      w = a ++ p i :: q i :: (b ++ p j :: q j :: (c ++ p k :: q k :: d)) →
      ∃ outer order, w = insertAt outer order fun i => [p i, q i] := by
    intro i j k a b c d hij hik hjk hw
    obtain ⟨σ, rfl, rfl, rfl⟩ := exists_perm_three i j k hij hik hjk
    exact ⟨![a, b, c, d], σ, by simp [insertAt, hw]⟩
  obtain ⟨u, v, hw⟩ := _root_.WKnot.pair_infix_iff.1 (h 0)
  rcases split 1 0 (by decide) (hw ▸ h 1) with h1 | h1 <;>
    rcases split 2 0 (by decide) (hw ▸ h 2) with h2 | h2 <;>
    obtain ⟨a, b, rfl⟩ := _root_.WKnot.pair_infix_iff.1 h1
  · rcases split 2 1 (by decide) h2 with h3 | h3 <;>
      obtain ⟨c, d, rfl⟩ := _root_.WKnot.pair_infix_iff.1 h3
    · exact fill 2 1 0 c d b v (by decide) (by decide) (by decide) (by simp [hw])
    · exact fill 1 2 0 a c d v (by decide) (by decide) (by decide) (by simp [hw])
  · obtain ⟨c, d, rfl⟩ := _root_.WKnot.pair_infix_iff.1 h2
    exact fill 1 0 2 a b c d (by decide) (by decide) (by decide) (by simp [hw])
  · obtain ⟨c, d, rfl⟩ := _root_.WKnot.pair_infix_iff.1 h2
    exact fill 2 0 1 c d a b (by decide) (by decide) (by decide) (by simp [hw])
  · rcases split 2 1 (by decide) h2 with h3 | h3 <;>
      obtain ⟨c, d, rfl⟩ := _root_.WKnot.pair_infix_iff.1 h3
    · exact fill 0 2 1 u c d b (by decide) (by decide) (by decide) (by simp [hw])
    · exact fill 0 1 2 u a c d (by decide) (by decide) (by decide) (by simp [hw])

/-- Three marked places with two letters each, without common elements. -/
theorem exists_insertAt_site {w : List (EndPoint ℕ)} {site : Fin 3 → List (EndPoint ℕ)}
    (h : ∀ i, site i <:+: w) (hl : ∀ i, (site i).length = 2)
    (hd : ∀ i j, i ≠ j → List.Disjoint (site i) (site j)) :
    ∃ outer order, w = insertAt outer order site := by
  choose p q hpq using fun i => List.length_eq_two.1 (hl i)
  obtain rfl : site = fun i => [p i, q i] := funext hpq
  exact exists_insertAt h fun i j hij => ⟨fun e => hd i j hij (a := p i) (by simp) (by simp [e]),
    fun e => hd i j hij (a := p i) (by simp) (by simp [e]),
    fun e => hd i j hij (a := q i) (by simp) (by simp [e])⟩

/-- Two marked places with two letters each, without common elements, and an empty one. -/
theorem exists_insertAt_two {w : List (EndPoint ℕ)} {p q p' q' : EndPoint ℕ} (h : [p, q] <:+: w)
    (h' : [p', q'] <:+: w) (h1 : p' ≠ p) (h2 : p' ≠ q) (h3 : q' ≠ p) :
    ∃ outer order, w = insertAt outer order ![[p, q], [p', q'], []] := by
  obtain ⟨u, v, rfl⟩ := _root_.WKnot.pair_infix_iff.1 h
  rcases pair_infix_or h' h1 h2 h3 with h' | h' <;>
    obtain ⟨a, b, rfl⟩ := _root_.WKnot.pair_infix_iff.1 h'
  · exact ⟨![a, b, v, []], Equiv.swap 0 1, by simp [insertAt, Equiv.swap_apply_of_ne_of_ne]⟩
  · exact ⟨![u, a, b, []], 1, by simp [insertAt]⟩

theorem insertAt_perm (outer : Fin 4 → List (EndPoint ℕ)) (order : Equiv.Perm (Fin 3))
    (site : Fin 3 → List (EndPoint ℕ)) :
    (insertAt outer order site).Perm
      ((List.ofFn outer).flatten ++ (List.ofFn site).flatten) := by
  have h : (List.ofFn (site ∘ order)).flatten.Perm (List.ofFn site).flatten :=
    (Equiv.Perm.ofFn_comp_perm order site).flatten
  refine List.Perm.trans (List.perm_iff_count.2 fun x => ?_) (h.append_left _)
  simp [insertAt, List.ofFn_succ, Fin.succ_one_eq_two]
  omega

theorem insertAt_perm_insertAt (outer : Fin 4 → List (EndPoint ℕ)) (order : Equiv.Perm (Fin 3))
    {site site' : Fin 3 → List (EndPoint ℕ)} (h : ∀ j, (site j).Perm (site' j)) :
    (insertAt outer order site).Perm (insertAt outer order site') :=
  (((((((List.Perm.refl _).append (h _)).append_right _).append (h _)).append_right _).append
    (h _)).append_right _)

theorem notMem_site {outer : Fin 4 → List (EndPoint ℕ)} {order : Equiv.Perm (Fin 3)}
    {site : Fin 3 → List (EndPoint ℕ)} (h : (insertAt outer order site).Nodup) {e : EndPoint ℕ}
    {i : Fin 4} (he : e ∈ outer i) (j : Fin 3) : e ∉ site j := by
  have hn := (insertAt_perm outer order site).nodup_iff.1 h
  intro he'
  exact List.disjoint_of_nodup_append hn
    (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, he⟩)
    (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨j, rfl⟩, he'⟩)

theorem disjoint_site_zero_one {outer : Fin 4 → List (EndPoint ℕ)} {order : Equiv.Perm (Fin 3)}
    {site : Fin 3 → List (EndPoint ℕ)} (h : (insertAt outer order site).Nodup) :
    List.Disjoint (site 0) (site 1) := by
  have hn := ((insertAt_perm outer order site).nodup_iff.1 h).of_append_right
  rw [List.nodup_flatten] at hn
  simp only [List.ofFn_succ, List.pairwise_cons] at hn
  exact hn.2.1 _ (by simp)

theorem site_infix (outer : Fin 4 → List (EndPoint ℕ)) (order : Equiv.Perm (Fin 3))
    (site : Fin 3 → List (EndPoint ℕ)) (j : Fin 3) : site j <:+: insertAt outer order site := by
  obtain ⟨k, rfl⟩ := order.surjective j
  unfold insertAt
  fin_cases k
  · exact ⟨outer 0, outer 1 ++ site (order 1) ++ outer 2 ++ site (order 2) ++ outer 3, by simp⟩
  · exact ⟨outer 0 ++ site (order 0) ++ outer 1, outer 2 ++ site (order 2) ++ outer 3, by simp⟩
  · exact ⟨outer 0 ++ site (order 0) ++ outer 1 ++ site (order 1) ++ outer 2, outer 3, by simp⟩

theorem map_insertAt {outer : Fin 4 → List (EndPoint ℕ)} {order : Equiv.Perm (Fin 3)}
    {site site' : Fin 3 → List (EndPoint ℕ)} {f : EndPoint ℕ → EndPoint ℕ}
    (ho : ∀ i, ∀ e ∈ outer i, f e = e) (hs : ∀ j, (site j).map f = site' j) :
    (insertAt outer order site).map f = insertAt outer order site' := by
  have ho' : ∀ i, (outer i).map f = outer i := fun i => by
    conv_rhs => rw [← List.map_id (outer i)]
    exact List.map_congr_left (ho i)
  simp only [insertAt, List.map_append, ho', hs]

theorem filter_insertAt {outer : Fin 4 → List (EndPoint ℕ)} {order : Equiv.Perm (Fin 3)}
    {site site' : Fin 3 → List (EndPoint ℕ)} {f : EndPoint ℕ → Bool}
    (ho : ∀ i, ∀ e ∈ outer i, f e = true) (hs : ∀ j, (site j).filter f = site' j) :
    (insertAt outer order site).filter f = insertAt outer order site' := by
  have ho' : ∀ i, (outer i).filter f = outer i := fun i => List.filter_eq_self.2 (ho i)
  simp only [insertAt, List.filter_append, ho', hs]

/-- The exchange of letters of a third Reidemeister move reverses the letters at each of the three
marked places. -/
theorem triangleSwap_insertAt (s : ℕ → ℤˣ) {outer : Fin 4 → List (EndPoint ℕ)}
    {order : Equiv.Perm (Fin 3)} {site : Fin 3 → List (EndPoint ℕ)} {a b c : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hn : (insertAt outer order site).Nodup)
    (h0 : site 0 = [(a, .tail), (b, .tail)] ∨ site 0 = [(b, .tail), (a, .tail)])
    (h1 : site 1 = [(a, .head), (c, .tail)] ∨ site 1 = [(c, .tail), (a, .head)])
    (h2 : site 2 = [(b, .head), (c, .head)] ∨ site 2 = [(c, .head), (b, .head)]) :
    triangleSwap (a, s a) (b, s b) (c, s c) ((insertAt outer order site).map (letter s)) =
      (insertAt outer order fun j => (site j).reverse).map (letter s) := by
  let π : EndPoint ℕ → EndPoint ℕ := fun e =>
    Equiv.swap (a, ArrowEnd.tail) (b, ArrowEnd.tail)
      (Equiv.swap (a, ArrowEnd.head) (c, ArrowEnd.tail)
        (Equiv.swap (b, ArrowEnd.head) (c, ArrowEnd.head) e))
  have hπ : ∀ w : List (EndPoint ℕ),
      triangleSwap (a, s a) (b, s b) (c, s c) (w.map (letter s)) = (w.map π).map (letter s) := by
    intro w
    simp only [triangleSwap, swapLetters, List.map_map]
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply, π, (letter_injective s).map_swap, letter_tail, letter_head]
  have hmem : ∀ e : EndPoint ℕ, (∀ j, e ∉ site j) → π e = e := by
    intro e he
    have e0 := he 0
    have e1 := he 1
    have e2 := he 2
    have n0 : e ≠ (a, .tail) ∧ e ≠ (b, .tail) := by
      rcases h0 with h | h <;> rw [h] at e0 <;> simp_all
    have n1 : e ≠ (a, .head) ∧ e ≠ (c, .tail) := by
      rcases h1 with h | h <;> rw [h] at e1 <;> simp_all
    have n2 : e ≠ (b, .head) ∧ e ≠ (c, .head) := by
      rcases h2 with h | h <;> rw [h] at e2 <;> simp_all
    simp only [π]
    rw [Equiv.swap_apply_of_ne_of_ne n2.1 n2.2, Equiv.swap_apply_of_ne_of_ne n1.1 n1.2,
      Equiv.swap_apply_of_ne_of_ne n0.1 n0.2]
  rw [hπ]
  congr 1
  refine map_insertAt (fun i e he => hmem e fun j => notMem_site hn he j) fun j => ?_
  fin_cases j
  · rcases h0 with h | h <;> simp [h, π, Equiv.swap_apply_def, hab, hac, hbc, hab.symm]
  · rcases h1 with h | h <;>
      simp [h, π, Equiv.swap_apply_def, hab, hac, hac.symm, hbc.symm]
  · rcases h2 with h | h <;>
      simp [h, π, Equiv.swap_apply_def, hbc, hab.symm, hac.symm, hbc.symm]

/-! ### The moves -/

theorem infix_map_letter {s : ℕ → ℤˣ} {w : List (EndPoint ℕ)} {e e' : EndPoint ℕ}
    (h : [e, e'] <:+: w) : [letter s e, letter s e'] <:+: w.map (letter s) := by
  simpa using h.map (letter s)

theorem adjacent_map_letter {s : ℕ → ℤˣ} {w : List (EndPoint ℕ)} {e e' : EndPoint ℕ}
    {l : List (EndPoint ℕ)} (h : l <:+: w) (hl : l = [e, e'] ∨ l = [e', e]) :
    Adjacent (w.map (letter s)) (letter s e) (letter s e') := by
  rcases hl with rfl | rfl
  · exact Or.inl (infix_map_letter h)
  · exact Or.inr (infix_map_letter h)

theorem units_mul_eq_ite : ∀ ε ε' : ℤˣ, ε * ε' = if ε = ε' then 1 else -1 := by
  decide

theorem units_mul_eq_mul : ∀ a b c : ℤˣ, a * b = a * c * (b * c) ∧ b * c = a * b * (a * c) := by
  decide

/-- In a word without repetitions, the order sign of two consecutive letters. -/
theorem orderSign_map_letter {s : ℕ → ℤˣ} {w : List (EndPoint ℕ)} (hw : w.Nodup)
    {e e' : EndPoint ℕ} {l : List (EndPoint ℕ)} (h : l <:+: w) {ε ε' : ℤˣ}
    (hl : l = if ε = ε' then [e, e'] else [e', e]) :
    orderSign (w.map (letter s)) (letter s e) (letter s e') = ε * ε' := by
  rw [units_mul_eq_ite]
  unfold orderSign
  by_cases he : ε = ε'
  · rw [if_pos he] at hl
    subst hl
    rw [if_pos (infix_map_letter h), if_pos he]
  · rw [if_neg he] at hl
    subst hl
    rw [if_neg (_root_.WKnot.not_pair_infix_symm (hw.map (letter_injective s))
      (infix_map_letter h)), if_neg he]

/-- Exchanging two consecutive end points exchanges two letters of the signed word. -/
theorem swapLetters_map_letter (s : ℕ → ℤˣ) {u v : List (EndPoint ℕ)} {e e' : EndPoint ℕ}
    (h : (u ++ [e, e'] ++ v).Nodup) :
    swapLetters (letter s e) (letter s e') ((u ++ [e, e'] ++ v).map (letter s)) =
      (u ++ [e', e] ++ v).map (letter s) := by
  have h' := h.map (letter_injective s)
  simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append,
    List.nil_append] at h' ⊢
  obtain ⟨h1, h2, h3, h4, -⟩ := _root_.WKnot.nodup_pair h'
  exact _root_.WKnot.swapLetters_pair h1 h2 h3 h4

theorem arrowOf_letter (s : ℕ → ℤˣ) (e : EndPoint ℕ) :
    _root_.WKnot.arrowOf (letter s e) = (e.1, s e.1) := by
  rcases e with ⟨a, _ | _⟩ <;> rfl

/-- Deleting an arrow from the signed word. -/
theorem deleteArrow_map_letter (s : ℕ → ℤˣ) (a : ℕ) (w : List (EndPoint ℕ)) :
    deleteArrow (a, s a) (w.map (letter s)) =
      (w.filter fun e => decide (e.1 ≠ a)).map (letter s) := by
  unfold deleteArrow
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun e _ => ?_
  simp only [Function.comp_apply, arrowOf_letter, ne_eq, decide_eq_decide, not_iff_not,
    Prod.mk.injEq, and_iff_left_iff_imp]
  rintro rfl
  rfl

/-- Deleting two arrows empties the places marked by their ends. -/
theorem filter_insertAt_arrows {outer : Fin 4 → List (EndPoint ℕ)}
    {order : Equiv.Perm (Fin 3)} {a b : ℕ} {under : List (EndPoint ℕ)}
    (hu : under = [(a, .head), (b, .head)] ∨ under = [(b, .head), (a, .head)])
    (hn : (insertAt outer order ![[(a, .tail), (b, .tail)], under, []]).Nodup) :
    (insertAt outer order ![[(a, .tail), (b, .tail)], under, []]).filter
        (fun e => decide (e.1 ≠ b) && decide (e.1 ≠ a)) =
      insertAt outer order ![[], [], []] := by
  refine filter_insertAt (fun i e he => ?_) fun j => ?_
  · have h0 : e ∉ [(a, ArrowEnd.tail), (b, ArrowEnd.tail)] := notMem_site hn he 0
    have h1 : e ∉ under := notMem_site hn he 1
    rcases e with ⟨c, _ | _⟩ <;> rcases hu with rfl | rfl <;> simp_all
  · fin_cases j
    · simp
    · rcases hu with rfl | rfl <;> simp
    · rfl

theorem deleteArrow_insertAt (s : ℕ → ℤˣ) {outer : Fin 4 → List (EndPoint ℕ)}
    {order : Equiv.Perm (Fin 3)} {a b : ℕ} {under : List (EndPoint ℕ)}
    (hu : under = [(a, .head), (b, .head)] ∨ under = [(b, .head), (a, .head)])
    (hn : (insertAt outer order ![[(a, .tail), (b, .tail)], under, []]).Nodup) :
    deleteArrow (b, s b) (deleteArrow (a, s a)
      ((insertAt outer order ![[(a, .tail), (b, .tail)], under, []]).map (letter s))) =
        (insertAt outer order ![[], [], []]).map (letter s) := by
  rw [deleteArrow_map_letter, deleteArrow_map_letter, List.filter_filter,
    filter_insertAt_arrows hu hn]

/-- The long w-knot with numbered arrows of a diagram does not change under the steps. -/
theorem mk_toLong_eq_of_step {D D' : GaussDiagram} (h : GaussDiagram.Step D D') :
    _root_.WKnot.LongWKnot.mk (toLong D) = _root_.WKnot.LongWKnot.mk (toLong D') := by
  have hv := valid_signedWord D
  have hn := D.isArrowWord.nodup
  cases h with
  | relabel f inj ends_eq sign_eq =>
    rw [IsRenaming.toLong_eq ⟨inj, ends_eq, sign_eq⟩]
  | r1s u v a ends_eq ends_eq' sign_eq =>
    have hi : [(a, ArrowEnd.tail), (a, ArrowEnd.head)] <:+: D.ends := ⟨u, v, ends_eq.symm⟩
    have h := _root_.WKnot.r1sMove_ofWord hv (adjacent_map_letter hi (Or.inl rfl))
    rw [toLong, toLong, signedWord, signedWord, ends_eq', sign_eq,
      ← swapLetters_map_letter D.sign (ends_eq ▸ hn), ← ends_eq]
    exact _root_.WKnot.LongWKnot.mk_eq_of_wMove (Or.inl h)
  | r2 outer order a b under under_eq ends_eq ends_eq' opposite sign_eq =>
    have h0 : [(a, ArrowEnd.tail), (b, ArrowEnd.tail)] <:+: D.ends :=
      ends_eq ▸ site_infix outer order ![_, under, []] 0
    have h1 : under <:+: D.ends :=
      ends_eq ▸ site_infix outer order ![[(a, .tail), (b, .tail)], _, []] 1
    have h := _root_.WKnot.r2Move_ofWord (a := (a, D.sign a)) (b := (b, D.sign b)) hv
      (by rw [opposite, neg_neg]) (adjacent_map_letter h0 (Or.inl rfl))
      (adjacent_map_letter h1 under_eq)
    rw [toLong, toLong, signedWord, signedWord, ends_eq', sign_eq,
      ← deleteArrow_insertAt D.sign under_eq (ends_eq ▸ hn), ← ends_eq]
    exact _root_.WKnot.LongWKnot.mk_eq_of_wMove (Or.inr (Or.inl h))
  | r3 outer order a b c top middle bottom top_eq middle_eq bottom_eq ends_eq ends_eq' sign_eq =>
    have h0 : top <:+: D.ends := ends_eq ▸ site_infix outer order ![_, middle, bottom] 0
    have h1 : middle <:+: D.ends := ends_eq ▸ site_infix outer order ![top, _, bottom] 1
    have h2 : bottom <:+: D.ends := ends_eq ▸ site_infix outer order ![top, middle, _] 2
    have e0 := ite_eq_or_eq (D.sign a = D.sign b) [(a, ArrowEnd.tail), (b, ArrowEnd.tail)]
      [(b, ArrowEnd.tail), (a, ArrowEnd.tail)]
    have e1 := ite_eq_or_eq (D.sign a = D.sign c) [(a, ArrowEnd.head), (c, ArrowEnd.tail)]
      [(c, ArrowEnd.tail), (a, ArrowEnd.head)]
    have e2 := ite_eq_or_eq (D.sign b = D.sign c) [(b, ArrowEnd.head), (c, ArrowEnd.head)]
      [(c, ArrowEnd.head), (b, ArrowEnd.head)]
    rw [← top_eq] at e0
    rw [← middle_eq] at e1
    rw [← bottom_eq] at e2
    have n0 : top.Nodup := hn.sublist h0.sublist
    have n1 : middle.Nodup := hn.sublist h1.sublist
    have n2 : bottom.Nodup := hn.sublist h2.sublist
    have hab : a ≠ b := by
      rcases e0 with rfl | rfl <;> simp at n0 <;> tauto
    have hbc : b ≠ c := by
      rcases e2 with rfl | rfl <;> simp at n2 <;> tauto
    have hac : a ≠ c := by
      have hd : List.Disjoint top middle := disjoint_site_zero_one (ends_eq ▸ hn)
      rintro rfl
      exact hd (a := (a, .tail)) (by rcases e0 with e | e <;> simp [e])
        (by rcases e1 with e | e <;> simp [e])
    have o0 := orderSign_map_letter (s := D.sign) hn h0 top_eq
    have o1 := orderSign_map_letter (s := D.sign) hn h1 middle_eq
    have o2 := orderSign_map_letter (s := D.sign) hn h2 bottom_eq
    have h := _root_.WKnot.r3Move_ofWord (a := (a, D.sign a)) (b := (b, D.sign b))
      (c := (c, D.sign c)) hv (fun e => hac (congrArg Prod.fst e)) (adjacent_map_letter h0 e0)
      (adjacent_map_letter h1 e1) (adjacent_map_letter h2 e2)
      ((units_mul_eq_mul _ _ _).1.trans (congrArg₂ _ o1.symm o2.symm))
      ((units_mul_eq_mul _ _ _).2.trans (congrArg₂ _ o0.symm o1.symm))
    have hs : (fun j => (![top, middle, bottom] j).reverse) =
        ![top.reverse, middle.reverse, bottom.reverse] := by
      funext j
      fin_cases j <;> rfl
    rw [toLong, toLong, signedWord, signedWord, ends_eq', sign_eq, ← hs,
      ← triangleSwap_insertAt D.sign hab hac hbc (ends_eq ▸ hn) e0 e1 e2, ← ends_eq]
    exact _root_.WKnot.LongWKnot.mk_eq_of_wMove (Or.inr (Or.inr (Or.inl h)))
  | oc u v a b ends_eq ends_eq' sign_eq =>
    have hi : [(a, ArrowEnd.tail), (b, ArrowEnd.tail)] <:+: D.ends := ⟨u, v, ends_eq.symm⟩
    have h := _root_.WKnot.ocMove_ofWord hv (infix_map_letter hi)
    rw [toLong, toLong, signedWord, signedWord, ends_eq', sign_eq,
      ← swapLetters_map_letter D.sign (ends_eq ▸ hn), ← ends_eq]
    exact _root_.WKnot.LongWKnot.mk_eq_of_wMove (Or.inr (Or.inr (Or.inr h)))

theorem isArrowWord_perm {w w' : List (EndPoint ℕ)} (h : IsArrowWord w) (p : w.Perm w') :
    IsArrowWord w' :=
  ⟨p.nodup_iff.1 h.nodup, fun a => by rw [← p.mem_iff, ← p.mem_iff, h.tail_mem_iff]⟩

theorem knot_ofLong_toLong (D : GaussDiagram) : (ofLong (toLong D)).knot = D.knot :=
  (Quot.sound (GaussDiagram.Step.relabel D _ _ (isRenaming_ofLong_toLong D).injOn
    (isRenaming_ofLong_toLong D).ends_eq (isRenaming_ofLong_toLong D).sign_eq)).symm

theorem infix_ends_ofLong {G : LongGaussDiagram} {x y : (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ)}
    (h : [x, y] <:+: G.word) : [endPoint x, endPoint y] <:+: (ofLong G).ends :=
  h.map endPoint

theorem letter_endPoint {G : LongGaussDiagram} {x : (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ)} (hx : x ∈ G.word) :
    letter (signOf G) (endPoint x) = x := by
  rcases x with a | a
  · exact congrArg Sum.inl (Prod.ext rfl (signOf_fst G (_root_.WKnot.mem_tails.2 hx)))
  · exact congrArg Sum.inr (Prod.ext rfl (signOf_fst G (_root_.WKnot.mem_tails.2
      (G.valid_word.inr_mem_iff.1 hx))))

/-- If exchanging two consecutive end points does not change the long w-knot, then neither does
exchanging the letters. -/
theorem knot_ofLong_swapLetters {G : LongGaussDiagram} {x y : (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ)}
    (h : [x, y] <:+: G.word)
    (hs : ∀ (u v : List (EndPoint ℕ)) (D : GaussDiagram),
      (ofLong G).ends = u ++ [endPoint x, endPoint y] ++ v →
      D.ends = u ++ [endPoint y, endPoint x] ++ v → D.sign = signOf G →
      (ofLong G).knot = D.knot) :
    (ofLong G).knot = (ofLong (LongGaussDiagram.ofWord (swapLetters x y G.word))).knot := by
  obtain ⟨u, v, e⟩ := infix_ends_ofLong h
  have hA := (ofLong G).isArrowWord
  rw [← e] at hA
  have e' := swapLetters_map_letter (signOf G) hA.nodup
  rw [e, letter_endPoint (h.subset (by simp)), letter_endPoint (h.subset (by simp))] at e'
  change swapLetters x y (signedWord (ofLong G)) = _ at e'
  rw [signedWord_ofLong] at e'
  rw [e']
  let D : GaussDiagram := ⟨u ++ [endPoint y, endPoint x] ++ v, signOf G,
    isArrowWord_perm hA (((List.Perm.swap _ _ _).append_left u).append_right v)⟩
  exact (hs u v D e.symm rfl rfl).trans (knot_ofLong_toLong D).symm

/-- The second Reidemeister move, in terms of named arrows. -/
theorem knot_ofLong_deleteArrow {G : LongGaussDiagram} {a b : ℕ × ℤˣ} (hab : b.2 = -a.2)
    (h0 : [Sum.inl a, Sum.inl b] <:+: G.word) (h1 : Adjacent G.word (Sum.inr a) (Sum.inr b)) :
    (ofLong G).knot =
      (ofLong (LongGaussDiagram.ofWord (deleteArrow b (deleteArrow a G.word)))).knot := by
  have ha : a ∈ _root_.WKnot.tails G.word := _root_.WKnot.mem_tails.2 (h0.subset (by simp))
  have hb : b ∈ _root_.WKnot.tails G.word := _root_.WKnot.mem_tails.2 (h0.subset (by simp))
  have ea : a = (a.1, signOf G a.1) := Prod.ext rfl (signOf_fst G ha).symm
  have eb : b = (b.1, signOf G b.1) := Prod.ext rfl (signOf_fst G hb).symm
  obtain ⟨under, hu, hi⟩ : ∃ under : List (EndPoint ℕ),
      (under = [(a.1, .head), (b.1, .head)] ∨ under = [(b.1, .head), (a.1, .head)]) ∧
        under <:+: (ofLong G).ends := by
    rcases h1 with h | h
    · exact ⟨_, Or.inl rfl, infix_ends_ofLong h⟩
    · exact ⟨_, Or.inr rfl, infix_ends_ofLong h⟩
  obtain ⟨outer, order, e⟩ : ∃ outer order, (ofLong G).ends =
      insertAt outer order ![[(a.1, .tail), (b.1, .tail)], under, []] := by
    rcases hu with rfl | rfl <;>
      exact exists_insertAt_two (infix_ends_ofLong h0) hi (by simp) (by simp) (by simp)
  have hA := (ofLong G).isArrowWord
  have hd := deleteArrow_insertAt (signOf G) hu (e ▸ hA.nodup)
  rw [← e, ← ea, ← eb] at hd
  change deleteArrow b (deleteArrow a (signedWord (ofLong G))) = _ at hd
  rw [signedWord_ofLong] at hd
  rw [hd]
  have hs : signOf G a.1 = -signOf G b.1 := by
    rw [signOf_fst G ha, signOf_fst G hb, hab, neg_neg]
  have hD := hA.filter fun c => decide (c ≠ b.1) && decide (c ≠ a.1)
  rw [e, filter_insertAt_arrows hu (e ▸ hA.nodup)] at hD
  let D : GaussDiagram := ⟨insertAt outer order ![[], [], []], signOf G, hD⟩
  exact (Quot.sound (GaussDiagram.Step.r2 (ofLong G) D outer order _ _ under hu e rfl hs rfl)).trans
    (knot_ofLong_toLong D).symm

theorem order_of_adjacent {w : List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ))} {x y : (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ)}
    (h : Adjacent w x y) : (orderSign w x y = 1 → [x, y] <:+: w) ∧
      (orderSign w x y ≠ 1 → [y, x] <:+: w) := by
  unfold orderSign
  by_cases h' : [x, y] <:+: w
  · simp [h']
  · simpa [h'] using h.resolve_left h'

theorem eq_mul_of_eq_mul : ∀ x t m : ℤˣ, x = t * m → m = t * x := by
  decide

theorem signs_or_aux : ∀ a b c t : ℤˣ,
    ((t = 1 ↔ a = b) ∧ (t * (b * c) = 1 ↔ a = c) ∧ (t * (b * c) * (a * b) = 1 ↔ b = c)) ∨
      ((t = 1 ↔ a ≠ b) ∧ (t * (b * c) = 1 ↔ a ≠ c) ∧ (t * (b * c) * (a * b) = 1 ↔ b ≠ c)) := by
  decide

/-- The signs of the crossings of a triangle determine the order of the crossings on each strand up
to the reversal of all three orders. -/
theorem signs_or {a b c t m l : ℤˣ} (h1 : a * b = m * l) (h2 : b * c = t * m) :
    ((t = 1 ↔ a = b) ∧ (m = 1 ↔ a = c) ∧ (l = 1 ↔ b = c)) ∨
      ((t = 1 ↔ a ≠ b) ∧ (m = 1 ↔ a ≠ c) ∧ (l = 1 ↔ b ≠ c)) := by
  obtain rfl := eq_mul_of_eq_mul _ _ _ h1
  obtain rfl := eq_mul_of_eq_mul _ _ _ h2
  exact signs_or_aux a b c t

/-- The three marked places of the third Reidemeister move, in the order that the signs of the
crossings prescribe. -/
def triangleSite (s : ℕ → ℤˣ) (a b c : ℕ) : Fin 3 → List (EndPoint ℕ) :=
  ![if s a = s b then [(a, .tail), (b, .tail)] else [(b, .tail), (a, .tail)],
    if s a = s c then [(a, .head), (c, .tail)] else [(c, .tail), (a, .head)],
    if s b = s c then [(b, .head), (c, .head)] else [(c, .head), (b, .head)]]

theorem triangleSite_cases (s : ℕ → ℤˣ) (a b c : ℕ) :
    (triangleSite s a b c 0 = [(a, .tail), (b, .tail)] ∨
        triangleSite s a b c 0 = [(b, .tail), (a, .tail)]) ∧
      (triangleSite s a b c 1 = [(a, .head), (c, .tail)] ∨
        triangleSite s a b c 1 = [(c, .tail), (a, .head)]) ∧
      (triangleSite s a b c 2 = [(b, .head), (c, .head)] ∨
        triangleSite s a b c 2 = [(c, .head), (b, .head)]) :=
  ⟨ite_eq_or_eq _ _ _, ite_eq_or_eq _ _ _, ite_eq_or_eq _ _ _⟩

/-- The three places marked by three different arrows have no common elements. -/
theorem disjoint_sites {site : Fin 3 → List (EndPoint ℕ)} {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (h0 : site 0 = [(a, .tail), (b, .tail)] ∨ site 0 = [(b, .tail), (a, .tail)])
    (h1 : site 1 = [(a, .head), (c, .tail)] ∨ site 1 = [(c, .tail), (a, .head)])
    (h2 : site 2 = [(b, .head), (c, .head)] ∨ site 2 = [(c, .head), (b, .head)]) :
    ∀ i j, i ≠ j → List.Disjoint (site i) (site j) := by
  have d01 : List.Disjoint (site 0) (site 1) := by
    rcases h0 with h | h <;> rcases h1 with h' | h' <;> simp [h, h', hac.symm, hbc.symm]
  have d02 : List.Disjoint (site 0) (site 2) := by
    rcases h0 with h | h <;> rcases h2 with h' | h' <;> simp [h, h']
  have d12 : List.Disjoint (site 1) (site 2) := by
    rcases h1 with h | h <;> rcases h2 with h' | h' <;> simp [h, h', hab.symm, hac.symm]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact d01
  · exact d02
  · exact d01.symm
  · exact absurd rfl hij
  · exact d12
  · exact d02.symm
  · exact d12.symm
  · exact absurd rfl hij

/-- If reversing the letters at the three marked places of a triangle does not change the long
w-knot, then neither does the exchange of letters of a third Reidemeister move. -/
theorem knot_ofLong_triangleSwap_of_site {G : LongGaussDiagram} {a b c : ℕ × ℤˣ}
    (ha : a ∈ _root_.WKnot.tails G.word) (hb : b ∈ _root_.WKnot.tails G.word)
    (hc : c ∈ _root_.WKnot.tails G.word) (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1)
    {site : Fin 3 → List (EndPoint ℕ)}
    (h0 : site 0 = [(a.1, .tail), (b.1, .tail)] ∨ site 0 = [(b.1, .tail), (a.1, .tail)])
    (h1 : site 1 = [(a.1, .head), (c.1, .tail)] ∨ site 1 = [(c.1, .tail), (a.1, .head)])
    (h2 : site 2 = [(b.1, .head), (c.1, .head)] ∨ site 2 = [(c.1, .head), (b.1, .head)])
    (hi : ∀ j, site j <:+: (ofLong G).ends)
    (hk : ∀ outer order (D : GaussDiagram), (ofLong G).ends = insertAt outer order site →
      D.ends = insertAt outer order (fun j => (site j).reverse) → D.sign = signOf G →
      (ofLong G).knot = D.knot) :
    (ofLong G).knot = (ofLong (LongGaussDiagram.ofWord (triangleSwap a b c G.word))).knot := by
  have hA := (ofLong G).isArrowWord
  have ea : a = (a.1, signOf G a.1) := Prod.ext rfl (signOf_fst G ha).symm
  have eb : b = (b.1, signOf G b.1) := Prod.ext rfl (signOf_fst G hb).symm
  have ec : c = (c.1, signOf G c.1) := Prod.ext rfl (signOf_fst G hc).symm
  have hl : ∀ j, (site j).length = 2 := fun j => by
    fin_cases j
    · rcases h0 with d | d <;> simp [d]
    · rcases h1 with d | d <;> simp [d]
    · rcases h2 with d | d <;> simp [d]
  obtain ⟨outer, order, e⟩ := exists_insertAt_site hi hl (disjoint_sites hab hac hbc h0 h1 h2)
  have ht := triangleSwap_insertAt (signOf G) hab hac hbc (e ▸ hA.nodup) h0 h1 h2
  rw [← e, ← ea, ← eb, ← ec] at ht
  change triangleSwap a b c (signedWord (ofLong G)) = _ at ht
  rw [signedWord_ofLong] at ht
  rw [ht]
  let D : GaussDiagram := ⟨insertAt outer order fun j => (site j).reverse, signOf G,
    isArrowWord_perm hA (e ▸ insertAt_perm_insertAt outer order fun j =>
      (List.reverse_perm _).symm)⟩
  exact (hk outer order D e rfl rfl).trans (knot_ofLong_toLong D).symm

/-- The third Reidemeister move, in terms of named arrows. -/
theorem knot_ofLong_triangleSwap {G : LongGaussDiagram} {a b c : ℕ × ℤˣ} (hac : a ≠ c)
    (h0 : Adjacent G.word (Sum.inl a) (Sum.inl b)) (h1 : Adjacent G.word (Sum.inr a) (Sum.inl c))
    (h2 : Adjacent G.word (Sum.inr b) (Sum.inr c))
    (s1 : a.2 * b.2 = orderSign G.word (Sum.inr a) (Sum.inl c) *
      orderSign G.word (Sum.inr b) (Sum.inr c))
    (s2 : b.2 * c.2 = orderSign G.word (Sum.inl a) (Sum.inl b) *
      orderSign G.word (Sum.inr a) (Sum.inl c)) :
    (ofLong G).knot = (ofLong (LongGaussDiagram.ofWord (triangleSwap a b c G.word))).knot := by
  have hG := G.valid_word.nodup
  have ha : a ∈ _root_.WKnot.tails G.word := by
    rw [_root_.WKnot.mem_tails]
    rcases h0 with h | h <;> exact h.subset (by simp)
  have hb : b ∈ _root_.WKnot.tails G.word := by
    rw [_root_.WKnot.mem_tails]
    rcases h0 with h | h <;> exact h.subset (by simp)
  have hc : c ∈ _root_.WKnot.tails G.word := by
    rw [_root_.WKnot.mem_tails]
    rcases h1 with h | h <;> exact h.subset (by simp)
  have hab : a ≠ b := by
    rintro rfl
    rcases h0 with h | h <;> simpa using hG.sublist h.sublist
  have hbc : b ≠ c := by
    rintro rfl
    rcases h2 with h | h <;> simpa using hG.sublist h.sublist
  have nab : a.1 ≠ b.1 := fun e => hab (G.fst_injOn_tails_word a ha b hb e)
  have nac : a.1 ≠ c.1 := fun e => hac (G.fst_injOn_tails_word a ha c hc e)
  have nbc : b.1 ≠ c.1 := fun e => hbc (G.fst_injOn_tails_word b hb c hc e)
  have o0 := order_of_adjacent h0
  have o1 := order_of_adjacent h1
  have o2 := order_of_adjacent h2
  have hs := signs_or s1 s2
  rw [← signOf_fst G ha, ← signOf_fst G hb, ← signOf_fst G hc] at hs
  obtain ⟨c0, c1, c2⟩ := triangleSite_cases (signOf G) a.1 b.1 c.1
  rcases hs with ⟨t0, t1, t2⟩ | ⟨t0, t1, t2⟩
  · refine knot_ofLong_triangleSwap_of_site ha hb hc nab nac nbc
      (site := triangleSite (signOf G) a.1 b.1 c.1) c0 c1 c2 ?_ ?_
    · intro j
      fin_cases j
      · change (if _ then _ else _) <:+: _
        split_ifs with h
        · exact infix_ends_ofLong (o0.1 (t0.2 h))
        · exact infix_ends_ofLong (o0.2 fun h' => h (t0.1 h'))
      · change (if _ then _ else _) <:+: _
        split_ifs with h
        · exact infix_ends_ofLong (o1.1 (t1.2 h))
        · exact infix_ends_ofLong (o1.2 fun h' => h (t1.1 h'))
      · change (if _ then _ else _) <:+: _
        split_ifs with h
        · exact infix_ends_ofLong (o2.1 (t2.2 h))
        · exact infix_ends_ofLong (o2.2 fun h' => h (t2.1 h'))
    · intro outer order D e e' es
      refine Quot.sound (GaussDiagram.Step.r3 (ofLong G) D outer order a.1 b.1 c.1 _ _ _ rfl rfl rfl
        e ?_ es)
      rw [e']
      congr 1
      funext j
      fin_cases j <;> rfl
  · refine knot_ofLong_triangleSwap_of_site ha hb hc nab nac nbc
      (site := fun j => (triangleSite (signOf G) a.1 b.1 c.1 j).reverse)
      (c0.symm.imp (fun h => by rw [h]; rfl) fun h => by rw [h]; rfl)
      (c1.symm.imp (fun h => by rw [h]; rfl) fun h => by rw [h]; rfl)
      (c2.symm.imp (fun h => by rw [h]; rfl) fun h => by rw [h]; rfl) ?_ ?_
    · intro j
      fin_cases j
      · change (if _ then _ else _ : List (EndPoint ℕ)).reverse <:+: _
        split_ifs with h
        · exact infix_ends_ofLong (o0.2 fun h' => t0.1 h' h)
        · exact infix_ends_ofLong (o0.1 (t0.2 h))
      · change (if _ then _ else _ : List (EndPoint ℕ)).reverse <:+: _
        split_ifs with h
        · exact infix_ends_ofLong (o1.2 fun h' => t1.1 h' h)
        · exact infix_ends_ofLong (o1.1 (t1.2 h))
      · change (if _ then _ else _ : List (EndPoint ℕ)).reverse <:+: _
        split_ifs with h
        · exact infix_ends_ofLong (o2.2 fun h' => t2.1 h' h)
        · exact infix_ends_ofLong (o2.1 (t2.2 h))
    · intro outer order D e e' es
      refine (Quot.sound (GaussDiagram.Step.r3 D (ofLong G) outer order a.1 b.1 c.1 _ _ _ rfl rfl
        rfl ?_ ?_ es.symm)).symm
      · rw [e', es]
        congr 1
        funext j
        rw [List.reverse_reverse]
        fin_cases j <;> rfl
      · rw [e, es]
        congr 1
        funext j
        fin_cases j <;> rfl

/-- The long w-knot with named arrows of a diagram with numbered arrows does not change under the
moves. -/
theorem knot_ofLong_eq_of_wMove {G G' : LongGaussDiagram} (h : _root_.WKnot.WMove G G') :
    (ofLong G).knot = (ofLong G').knot := by
  rcases h with ⟨a, ha, h | h, rfl⟩ | ⟨a, ha, b, hb, hab, h0 | h0, h1, rfl⟩ |
    ⟨a, ha, b, hb, c, hc, hac, h0, h1, h2, s1, s2, rfl⟩ | ⟨a, ha, b, hb, h, rfl⟩
  · exact knot_ofLong_swapLetters h fun u v D e e' es =>
      Quot.sound (GaussDiagram.Step.r1s (ofLong G) D u v _ e e' es)
  · rw [_root_.WKnot.swapLetters_comm]
    exact knot_ofLong_swapLetters h fun u v D e e' es =>
      (Quot.sound (GaussDiagram.Step.r1s D (ofLong G) u v _ e' e es.symm)).symm
  · exact knot_ofLong_deleteArrow hab h0 h1
  · have hc : deleteArrow b (deleteArrow a G.word) = deleteArrow a (deleteArrow b G.word) := by
      simp only [deleteArrow, List.filter_filter, Bool.and_comm]
    rw [hc]
    exact knot_ofLong_deleteArrow (by rw [hab, neg_neg]) h0 h1.symm
  · exact knot_ofLong_triangleSwap hac h0 h1 h2 s1 s2
  · exact knot_ofLong_swapLetters h fun u v D e e' es =>
      Quot.sound (GaussDiagram.Step.oc (ofLong G) D u v _ _ e e' es)

/-! ### Long w-knots -/

/-- The long w-knots `Canon.FiniteType.WKnot.LongWKnot`, classes of Gauss diagrams with named
arrows, are in bijection with the long w-knots `WKnot.LongWKnot`, classes of Gauss diagrams with
numbered arrows. The bijection numbers the arrows of a diagram in the order of their tails. -/
def longWKnotEquiv : Canon.FiniteType.WKnot.LongWKnot ≃ _root_.WKnot.LongWKnot where
  toFun := Quot.lift (fun D => _root_.WKnot.LongWKnot.mk (toLong D)) fun _ _ =>
    mk_toLong_eq_of_step
  invFun := Quot.lift (fun G => (ofLong G).knot) fun _ _ => knot_ofLong_eq_of_wMove
  left_inv := by
    rintro ⟨D⟩
    exact knot_ofLong_toLong D
  right_inv := by
    rintro ⟨G⟩
    exact congrArg _root_.WKnot.LongWKnot.mk (toLong_ofLong G)

@[simp] theorem longWKnotEquiv_knot (D : GaussDiagram) :
    longWKnotEquiv D.knot = _root_.WKnot.LongWKnot.mk (toLong D) := rfl

@[simp] theorem longWKnotEquiv_symm_mk (G : LongGaussDiagram) :
    longWKnotEquiv.symm (_root_.WKnot.LongWKnot.mk G) = (ofLong G).knot := rfl

end Published.Links.WKnot
