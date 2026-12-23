import Canon.Lemmas.GarsideBaxter.Retraction.Frame
import Mathlib.Data.List.Infix

/-!
# The words of an interval

A word is a list of nontrivial elements whose lengths add up to that of its product, this product
lying below the top; a word is full when its product is the top. A word that is not full completes
to a full one by its left complement, and full words turn along the line of their fibre.

* `GarsideBaxter.Retraction.Frame.IsWord`, `GarsideBaxter.Retraction.Frame.IsFull`: words.
* `GarsideBaxter.Retraction.Frame.HasLateLetter`: a full word with a letter above an atom of index
  at most zero.
* `GarsideBaxter.Retraction.Frame.turn`: the next full word of the line.
-/

namespace GarsideBaxter.Retraction.Frame

variable {W : Type*} [Group W] (F : Frame W)

/-- The lengths of the list add up. -/
def Exact (l : List W) : Prop := F.len l.prod = (l.map F.len).sum

/-- A word of the interval. -/
def IsWord (l : List W) : Prop := (∀ x ∈ l, x ≠ 1) ∧ F.Exact l ∧ F.Le l.prod F.w

/-- A word whose product is the top. -/
def IsFull (l : List W) : Prop := F.IsWord l ∧ l.prod = F.w

/-- A nontrivial element has positive length. -/
theorem len_pos {x : W} (h : x ≠ 1) : 0 < F.len x :=
  Nat.pos_of_ne_zero (mt (F.eq_one_of_len x) h)

/-- An element of positive length is nontrivial. -/
theorem ne_one_of_len_pos {x : W} (h : 0 < F.len x) : x ≠ 1 := by
  rintro rfl
  simp [F.len_one] at h

/-- The parts of a list with adding lengths have adding lengths. -/
theorem Exact.of_append {F : Frame W} {a b : List W} (h : F.Exact (a ++ b)) :
    F.Exact a ∧ F.Exact b ∧ F.len (a.prod * b.prod) = F.len a.prod + F.len b.prod := by
  have h1 := F.len_prod_le a
  have h2 := F.len_prod_le b
  have h3 := F.len_mul_le a.prod b.prod
  unfold Exact at *
  simp only [List.prod_append, List.map_append, List.sum_append] at h
  omega

/-- In a list with adding lengths a prefix product lies below the product. -/
theorem Exact.le_of_append {F : Frame W} {a b : List W} (h : F.Exact (a ++ b)) :
    F.Le a.prod (a ++ b).prod := by
  rw [Le, List.prod_append, inv_mul_cancel_left]
  exact h.of_append.2.2.symm

/-- In a list with adding lengths a suffix product lies below the product. -/
theorem Exact.le_of_append_right {F : Frame W} {a b : List W} (h : F.Exact (a ++ b)) :
    F.Le b.prod (a ++ b).prod := by
  rw [le_iff_right, List.prod_append, mul_inv_cancel_right]
  exact h.of_append.2.2.symm

/-- A factorisation of an element of the interval is a word. -/
theorem isWord_of_isFactorisation {x : W} {l : List W} (hx : F.Le x F.w)
    (hl : IsFactorisation F.len x l) : F.IsWord l := by
  obtain ⟨hp, ha, hn⟩ := hl
  refine ⟨fun r hr => F.ne_one_of_len_pos (by rw [ha r hr]; exact one_pos), ?_, by rwa [hp]⟩
  rw [Exact, hp, ← hn, List.map_congr_left (g := fun _ => 1) fun r hr => ha r hr]
  simp

/-- An infix of a word is a word, below the word. -/
theorem IsWord.of_isInfix {F : Frame W} {l a : List W} (h : F.IsWord l) (ha : a <:+: l) :
    F.IsWord a ∧ F.Le a.prod l.prod := by
  obtain ⟨p, q, rfl⟩ := ha
  have h1 := h.2.1.of_append.1
  have hle := (h1.le_of_append_right).trans h.2.1.le_of_append
  exact ⟨⟨fun x hx => h.1 x (by simp [hx]), h1.of_append.2.1, hle.trans h.2.2⟩, hle⟩

/-- A letter of a word lies below its product. -/
theorem IsWord.le_prod {F : Frame W} {l : List W} (h : F.IsWord l) {x : W} (hx : x ∈ l) :
    F.Le x l.prod := by
  obtain ⟨p, q, rfl⟩ := List.mem_iff_append.1 hx
  simpa using (h.of_isInfix ⟨p, q, (List.append_assoc ..).trans rfl⟩ : F.IsWord [x] ∧ _).2

/-- A letter of a word lies in the interval. -/
theorem IsWord.le_w {F : Frame W} {l : List W} (h : F.IsWord l) {x : W} (hx : x ∈ l) :
    F.Le x F.w :=
  (h.le_prod hx).trans h.2.2

/-- The letters of a word are at most as many as the length of the top. -/
theorem IsWord.length_le {F : Frame W} {l : List W} (h : F.IsWord l) : l.length ≤ F.len F.w := by
  have h1 : l.length ≤ (l.map F.len).sum := by
    obtain ⟨hne, -⟩ := h
    induction l with
    | nil => simp
    | cons a l ih =>
      have := F.len_pos (hne a List.mem_cons_self)
      have := ih fun x hx => hne x (List.mem_cons_of_mem _ hx)
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  have h2 := h.2.1
  have h3 := h.2.2
  unfold Exact Le at *
  omega

/-- A full word is not empty, for a nontrivial top. -/
theorem IsFull.ne_nil {F : Frame W} (hw : F.w ≠ 1) {l : List W} (h : F.IsFull l) : l ≠ [] := by
  rintro rfl
  exact hw h.2.symm

/-- Substituting a word of the same product into a word gives a word. -/
theorem IsWord.subst {F : Frame W} {a b b' c : List W} (h : F.IsWord (a ++ b ++ c))
    (hb : b'.prod = b.prod) (he : (b'.map F.len).sum = (b.map F.len).sum)
    (h1 : ∀ x ∈ b', x ≠ 1) : F.IsWord (a ++ b' ++ c) := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    exacts [h.1 x (by simp [hx]), h1 x hx, h.1 x (by simp [hx])]
  · simpa [Exact, hb, he] using h.2.1
  · simpa [hb] using h.2.2

/-- Two neighbours of a word merge into a word. -/
theorem IsWord.merge {F : Frame W} {a c : List W} {x y : W} (h : F.IsWord (a ++ x :: y :: c)) :
    F.IsWord (a ++ (x * y) :: c) := by
  have hxy : F.IsWord [x, y] := (h.of_isInfix ⟨a, c, by simp⟩).1
  have he : F.len (x * y) = F.len x + F.len y := by simpa [Exact] using hxy.2.1
  have hne : x * y ≠ 1 := F.ne_one_of_len_pos (by
    have := F.len_pos (h.1 x (by simp))
    omega)
  simpa using IsWord.subst (b := [x, y]) (b' := [x * y]) (by simpa using h) (by simp)
    (by simp [he]) (by simpa using hne)

/-- The lengths of two neighbours add up. -/
theorem IsWord.pair {F : Frame W} {a c : List W} {x y : W} (h : F.IsWord (a ++ x :: y :: c)) :
    F.IsWord [x, y] ∧ F.len (x * y) = F.len x + F.len y ∧ F.Le (x * y) F.w := by
  have h1 : F.IsWord [x, y] := (h.of_isInfix ⟨a, c, by simp⟩).1
  exact ⟨h1, by simpa [Exact] using h1.2.1, by simpa using h1.2.2⟩

/-- A word that is not full completes to a full one by its left complement. -/
theorem IsWord.complete {F : Frame W} {l : List W} (h : F.IsWord l) (hl : l.prod ≠ F.w) :
    F.IsFull (F.w * l.prod⁻¹ :: l) := by
  have hp : (F.w * l.prod⁻¹ :: l).prod = F.w := by simp
  refine ⟨⟨fun x hx => ?_, ?_, by rw [hp]; exact F.le_refl _⟩, hp⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact fun he => hl (by rwa [mul_inv_eq_one, eq_comm] at he)
    · exact h.1 x hx
  · have h1 := F.le_iff_right.1 h.2.2
    have h2 := h.2.1
    unfold Exact at *
    rw [hp, List.map_cons, List.sum_cons]
    omega

/-- The tail of a full word is a word, not full, completed by the head. -/
theorem IsFull.tail {F : Frame W} {x : W} {l : List W} (h : F.IsFull (x :: l)) :
    F.IsWord l ∧ l.prod ≠ F.w ∧ F.w * l.prod⁻¹ = x := by
  have h2 : x * l.prod = F.w := by rw [← h.2, List.prod_cons]
  refine ⟨(h.1.of_isInfix (List.infix_cons (List.infix_refl l))).1, fun he => ?_, ?_⟩
  · exact h.1.1 x List.mem_cons_self (by rwa [he, mul_eq_right] at h2)
  · rw [← h2, mul_inv_cancel_right]

/-- The inverse shift of the last letter of a full word completes the others. -/
theorem IsFull.dropLast {F : Frame W} {x : W} {l : List W} (h : F.IsFull (l ++ [x])) :
    F.IsWord l ∧ l.prod ≠ F.w ∧ F.w * l.prod⁻¹ = F.shift.symm x := by
  have h2 : l.prod * x = F.w := by simpa using h.2
  refine ⟨(h.1.of_isInfix ⟨[], [x], rfl⟩).1, fun he => ?_, ?_⟩
  · exact h.1.1 x (by simp) (by rwa [he, mul_eq_left] at h2)
  · rw [shift_symm_apply, eq_inv_mul_iff_mul_eq.2 h2]
    group

/-- Some letter lies above an atom of index at most zero. -/
def HasLateLetter (l : List W) : Prop := ∃ x ∈ l, F.Late x

/-- The next full word along the line: the first letter moves, shifted, to the end. -/
def turn : List W → List W
  | [] => []
  | x :: l => l ++ [F.shift x]

/-- Turning keeps full words. -/
theorem IsFull.turn {F : Frame W} {l : List W} (h : F.IsFull l) : F.IsFull (F.turn l) := by
  rcases l with _ | ⟨x, l⟩
  · exact h
  have h2 : x * l.prod = F.w := by rw [← h.2, List.prod_cons]
  have hp : (l ++ [F.shift x]).prod = F.w := by
    rw [List.prod_append, List.prod_singleton, shift_apply, eq_inv_mul_iff_mul_eq.2 h2]
    group
  refine ⟨⟨fun y hy => ?_, ?_, by rw [Frame.turn, hp]; exact F.le_refl _⟩, hp⟩
  · rcases List.mem_append.1 hy with hy | hy
    · exact h.1.1 y (List.mem_cons_of_mem _ hy)
    · rw [List.mem_singleton.1 hy, Ne, map_eq_one_iff _ F.shift.injective]
      exact h.1.1 x List.mem_cons_self
  · have he := h.1.2.1
    rw [Exact, h.2] at he
    rw [Exact, Frame.turn, hp, he]
    simp [len_shift, add_comm]

/-- Turning by a whole period shifts every letter. -/
theorem iterate_turn_append (a b : List W) :
    F.turn^[a.length] (a ++ b) = b ++ a.map F.shift := by
  induction a generalizing b with
  | nil => simp
  | cons x a ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.cons_append, turn, List.append_assoc,
      ih]
    simp

end GarsideBaxter.Retraction.Frame
