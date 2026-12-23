import Canon.Lemmas.GroupTheory.FreeGroup.CyclicLength
import Canon.Lemmas.GroupTheory.FreeGroup.Letter
import Mathlib.Algebra.Group.End
import Mathlib.Data.Finset.Insert
import Mathlib.Data.List.Rotate

/-!
# Whitehead automorphisms and the change of cyclic length

A Whitehead automorphism `(A, a)` has a set `A` of letters containing the letter `a` but not its
inverse; it fixes `a` and puts `a` behind every other letter of `A`, `a⁻¹` in front of the
inverse of one. On a cyclically reduced word the image is read off letter by letter and turn by
turn, a turn being two neighbouring letters, and no cancellation is left: the new length is the
old one plus the number of turns crossed by `A` less the number of letters `a` and `a⁻¹`, that is
the number of turns crossed by `{a}`.

## Main definitions

* `FreeGroup.WhiteheadMove`, `FreeGroup.WhiteheadMove.aut`
* `FreeGroup.crossings`

## Main results

* `FreeGroup.WhiteheadMove.cyclicLength_aut`
* `FreeGroup.cyclicLength_le_expand`
-/

namespace FreeGroup

variable {α : Type*}

/-- A word with a first letter is reduced exactly when the rest is and does not begin with its
inverse. -/
theorem isReduced_cons_iff {l : α × Bool} {L : List (α × Bool)} :
    IsReduced (l :: L) ↔ (∀ h ∈ L.head?, h ≠ flipLetter l) ∧ IsReduced L := by
  rw [IsReduced, List.isChain_cons]
  refine and_congr_left' (forall₂_congr fun h _ => ?_)
  rcases l with ⟨x, b⟩
  rcases h with ⟨y, c⟩
  cases b <;> cases c <;> simp [flipLetter, eq_comm]

/-- The consecutive pairs of a word read cyclically. -/
def turns (w : List (α × Bool)) : List ((α × Bool) × (α × Bool)) := w.zip (w.rotate 1)

/-- The consecutive pairs of a word followed by one further letter. -/
def pathTurns (L : List (α × Bool)) (y : α × Bool) : List ((α × Bool) × (α × Bool)) :=
  L.zip (L.tail ++ [y])

/-- The turns of a non-empty word close up at its first letter. -/
theorem turns_cons (x : α × Bool) (L : List (α × Bool)) :
    turns (x :: L) = pathTurns (x :: L) x := by
  simp [turns, pathTurns, List.rotate_cons_succ]

/-- The turns of a path begin with the pair of its first two letters. -/
theorem pathTurns_cons_cons (x z y : α × Bool) (L : List (α × Bool)) :
    pathTurns (x :: z :: L) y = (x, z) :: pathTurns (z :: L) y :=
  rfl

/-- Rotation by one keeps the length. -/
theorem length_rotate_one (w : List (α × Bool)) : (w.rotate 1).length = w.length :=
  List.length_rotate w 1

/-- The first letters of the turns are the word. -/
theorem map_fst_turns (w : List (α × Bool)) : (turns w).map Prod.fst = w :=
  List.map_fst_zip (length_rotate_one w).ge

/-- The second letters of the turns are the word rotated by one. -/
theorem map_snd_turns (w : List (α × Bool)) : (turns w).map Prod.snd = w.rotate 1 :=
  List.map_snd_zip (length_rotate_one w).le

/-- A word has as many turns as letters. -/
theorem length_turns (w : List (α × Bool)) : (turns w).length = w.length := by
  rw [← List.length_map (f := Prod.fst), map_fst_turns]

variable [DecidableEq α]

/-- A turn crosses a set of letters when just one of the letters at its corner lies in it: the
letter itself and the inverse of the next one. -/
def Crosses (A : Finset (α × Bool)) (t : (α × Bool) × (α × Bool)) : Prop :=
  ¬(t.1 ∈ A ↔ flipLetter t.2 ∈ A)

instance (A : Finset (α × Bool)) (t : (α × Bool) × (α × Bool)) : Decidable (Crosses A t) :=
  inferInstanceAs (Decidable (¬_))

/-- The number of turns of a word read cyclically that cross a set of letters. -/
def crossings (A : Finset (α × Bool)) (w : List (α × Bool)) : ℕ :=
  (turns w).countP fun t => decide (Crosses A t)

omit [DecidableEq α] in
/-- The square of a cyclically reduced word is reduced. -/
theorem isReduced_append_self {w : List (α × Bool)} (hw : IsCyclicallyReduced w) :
    IsReduced (w ++ w) := by
  simpa [List.replicate_succ] using (hw.flatten_replicate 2).isReduced

omit [DecidableEq α] in
/-- In a cyclically reduced word no turn is a letter followed by its inverse. -/
theorem ne_flipLetter_of_mem_turns {w : List (α × Bool)} (hw : IsCyclicallyReduced w)
    {t : (α × Bool) × (α × Bool)} (ht : t ∈ turns w) : t.2 ≠ flipLetter t.1 := by
  rcases w with - | ⟨x, L⟩
  · simp [turns] at ht
  · have h := isReduced_append_self hw
    have hred : IsReduced (x :: L ++ [x]) := h.infix ⟨[], L, by simp⟩
    rw [turns_cons] at ht
    clear hw h
    suffices ∀ (L : List (α × Bool)) (x y : α × Bool), IsReduced (x :: L ++ [y]) →
        ∀ t ∈ pathTurns (x :: L) y, t.2 ≠ flipLetter t.1 from this L x x hred t ht
    intro L
    induction L with
    | nil =>
      intro x y h t ht
      simp only [pathTurns, List.tail_cons, List.nil_append, List.zip_cons_cons, List.zip_nil_left,
        List.mem_singleton] at ht
      subst ht
      exact (isReduced_cons_iff.1 h).1 y (by simp)
    | cons z L ih =>
      intro x y h t ht
      rw [pathTurns_cons_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact (isReduced_cons_iff.1 h).1 z (by simp)
      · exact ih z y (isReduced_cons_iff.1 h).2 t ht

/-- A single letter is crossed by as many turns as it occurs with either exponent. -/
theorem crossings_singleton (a : α × Bool) {w : List (α × Bool)} (hw : IsCyclicallyReduced w) :
    crossings {a} w = w.countP fun l => decide (l.1 = a.1) := by
  have hpoint : ∀ t ∈ turns w, (if Crosses {a} t then 1 else 0) =
      (if t.1 = a then 1 else 0) + (if t.2 = flipLetter a then 1 else 0 : ℕ) := by
    intro t ht
    have hne := ne_flipLetter_of_mem_turns hw ht
    by_cases h1 : t.1 = a
    · have h2 : t.2 ≠ flipLetter a := h1 ▸ hne
      simp [Crosses, h1, h2, flipLetter_eq_iff]
    · by_cases h2 : t.2 = flipLetter a <;> simp [Crosses, h1, h2, flipLetter_eq_iff]
  have hsum : ∀ (T : List ((α × Bool) × (α × Bool))),
      (∀ t ∈ T, (if Crosses {a} t then 1 else 0) =
        (if t.1 = a then 1 else 0) + (if t.2 = flipLetter a then 1 else 0 : ℕ)) →
      T.countP (fun t => decide (Crosses {a} t)) =
        (T.map Prod.fst).count a + (T.map Prod.snd).count (flipLetter a) := by
    intro T
    induction T with
    | nil => simp
    | cons t T ih =>
      intro h
      have h0 := h t (by simp)
      have := ih fun s hs => h s (by simp [hs])
      simp only [List.countP_cons, List.map_cons, List.count_cons, decide_eq_true_eq,
        beq_iff_eq]
      omega
  rw [crossings, hsum _ hpoint, map_fst_turns, map_snd_turns,
    (List.rotate_perm w 1).count_eq]
  clear hw hpoint hsum
  induction w with
  | nil => simp
  | cons l L ih =>
    simp only [List.countP_cons, List.count_cons, decide_eq_true_eq, beq_iff_eq,
      fst_eq_fst_iff (l := l) (m := a)]
    by_cases h1 : l = a
    · simp [h1, ne_flipLetter]; omega
    · by_cases h2 : l = flipLetter a <;> simp [h1, h2] <;> omega

section Expand

variable (e : α × Bool → FreeGroup α) (core : α × Bool → List (α × Bool))

/-- The letters put in at a turn by a map `x ↦ e(x⁻¹)⁻¹ · core x · e x`. -/
def junction (t : (α × Bool) × (α × Bool)) : List (α × Bool) :=
  (e t.1 * (e (flipLetter t.2))⁻¹).toWord

/-- The image of a cyclic word under a map `x ↦ e(x⁻¹)⁻¹ · core x · e x`, turn by turn. -/
def expand (T : List ((α × Bool) × (α × Bool))) : List (α × Bool) :=
  T.flatMap fun t => core t.1 ++ junction e t

variable {e core}

/-- The expanded cyclic word represents a conjugate of the image. -/
theorem isConj_mk_expand {φ : FreeGroup α →* FreeGroup α}
    (h : ∀ l, φ (letterVal l) = (e (flipLetter l))⁻¹ * mk (core l) * e l) (w : List (α × Bool)) :
    IsConj (mk (expand e core (turns w))) (φ (mk w)) := by
  rcases w with - | ⟨x, L⟩
  · simp [turns, expand, ← one_eq_mk]
  suffices ∀ (L : List (α × Bool)) (x y : α × Bool),
      mk (expand e core (pathTurns (x :: L) y)) =
        e (flipLetter x) * φ (mk (x :: L)) * (e (flipLetter y))⁻¹ by
    rw [turns_cons, this L x x]
    exact (isConj_iff.2 ⟨e (flipLetter x), rfl⟩).symm
  intro L
  induction L with
  | nil =>
    intro x y
    simp [pathTurns, expand, junction, ← mul_mk, mk_toWord, show mk [x] = letterVal x from rfl, h,
      mul_assoc]
  | cons z L ih =>
    intro x y
    rw [pathTurns_cons_cons, expand, List.flatMap_cons, ← mul_mk, ← mul_mk]
    rw [show mk (List.flatMap _ _) = _ from ih z y, junction, mk_toWord,
      show mk (x :: z :: L) = letterVal x * mk (z :: L) by simp [letterVal, mul_mk],
      _root_.map_mul φ, h]
    group

/-- The cyclic length of an image is at most the sum of the lengths put at letters and turns. -/
theorem cyclicLength_le_expand {φ : FreeGroup α →* FreeGroup α}
    (h : ∀ l, φ (letterVal l) = (e (flipLetter l))⁻¹ * mk (core l) * e l) (g : FreeGroup α) :
    cyclicLength (φ g) ≤ ((cyclicWord g).map fun l => (core l).length).sum +
      ((turns (cyclicWord g)).map fun t => norm (e t.1 * (e (flipLetter t.2))⁻¹)).sum := by
  refine (cyclicLength_le ((isConj_mk_expand h (cyclicWord g)).trans
    (φ.map_isConj (isConj_mk_cyclicWord g)))).trans (le_of_eq ?_)
  conv_rhs => arg 1; rw [← map_fst_turns (cyclicWord g)]
  rw [List.map_map]
  induction turns (cyclicWord g) with
  | nil => rfl
  | cons t T ih =>
    simp only [expand, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      Function.comp_apply] at *
    rw [ih]
    simp only [junction, norm]
    omega

end Expand

/-- A set of letters with a marked letter in it whose inverse is not in it. -/
structure WhiteheadMove (α : Type*) where
  ofSet ::
  /-- The letters that get the marked letter. -/
  set : Finset (α × Bool)
  /-- The marked letter. -/
  letter : α × Bool
  letter_mem : letter ∈ set
  flip_notMem : flipLetter letter ∉ set

namespace WhiteheadMove

variable (m : WhiteheadMove α)

/-- What the move puts behind a letter. -/
def mult (l : α × Bool) : FreeGroup α := if l ∈ m.set then letterVal m.letter else 1

/-- What the move keeps of a letter. -/
def core (l : α × Bool) : List (α × Bool) := if l.1 = m.letter.1 then [] else [l]

/-- The value of the move on a letter. -/
def value (l : α × Bool) : FreeGroup α :=
  (m.mult (flipLetter l))⁻¹ * mk (m.core l) * m.mult l

/-- The core of the inverse letter represents the inverse. -/
theorem core_flipLetter (l : α × Bool) : mk (m.core (flipLetter l)) = (mk (m.core l))⁻¹ := by
  by_cases h : l.1 = m.letter.1
  · simp [core, h, flipLetter, ← one_eq_mk]
  · simp only [core, h, flipLetter, if_false]
    rfl

/-- The value at the inverse letter is the inverse value. -/
theorem value_flipLetter (l : α × Bool) : m.value (flipLetter l) = (m.value l)⁻¹ := by
  simp [value, m.core_flipLetter, mul_assoc]

/-- A letter of another generator goes to itself between its two multipliers. -/
theorem value_of_fst_ne {l : α × Bool} (h : l.1 ≠ m.letter.1) :
    m.value l = (m.mult (flipLetter l))⁻¹ * letterVal l * m.mult l := by
  simp [value, core, h, letterVal]

/-- The letter of a move goes to itself. -/
@[simp] theorem value_letter : m.value m.letter = letterVal m.letter := by
  simp [value, core, mult, m.letter_mem, m.flip_notMem, ← one_eq_mk]

/-- Both letters of the generator of a move go to themselves. -/
theorem value_of_fst_eq {l : α × Bool} (h : l.1 = m.letter.1) : m.value l = letterVal l := by
  rcases fst_eq_fst_iff.1 h with rfl | rfl
  · exact m.value_letter
  · rw [m.value_flipLetter, m.value_letter, letterVal_flipLetter]

/-- The move with the inverse letter on the same set. -/
def symm : WhiteheadMove α where
  set := insert (flipLetter m.letter) (m.set.erase m.letter)
  letter := flipLetter m.letter
  letter_mem := Finset.mem_insert_self _ _
  flip_notMem := by simp [ne_flipLetter]

/-- Inverting a move twice gives it back. -/
theorem symm_symm : m.symm.symm = m := by
  rcases m with ⟨A, a, ha, ha'⟩
  simp [symm, ha', Finset.insert_erase ha]

/-- Away from the generator of a move, the inverse move has the same set. -/
theorem mem_symm_set {l : α × Bool} (h : l.1 ≠ m.letter.1) :
    l ∈ m.symm.set ↔ l ∈ m.set := by
  rw [Ne, fst_eq_fst_iff, not_or] at h
  simp [symm, h]

/-- The values of the inverse move undo those of the move. -/
theorem liftLetters_symm_value (x : α) :
    liftLetters m.symm.value (m.value (x, true)) = of x := by
  set ψ := liftLetters m.symm.value
  have hψ : ∀ l, ψ (letterVal l) = m.symm.value l :=
    liftLetters_letterVal m.symm.value_flipLetter
  rw [show of x = letterVal (x, true) from rfl]
  generalize ((x, true) : α × Bool) = l
  by_cases h : l.1 = m.letter.1
  · rw [m.value_of_fst_eq h, hψ, m.symm.value_of_fst_eq (by simpa [symm, flipLetter] using h)]
  · have h' : l.1 ≠ m.symm.letter.1 := by simpa [symm, flipLetter] using h
    have hmult : ∀ k : α × Bool, k.1 ≠ m.letter.1 → ψ (m.mult k) * m.symm.mult k = 1 ∧
        m.symm.mult k = (m.mult k)⁻¹ := by
      intro k hk
      by_cases hmem : k ∈ m.set
      · have hs : k ∈ m.symm.set := (m.mem_symm_set hk).2 hmem
        simp only [mult, hmem, hs, if_true, hψ]
        rw [show m.symm.value m.letter = letterVal m.letter from
          m.symm.value_of_fst_eq (by simp [symm, flipLetter])]
        simp [symm]
      · have hs : k ∉ m.symm.set := fun hh => hmem ((m.mem_symm_set hk).1 hh)
        simp [mult, hmem, hs]
    rw [m.value_of_fst_ne h, _root_.map_mul ψ, _root_.map_mul ψ, _root_.map_inv ψ, hψ,
      m.symm.value_of_fst_ne h']
    have h1 := (hmult l h).1
    have h2 := (hmult (flipLetter l) h).1
    rw [eq_inv_of_mul_eq_one_left h1, eq_inv_of_mul_eq_one_left h2]
    simp [mul_assoc]

/-- The Whitehead automorphism of a move. -/
def aut : MulAut (FreeGroup α) :=
  autOfLetters m.value m.symm.value m.liftLetters_symm_value fun x => by
    simpa [m.symm_symm] using m.symm.liftLetters_symm_value x

/-- The automorphism of a move has its values on the letters. -/
theorem aut_letterVal (l : α × Bool) : m.aut (letterVal l) = m.value l :=
  liftLetters_letterVal m.value_flipLetter l

/-- The inverse move gives the inverse automorphism. -/
theorem aut_symm : m.symm.aut = m.aut⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (mulAut_ext_letters fun l => ?_)
  rcases l with ⟨x, b⟩
  have h : ∀ x : α, (m.symm.aut * m.aut) (letterVal (x, true)) = letterVal (x, true) :=
    fun x => by
      rw [MulAut.mul_apply, m.aut_letterVal]
      exact m.liftLetters_symm_value x
  cases b
  · rw [show ((x, false) : α × Bool) = flipLetter (x, true) from rfl, letterVal_flipLetter,
      _root_.map_inv, h]
    rfl
  · exact h x

/-- The first letter of the image of a reduced word is told by its first letter. -/
def HeadSpec (x : α × Bool) (E : List (α × Bool)) : Prop :=
  ∀ h ∈ E.head?, (x.1 ≠ m.letter.1 → h = x) ∧
    (x = m.letter → h = m.letter ∨ (h.1 ≠ m.letter.1 ∧ flipLetter h ∈ m.set)) ∧
    (x = flipLetter m.letter →
      h = flipLetter m.letter ∨ (h.1 ≠ m.letter.1 ∧ flipLetter h ∉ m.set))

/-- The word at a turn is empty, the letter of the move or its inverse, by the sides of the two
letters. -/
theorem junction_eq (x y : α × Bool) : junction m.mult (x, y) =
    if x ∈ m.set then (if flipLetter y ∈ m.set then [] else [m.letter])
      else (if flipLetter y ∈ m.set then [flipLetter m.letter] else []) := by
  have hw : ∀ l : α × Bool, (letterVal l).toWord = [l] := fun l => by
    simp [letterVal, toWord_mk]
  by_cases h1 : x ∈ m.set <;> by_cases h2 : flipLetter y ∈ m.set <;>
    simp only [junction, mult, h1, h2, if_true, if_false, mul_inv_cancel, mul_one, one_mul,
      inv_one, toWord_one]
  all_goals simp only [← letterVal_flipLetter, hw]

/-- The expansion of a reduced path is reduced and begins as specified. -/
theorem isReduced_expand (L : List (α × Bool)) (x y : α × Bool)
    (h : IsReduced (x :: L ++ [y])) :
    IsReduced (expand m.mult m.core (pathTurns (x :: L) y)) ∧
      m.HeadSpec x (expand m.mult m.core (pathTurns (x :: L) y)) := by
  have hmem := m.letter_mem
  have hnot := m.flip_notMem
  induction L generalizing x with
  | nil =>
    have hxy : y ≠ flipLetter x := (isReduced_cons_iff.1 h).1 y (by simp)
    simp only [pathTurns, List.tail_cons, List.nil_append, List.zip_cons_cons, List.zip_nil_left,
      expand, List.flatMap_cons, List.flatMap_nil, List.append_nil, m.junction_eq, core,
      HeadSpec]
    by_cases hx : x.1 = m.letter.1
    · rcases fst_eq_fst_iff.1 hx with rfl | rfl <;>
        by_cases h2 : flipLetter y ∈ m.set <;>
          simp [hx, h2, hmem, hnot, IsReduced.singleton, IsReduced.nil, ne_flipLetter]
    · have hx' := hx
      rw [fst_eq_fst_iff, not_or] at hx'
      have e1 : m.letter ≠ flipLetter x := fun e => hx'.2 (by rw [e, flipLetter_flipLetter])
      have e2 : flipLetter m.letter ≠ flipLetter x := fun e => hx'.1 (flipLetter_injective e).symm
      by_cases h1 : x ∈ m.set <;> by_cases h2 : flipLetter y ∈ m.set <;>
        simp [hx, hx'.1, hx'.2, h1, h2, isReduced_cons_iff, IsReduced.nil, e1, e2]
  | cons z L ih =>
    obtain ⟨hhead, hrest⟩ := isReduced_cons_iff.1 h
    have hxz : z ≠ flipLetter x := hhead z (by simp)
    obtain ⟨hR, hH⟩ := ih z hrest
    rw [pathTurns_cons_cons, expand, List.flatMap_cons, m.junction_eq]
    rw [expand] at hR hH
    set E := List.flatMap _ (pathTurns (z :: L) y)
    have hz_flip : flipLetter (flipLetter m.letter) ∈ m.set := by simpa using hmem
    -- the first letter of the rest against what may stand before it
    have F1 : flipLetter z ∉ m.set → ∀ k ∈ E.head?, k ≠ flipLetter m.letter := by
      intro hz' k hk hka
      obtain ⟨H1, H2, -⟩ := hH k hk
      by_cases hz : z.1 = m.letter.1
      · rcases fst_eq_fst_iff.1 hz with rfl | rfl
        · rcases H2 rfl with hh | hh
          · exact flipLetter_ne m.letter (hka.symm.trans hh)
          · exact hh.1 (by rw [hka]; rfl)
        · exact hz' hz_flip
      · exact hz (by rw [← H1 hz, hka]; rfl)
    have F2 : flipLetter z ∈ m.set → ∀ k ∈ E.head?, k ≠ m.letter := by
      intro hz' k hk hka
      obtain ⟨H1, -, H3⟩ := hH k hk
      by_cases hz : z.1 = m.letter.1
      · rcases fst_eq_fst_iff.1 hz with rfl | rfl
        · exact hnot hz'
        · rcases H3 rfl with hh | hh
          · exact ne_flipLetter m.letter (hka.symm.trans hh)
          · exact hh.1 (by rw [hka])
      · exact hz (by rw [← H1 hz, hka])
    have F3 : x.1 ≠ m.letter.1 → (x ∈ m.set ↔ flipLetter z ∈ m.set) →
        ∀ k ∈ E.head?, k ≠ flipLetter x := by
      intro hx hiff k hk hka
      obtain ⟨H1, H2, H3⟩ := hH k hk
      by_cases hz : z.1 = m.letter.1
      · rcases fst_eq_fst_iff.1 hz with rfl | rfl
        · rcases H2 rfl with hh | hh
          · exact hx (congrArg Prod.fst (hka.symm.trans hh) :)
          · exact hnot (hiff.1 (by simpa [hka] using hh.2))
        · rcases H3 rfl with hh | hh
          · exact hx (congrArg Prod.fst (hka.symm.trans hh) :)
          · exact hh.2 (by rw [hka, flipLetter_flipLetter]; exact hiff.2 hz_flip)
      · exact hxz (by rw [← H1 hz, hka])
    have hc : m.core (flipLetter m.letter) = [] := if_pos rfl
    have hca : m.core m.letter = [] := if_pos rfl
    constructor
    · by_cases hx : x.1 = m.letter.1
      · rcases fst_eq_fst_iff.1 hx with rfl | rfl <;> by_cases h2 : flipLetter z ∈ m.set <;>
          simp only [hc, hca, hmem, hnot, h2, if_true, if_false, List.nil_append,
            List.cons_append]
        · exact hR
        · exact isReduced_cons_iff.2 ⟨F1 h2, hR⟩
        · exact isReduced_cons_iff.2 ⟨by simpa only [flipLetter_flipLetter] using F2 h2, hR⟩
        · exact hR
      · have hcx : m.core x = [x] := if_neg hx
        have e1 : m.letter ≠ flipLetter x := fun e => hx (by rw [e]; rfl)
        have e2 : flipLetter m.letter ≠ flipLetter x := fun e =>
          hx (congrArg Prod.fst (flipLetter_injective e).symm)
        by_cases h1 : x ∈ m.set <;> by_cases h2 : flipLetter z ∈ m.set <;>
          simp only [hcx, h1, h2, if_true, if_false, List.nil_append, List.cons_append]
        · exact isReduced_cons_iff.2 ⟨F3 hx (by simp [h1, h2]), hR⟩
        · refine isReduced_cons_iff.2 ⟨?_, isReduced_cons_iff.2 ⟨F1 h2, hR⟩⟩
          simpa only [List.head?_cons, Option.mem_some_iff, forall_eq'] using e1
        · refine isReduced_cons_iff.2 ⟨?_, isReduced_cons_iff.2
            ⟨by simpa only [flipLetter_flipLetter] using F2 h2, hR⟩⟩
          simpa only [List.head?_cons, Option.mem_some_iff, forall_eq'] using e2
        · exact isReduced_cons_iff.2 ⟨F3 hx (by simp [h1, h2]), hR⟩
    · intro k hk
      refine ⟨fun hx => ?_, ?_, ?_⟩
      · simp [core, hx] at hk
        exact hk.symm
      · rintro rfl
        by_cases h2 : flipLetter z ∈ m.set
        · have hk' : k ∈ E.head? := by simpa [core, hmem, h2] using hk
          have hz : z.1 ≠ m.letter.1 := fun hz => by
            rcases fst_eq_fst_iff.1 hz with rfl | rfl
            exacts [hnot h2, hxz rfl]
          obtain rfl := (hH k hk').1 hz
          exact .inr ⟨hz, h2⟩
        · simp [core, hmem, h2] at hk
          exact .inl hk.symm
      · rintro rfl
        rw [flipLetter_flipLetter] at hxz
        by_cases h2 : flipLetter z ∈ m.set
        · refine .inl ?_
          simpa [hc, hnot, h2, eq_comm] using hk
        · have hk' : k ∈ E.head? := by
            simpa [hc, hnot, h2] using hk
          have hz : z.1 ≠ m.letter.1 := fun hz => by
            rcases fst_eq_fst_iff.1 hz with rfl | rfl
            exacts [hxz rfl, h2 hz_flip]
          obtain rfl := (hH k hk').1 hz
          exact .inr ⟨hz, h2⟩

/-- The expansion of a cyclically reduced word is cyclically reduced. -/
theorem isCyclicallyReduced_expand {w : List (α × Bool)} (hw : IsCyclicallyReduced w) :
    IsCyclicallyReduced (expand m.mult m.core (turns w)) := by
  rcases w with - | ⟨x, L⟩
  · simp [turns, expand]
  have h2 : IsReduced (x :: (L ++ x :: L) ++ [x]) :=
    (hw.flatten_replicate 3).isReduced.infix ⟨[], L, by simp [List.replicate_succ]⟩
  have hE := (m.isReduced_expand (L ++ x :: L) x x h2).1
  rw [show pathTurns (x :: (L ++ x :: L)) x = turns (x :: L) ++ turns (x :: L) by
    rw [turns_cons, pathTurns, pathTurns, List.tail_cons, List.tail_cons, ← List.zip_append
      (by simp)]
    simp] at hE
  simp only [expand, List.flatMap_append] at hE
  rw [expand]
  generalize List.flatMap _ (turns (x :: L)) = E at hE
  refine ⟨hE.infix ⟨[], E, rfl⟩, fun p hp q hq => ?_⟩
  rcases E.eq_nil_or_concat' with rfl | ⟨E', p', rfl⟩
  · simp at hp
  obtain rfl : p' = p := by simpa using hp
  obtain ⟨E'', hE''⟩ : ∃ E'', E' ++ [p'] = q :: E'' := ⟨_, (List.cons_head?_tail hq).symm⟩
  have h2' : (E' ++ [p']) ++ (E' ++ [p']) = E' ++ [p', q] ++ E'' := by
    rw [List.append_assoc E' [p'] (E' ++ [p']), hE'']
    simp
  exact (isReduced_cons_cons.1 (hE.infix ⟨E', E'', h2'.symm⟩ : IsReduced [p', q])).1

/-- The change of cyclic length under a Whitehead automorphism. -/
theorem cyclicLength_aut (g : FreeGroup α) :
    cyclicLength (m.aut g) + crossings {m.letter} (cyclicWord g) =
      cyclicLength g + crossings m.set (cyclicWord g) := by
  have hw := isCyclicallyReduced_cyclicWord g
  have hlen : cyclicLength (m.aut g) = (expand m.mult m.core (turns (cyclicWord g))).length :=
    cyclicLength_eq_length (m.isCyclicallyReduced_expand hw)
      ((isConj_mk_expand (φ := m.aut.toMonoidHom) m.aut_letterVal (cyclicWord g)).trans
        (m.aut.toMonoidHom.map_isConj (isConj_mk_cyclicWord g)))
  rw [hlen, crossings_singleton _ hw, cyclicLength]
  conv_lhs => arg 2; rw [← map_fst_turns (cyclicWord g), List.countP_map]
  rw [crossings, ← length_turns (cyclicWord g)]
  induction turns (cyclicWord g) with
  | nil => rfl
  | cons t T ih =>
    obtain ⟨x, y⟩ := t
    rw [expand] at ih
    rw [expand, List.flatMap_cons, List.length_append, List.length_append, List.countP_cons,
      List.countP_cons, List.length_cons, m.junction_eq]
    have h3 : (m.core x).length + (if x.1 = m.letter.1 then 1 else 0) = 1 := by
      unfold core; split_ifs <;> rfl
    have h4 : (if x ∈ m.set then (if flipLetter y ∈ m.set then [] else [m.letter])
        else (if flipLetter y ∈ m.set then [flipLetter m.letter] else [])).length =
          if Crosses m.set (x, y) then 1 else 0 := by
      by_cases h1 : x ∈ m.set <;> by_cases h2 : flipLetter y ∈ m.set <;> simp [Crosses, h1, h2]
    simp only [Function.comp_apply, decide_eq_true_eq] at *
    omega

end WhiteheadMove

end FreeGroup
