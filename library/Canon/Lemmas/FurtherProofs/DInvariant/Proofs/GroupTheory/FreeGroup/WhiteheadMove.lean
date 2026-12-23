import Canon.Lemmas.GroupTheory.FreeGroup.Letter

/-!
# Whitehead automorphisms and the change of cyclic length

A Whitehead automorphism `(A, a)` has a set `A` of letters containing the letter `a` but not its
inverse; it fixes `a` and puts `a` behind every other letter of `A`, `a⁻¹` in front of the
inverse of one. On a cyclically reduced word the image is read off letter by letter and turn by
turn, a turn being two neighbouring letters, and no cancellation is left: the new length is the
old one plus the number of turns crossed by `A` less the number of letters `a` and `a⁻¹`, that is
the number of turns crossed by `{a}`.

## Main definitions

* `FurtherProofs.DInvariant.FreeGroup.WhiteheadMove`,
  `FurtherProofs.DInvariant.FreeGroup.WhiteheadMove.aut` -/

namespace FurtherProofs.DInvariant.FreeGroup

open _root_.FreeGroup

open FurtherProofs.DInvariant

variable {α : Type*}

/-- A word with a first letter is reduced exactly when the rest is and does not begin with its
inverse. -/
theorem isReduced_cons_iff {l : α × Bool} {L : List (α × Bool)} :
    FreeGroup.IsReduced (l :: L) ↔ (∀ h ∈ L.head?, h ≠ flipLetter l) ∧ FreeGroup.IsReduced L := by
  rw [FreeGroup.IsReduced, List.isChain_cons]
  refine and_congr_left' (forall₂_congr fun h _ => ?_)
  rcases l with ⟨x, b⟩
  rcases h with ⟨y, c⟩
  cases b <;> cases c <;> simp [flipLetter, eq_comm]

variable [DecidableEq α]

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

end WhiteheadMove

end FurtherProofs.DInvariant.FreeGroup
