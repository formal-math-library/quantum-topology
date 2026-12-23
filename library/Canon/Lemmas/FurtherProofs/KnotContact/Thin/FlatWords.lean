/-
The words of discs over a thin knot whose strands follow a braid word in blocks.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Data
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Naming

/-!
# Words over blocks

The strands of a thin knot follow the letters of a braid word in blocks of `q` steps.  A disc of
the quadric, or a building of such discs, that joins short chords, or long ones, stays between two
narrow slices.  It keeps the strands, or it has more short letters: a short chord may split into
shorter ones if strands turn about each other next to it, and a long chord may end on the inner one
of two such strands instead of the outer one.  All other discs join a long chord to short ones over
half of the circle.

## Main definitions

* `KnotContact.Thin.Blocks.strandAt`: the numbers of the strands.
* `KnotContact.Thin.Blocks.FlatWord`: the words between two narrow slices.
* `KnotContact.Thin.SlicedChord.halfChords`: the letters of the other ones.
-/

noncomputable section

namespace KnotContact.Thin

open NgDGA

variable {n m : ℕ}

namespace Blocks

variable (β : Blocks n) (q : ℕ)

/-- The strand with each number at the slices `s`. -/
def strandAt (s : ZMod (2 * m)) : Equiv.Perm (Fin n) :=
  (β.slot (s.val / q))⁻¹

/-- The short chords between two strands in the step `s`. -/
def beside (s : ZMod (2 * m)) (p : OffDiag (Fin n)) : Set (SlicedChord n m) :=
  {.a s p, .b s p, .a (s + 1) (pairMap (β.renumber q s) p)}

/-- The long chords between two strands in the step `s`. -/
def besideLong (s : ZMod (2 * m)) (i j : Fin n) : Set (SlicedChord n m) :=
  {.c s i j, .e s i j, .c (s + 1) (β.renumber q (opposite s) i) (β.renumber q s j)}

/-- The words of the discs that stay between two narrow slices. -/
inductive FlatWord (length : SlicedChord n m → ℝ) : SlicedChord n m → List (SlicedChord n m) → Prop
  /-- The word of a chord itself. -/
  | refl (x : SlicedChord n m) : FlatWord length x [x]
  /-- A short chord of the same two strands. -/
  | short {s p y} (mem : y ∈ β.beside q s p) : FlatWord length (.b s p) [y]
  /-- Shorter chords, if there is a letter, but for its two strands. -/
  | split {s p g w} (letter : β.letter q s = some g) (ne : p ≠ outward g) (ne' : p ≠ inward g)
      (two_le : 2 ≤ w.length)
      (mem : ∀ y ∈ w, ∃ p', length (.b s p') < length (.b s p) ∧ y ∈ β.beside q s p') :
      FlatWord length (.b s p) w
  /-- A long chord of the same two strands. -/
  | long {s i j y} (mem : y ∈ β.besideLong q s i j) : FlatWord length (.e s i j) [y]
  /-- The long chord ends on the inner strand of a letter. -/
  | finish {s g j x y} (letter : β.letter q (opposite s) = some g)
      (mem : x ∈ β.beside q (opposite s) (outward g)) (mem' : y ∈ β.besideLong q s (inner g) j) :
      FlatWord length (.e s (outer g) j) [x, y]
  /-- The long chord begins on the inner strand of a letter. -/
  | start {s g i x y} (letter : β.letter q s = some g) (mem : x ∈ β.besideLong q s i (inner g))
      (mem' : y ∈ β.beside q s (inward g)) : FlatWord length (.e s i (outer g)) [x, y]

end Blocks

/-- The short chords of `l` steps from the slice `s` on. -/
def arcChords (s : ZMod (2 * m)) (l : ℕ) : Set (SlicedChord n m) :=
  {x | ∃ k : ℕ, k ≤ l ∧ ∃ p, x = .a (s + (k : ZMod (2 * m))) p} ∪
    {x | ∃ k : ℕ, k < l ∧ ∃ p, x = .b (s + (k : ZMod (2 * m))) p}

/-- The letters of the half turns of a long chord: forwards round the axis for `σ = 1`, backwards
for `σ = -1`. -/
def SlicedChord.halfChords (σ : ℤˣ) : SlicedChord n m → Set (SlicedChord n m)
  | c s _ _ => arcChords ((if σ = 1 then opposite s else s) - 1) (m + 2)
  | e s _ _ => arcChords ((if σ = 1 then opposite s else s) - 1) (m + 3)
  | _ => ∅

end KnotContact.Thin

end
