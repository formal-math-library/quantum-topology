/-
The combinatorial formulas for Goldman's bracket and Turaev's cobracket of a planar surface.
-/
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Sign.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Gap formulas

Cut a planar surface along `n` rays, numbered from left to right, and read a closed curve as the
cyclic word of its crossings with the rays, the letter `(i, true)` crossing the ray `i` from left
to right.  The pieces of the curve between two crossings are the gaps of the word, the gap `P`
ending at the letter `P`.  The two sides of the rays lie on the boundary of the cut surface in the
order `2i`, `2i + 1`, and two pieces cross algebraically as their four end points are linked.

## Main definitions

* `GoldmanTuraev.Gap.linking`: twice the crossing number of two pieces.
* `GoldmanTuraev.Gap.bracket`: Goldman's bracket of two words.
* `GoldmanTuraev.Gap.cobracket`: the framed cobracket of a word.
-/

noncomputable section

namespace GoldmanTuraev.Gap

variable {n : ℕ}

/-- The letters: a ray and the direction in which it is crossed. -/
abbrev Letter (n : ℕ) : Type := Fin n × Bool

/-- The side of the ray at which a crossing starts. -/
def entry (l : Letter n) : ℤ :=
  if l.2 then 2 * (l.1 : ℕ) else 2 * (l.1 : ℕ) + 1

/-- The side of the ray at which a crossing ends. -/
def exit (l : Letter n) : ℤ :=
  if l.2 then 2 * (l.1 : ℕ) + 1 else 2 * (l.1 : ℕ)

/-- The position at which the gap `P` starts: the exit of the letter before it. -/
def gapStart (w : List (Letter n)) (P : Fin w.length) : ℤ :=
  exit (w[(P.val + (w.length - 1)) % w.length]'(Nat.mod_lt _ P.pos))

/-- The position at which the gap `P` ends: the entry of the letter `P`. -/
def gapEnd (w : List (Letter n)) (P : Fin w.length) : ℤ :=
  entry w[P.val]

/-- Twice the algebraic crossing number of a piece from `a` to `b` with one from `c` to `d`. -/
def linking (a b c d : ℤ) : ℤ :=
  -((SignType.sign (c - a) : ℤ) - SignType.sign (d - a) - SignType.sign (c - b) +
    SignType.sign (d - b))

/-- The conjugacy class of a word. -/
def wordClass (w : List (Letter n)) : ConjClasses (FreeGroup (Fin n)) :=
  ConjClasses.mk (FreeGroup.mk w)

/-- The letters from the gap `P` forward to the gap `Q`, none when `P = Q`. -/
def between (w : List (Letter n)) (P Q : Fin w.length) : List (Letter n) :=
  (w.rotate P.val).take ((Q.val + (w.length - P.val)) % w.length)

variable (K : Type*) [Field K]

/-- Goldman's bracket of two words: every pair of gaps contributes its crossing number times the
word that runs once round each word from there. -/
def bracket (w v : List (Letter n)) : ConjClasses (FreeGroup (Fin n)) →₀ K :=
  ∑ P : Fin w.length, ∑ Q : Fin v.length,
    Finsupp.single (wordClass (w.rotate P.val ++ v.rotate Q.val))
      ((linking (gapStart w P) (gapEnd w P) (gapStart v Q) (gapEnd v Q) : K) / 2)

/-- The exponent sum of a word. -/
def exponentSum (w : List (Letter n)) : ℤ :=
  (w.map fun l => if l.2 then (1 : ℤ) else -1).sum

/-- The framed cobracket of a word: every ordered pair of gaps contributes its crossing number
times the two words between them, and the crossings within the gaps of the representative of
rotation number zero give a multiple of `1 ∧ |w|`. -/
def cobracket (w : List (Letter n)) :
    ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)) →₀ K :=
  (∑ P : Fin w.length, ∑ Q : Fin w.length, if P = Q then 0 else
    Finsupp.single (wordClass (between w P Q), wordClass (between w Q P))
      ((linking (gapStart w P) (gapEnd w P) (gapStart w Q) (gapEnd w Q) : K) / 2)) +
  (((∑ P : Fin w.length, (SignType.sign (gapEnd w P - gapStart w P) : ℤ)) - exponentSum w : ℤ) / 2
      : K) • (Finsupp.single (ConjClasses.mk (1 : FreeGroup (Fin n)), wordClass w) (1 : K) -
        Finsupp.single (wordClass w, ConjClasses.mk (1 : FreeGroup (Fin n))) 1)

end GoldmanTuraev.Gap

end
