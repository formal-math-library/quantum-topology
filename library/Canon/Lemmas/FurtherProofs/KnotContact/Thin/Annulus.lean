/-
The algebra of the chords of a thin knot, in terms of the passages between its slices.
-/
import Canon.Lemmas.NgDGA.Basic
import Canon.Lemmas.FurtherProofs.KnotContact.Windows.Cylinder
import Mathlib.Data.ZMod.Basic

/-!
# Annular algebras

A thin knot has `2 m` narrow slices, and a wide one after each of them.  At each slice its strands are
numbered.  The short chords at a narrow slice are cords; those at the wide slice after it relate the
cords of the narrow slices on its two sides.  The long chords join a slice to the opposite one, and their
differential is the sum of the discs over one half of the circle and over the other one.

The passage from a slice to the next one is a twist: it expresses the cords before it in terms of the
cords after it, and its matrices do so for long chords that end, or begin, on the strands.  First the
passage `s`, then the passage `t` is the product `t * s`.

## Main definitions

* `KnotContact.Thin.SlicedChord n m`: names for the chords.
* `KnotContact.Thin.cords R s`: the cords at the slice `s`.
* `KnotContact.Thin.arc R s l`: the words in the short chords of `l` steps from `s` on.
* `KnotContact.Thin.steps t s l`: the passage through `l` steps from `s` on.
* `KnotContact.Thin.IsAnnular t d X Y ξ η`: the differential `d` of a thin knot with passages `t`.
-/

noncomputable section

namespace KnotContact.Thin

open NgDGA Windows

/-- Names for the chords of a thin knot with `2 m` narrow slices. -/
inductive SlicedChord (n m : ℕ) where
  /-- The short chord from the strand `j` to the strand `i`, `p = (i, j)`, at the narrow slice `s`. -/
  | a (s : ZMod (2 * m)) (p : OffDiag (Fin n))
  /-- The same at the wide slice after it. -/
  | b (s : ZMod (2 * m)) (p : OffDiag (Fin n))
  /-- The long chord from the strand `j` at the narrow slice `s` to the strand `i` at the opposite
  one. -/
  | c (s : ZMod (2 * m)) (i j : Fin n)
  /-- The same at the wide slice after it. -/
  | e (s : ZMod (2 * m)) (i j : Fin n)

/-- The degree of a chord. -/
def SlicedChord.degree {n m : ℕ} : SlicedChord n m → ℕ
  | a _ _ => 0
  | b _ _ => 1
  | c _ _ _ => 1
  | e _ _ _ => 2

variable (R : Type*) [CommRing R] {n m : ℕ}

/-- The cords as chords of the slice `s`. -/
def cords (s : ZMod (2 * m)) : CordAlg R (Fin n) →ₐ[R] FreeAlgebra R (SlicedChord n m) :=
  FreeAlgebra.lift R fun p => FreeAlgebra.ι R (.a s p)

/-- The long chords of the slice `s`. -/
def longChords (s : ZMod (2 * m)) : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m)) :=
  fun i j => FreeAlgebra.ι R (.c s i j)

/-- The algebra of the short chords of `l` steps from the slice `s` on: those of `l + 1` narrow slices
and of the wide slices between them. -/
def arc (s : ZMod (2 * m)) (l : ℕ) : Subalgebra R (FreeAlgebra R (SlicedChord n m)) :=
  Algebra.adjoin R ({x | ∃ k : ℕ, k ≤ l ∧ ∃ p, x = FreeAlgebra.ι R (.a (s + (k : ZMod (2 * m))) p)} ∪
    {x | ∃ k : ℕ, k < l ∧ ∃ p, x = FreeAlgebra.ι R (.b (s + (k : ZMod (2 * m))) p)})

/-- The value of a word in the chords when all slices are the same: the short chords of the narrow
slices become cords, the other ones vanish. -/
def collapse : FreeAlgebra R (SlicedChord n m) →ₐ[R] CordAlg R (Fin n) :=
  FreeAlgebra.lift R fun
    | .a _ p => FreeAlgebra.ι R p
    | _ => 0

variable {R}

/-- The passage through `l` steps from the slice `s` on. -/
def steps (t : ZMod (2 * m) → Twist R (Fin n)) : ZMod (2 * m) → ℕ → Twist R (Fin n)
  | _, 0 => 1
  | s, l + 1 => steps t (s + 1) l * t s

/-- The slice on the other side of the axis. -/
def opposite (s : ZMod (2 * m)) : ZMod (2 * m) :=
  s + ((m : ℕ) : ZMod (2 * m))

/-- Words `M` for long chords of the slice after `s`, moved back to those of the slice `s`: both ends go
back by one step. -/
def moved (t : ZMod (2 * m) → Twist R (Fin n)) (s : ZMod (2 * m))
    (M : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))) :
    Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m)) :=
  (t (opposite s)).L.map (cords R (opposite s + 1)) * M * (t s).R'.map (cords R (s + 1))

/-- The values `d` are the differential of a thin knot whose strands go from the slice `s` to the next
one by the passage `t s`.  A long chord of the slice `s` bounds the discs `X s` over the half circle that
begins there and `Y s` over the other one; `ξ s` and `η s` are those of the long chords at wide slices.
A disc may have corners one slice outside of its half circle.  Both halves are flat: when the half circle
moves on, the half turns change by the passages at its ends. -/
structure IsAnnular (t : ZMod (2 * m) → Twist R (Fin n))
    (d : SlicedChord n m → FreeAlgebra R (SlicedChord n m))
    (X Y ξ η : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))) : Prop where
  isSemifree : IsSemifree SlicedChord.degree d
  isUnit : ∀ s, IsUnit (t s)
  b : ∀ s p, d (.b s p) = FreeAlgebra.ι R (.a s p) - cords R (s + 1) ((t s).φ (FreeAlgebra.ι R p))
  c : ∀ s i j, d (.c s i j) = X s i j + Y s i j
  e : ∀ s i j, d (.e s i j) =
    FreeAlgebra.ι R (.c s i j) - moved t s (longChords R (s + 1)) i j + ξ s i j + η s i j
  X_mem : ∀ s i j, X s i j ∈ arc R (s - 1) (m + 2)
  Y_mem : ∀ s i j, Y s i j ∈ arc R (opposite s - 1) (m + 2)
  ξ_mem : ∀ s i j, ξ s i j ∈ arc R (s - 1) (m + 3)
  η_mem : ∀ s i j, η s i j ∈ arc R (opposite s - 1) (m + 3)
  X_homog : ∀ s, MatHomog SlicedChord.degree 0 (X s)
  Y_homog : ∀ s, MatHomog SlicedChord.degree 0 (Y s)
  ξ_homog : ∀ s, MatHomog SlicedChord.degree 1 (ξ s)
  η_homog : ∀ s, MatHomog SlicedChord.degree 1 (η s)
  flat_X : ∀ s, X s - moved t s (X (s + 1)) + (ξ s).map (signedDer SlicedChord.degree d) = 0
  flat_Y : ∀ s, Y s - moved t s (Y (s + 1)) + (η s).map (signedDer SlicedChord.degree d) = 0

/-- The other half of the circle is constant, with one step more at each end. -/
def IsConstantHalf (t : ZMod (2 * m) → Twist R (Fin n)) : Prop :=
  ∀ k : ℕ, m ≤ k + 1 → k ≤ 2 * m → t (k : ZMod (2 * m)) = 1

end KnotContact.Thin
