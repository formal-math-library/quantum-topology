/-
Braids on bundles of any sizes with any decorations.
-/
import Canon.Lemmas.LMOV.Configuration.Basic

/-!
# Decorated bundles of any sizes

The value of a sublink of a labelled word whose class `c` is drawn with bundles of `b c` strands
and carries an element of the algebra on `b c` strands at its first position.  The moments of the
power sums and of their twists are of this form; configurations are the case of the sizes `n`
and `1`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace LMOV.Configuration

open Congruence Cable HeckeAlgebraB

/-- A labelled word with a bundle size for every class. -/
structure Bundled where
  /-- The number of positions. -/
  k : ℕ
  /-- The word. -/
  word : List (ℕ × Bool)
  /-- The class of the position above the word. -/
  lab : ℕ → ℕ
  /-- The bundle size of a class. -/
  size : ℕ → ℕ

namespace Bundled

variable (B : Bundled)

/-- The classes that occur. -/
def classes : Finset ℕ := (Finset.range B.k).image B.lab

/-- The size of the bundle at a position in the sublink of the classes `S`. -/
def sizes (S : Finset ℕ) (p : ℕ) : ℕ :=
  if p < B.k ∧ B.lab p ∈ S then B.size (B.lab p) else 0

/-- The number of strands of the sublink. -/
def strands (S : Finset ℕ) : ℕ := ∑ p ∈ Finset.range B.k, B.sizes S p

/-- Each class is one cycle and the word stays on the positions. -/
structure IsValid : Prop where
  isWordOn : IsWordOn B.k B.word
  lab_perm : ∀ p < B.k, B.lab (wordPerm B.word p) = B.lab p
  sameCycle : ∀ p < B.k, ∀ q < B.k, B.lab p = B.lab q → (wordPerm B.word).SameCycle p q

variable {R : Type*} [CommRing R] (s : Rˣ) (circle param : R)

/-- The decorations, one on the first position of each class of `S`. -/
def decoProd (N : ℕ) (S : Finset ℕ) (D : ∀ c, Hk s (B.size c)) : Hk s N :=
  ((List.range B.k).map fun p => if B.lab p ∈ S ∧ ∀ q < p, B.lab q ≠ B.lab p then
    slot _ _ N (offset (B.sizes S) p) (D (B.lab p)) else 1).prod

/-- The value of the sublink of the classes `S` with the decorations `D`. -/
def value (N : ℕ) (D : ∀ c, Hk s (B.size c)) (S : Finset ℕ) : R :=
  circle ^ B.strands S * Induced.family param N (B.decoProd s N S D *
    (crossHom s N (wordBraid N B.word (B.sizes S)) : Hk s N))

end Bundled

end LMOV.Configuration
