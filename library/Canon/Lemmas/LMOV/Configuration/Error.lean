/-
The error terms of the congruences of configurations.
-/
import Canon.Lemmas.LMOV.Configuration.Basic
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Error terms

An error term of order `r` for a configuration is a combination of cumulants of configurations
with fewer marked positions, over classes of which one is ordinary and `r` are marked.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace LMOV.Configuration.Config

variable (C : Config)

/-- The same labels on another word. -/
def withWord (w : List (ℕ × Bool)) : Config where
  k := C.k
  word := w
  lab := C.lab
  marked := C.marked

/-- The word `w` on the positions below the last. -/
def dropTop (w : List (ℕ × Bool)) : Config where
  k := C.k - 1
  word := w
  lab := C.lab
  marked := C.marked

variable {R : Type*} [CommRing R] (P : Setting R)

/-- The cumulants that may occur in an error term of order `r` for `C` on `N` strands. -/
def errorSet (N r : ℕ) : Set R :=
  {x | ∃ (C' : Config) (A : Finset ℕ), C'.IsValid ∧ C'.markedPositions < C.markedPositions ∧
    C'.strands P.n C'.classes ≤ N ∧ A ⊆ C'.classes ∧ (∃ c ∈ A, C'.marked c = false) ∧
    (A.filter fun c => C'.marked c = true).card = r ∧ x = C'.khat P N A}

/-- An error term of order `r`. -/
def IsErrorTerm (N r : ℕ) (x : R) : Prop :=
  x ∈ Submodule.span R (C.errorSet P N r)

/-- The number of marked classes among `A`. -/
def markedCount (A : Finset ℕ) : ℕ := (A.filter fun c => C.marked c = true).card

end LMOV.Configuration.Config
