/-
The algebra of words of discs and its signed derivations.
-/
import Canon.KnotContact.Enhanced.Triple
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The algebra of words of discs

A disc with boundary on the conormal torus of a knot gives a word: the classes of its boundary arcs
with its negative chords between them.  The words span an algebra in which the classes do not
commute with the chords.  A signed count of discs gives its values on the chords; a differential
is the signed derivation with given values that kills the classes, and a map of such algebras is
the algebra map that keeps the classes.

## Main definitions

* `KnotContact.WordAlgebra R X`: the algebra.
* `KnotContact.chordLetter`, `KnotContact.substWord`: letters and substitution of words for them.
* `KnotContact.wordParity`, `KnotContact.wordDer`, `KnotContact.wordHom`: the parity automorphism,
  the derivations and the maps.
* `KnotContact.DiscCount R X Y`: finitely many discs with coefficients and words for each chord.
-/

noncomputable section

namespace KnotContact

variable (R : Type) [CommRing R]

/-- The algebra over `R` of the words in the letters `X` and the classes of the torus. -/
abbrev WordAlgebra (X : Type) : Type :=
  MonoidAlgebra R (ChordWord X)

variable {R} {X Y : Type}

/-- A letter as a word. -/
def chordLetter (x : X) : ChordWord X :=
  Monoid.Coprod.inr (FreeMonoid.of x)

/-- The classes `β` with the words `v` between them: `β 0 v 0 β 1 ⋯ v (m - 1) β m`. -/
def substWord {m : ℕ} (β : Fin (m + 1) → Multiplicative (ℤ × ℤ)) (v : Fin m → ChordWord X) :
    ChordWord X :=
  Monoid.Coprod.inl (β 0) *
    (List.ofFn fun i : Fin m => v i * Monoid.Coprod.inl (β i.succ)).prod

theorem substWord_chordLetter {m : ℕ} (β : Fin (m + 1) → Multiplicative (ℤ × ℤ)) (b : Fin m → X) :
    substWord β (fun i => chordLetter (b i)) = alternatingWord β b :=
  rfl

/-- The algebra map that keeps the classes and sends the letters to `f`. -/
def wordHom (f : X → WordAlgebra R Y) : WordAlgebra R X →ₐ[R] WordAlgebra R Y :=
  MonoidAlgebra.lift R _ _ (Monoid.Coprod.lift
    ((MonoidAlgebra.of R (ChordWord Y)).comp Monoid.Coprod.inl) (FreeMonoid.lift f))

/-- The parity automorphism: a letter of degree `k` goes to `(-1) ^ k` times itself. -/
def wordParity (deg : X → ℕ) : WordAlgebra R X →ₐ[R] WordAlgebra R X :=
  wordHom fun x => (-1 : R) ^ deg x • MonoidAlgebra.of R _ (chordLetter x)

/-- The signed derivation with the values `d` on the letters that is zero on the classes, read off
an algebra map into triangular matrices. -/
def wordDer (deg : X → ℕ) (d : X → WordAlgebra R X) : WordAlgebra R X →ₗ[R] WordAlgebra R X :=
  (Matrix.entryLinearMap R (WordAlgebra R X) (0 : Fin 2) (1 : Fin 2)).comp
    (MonoidAlgebra.lift R (Matrix (Fin 2) (Fin 2) (WordAlgebra R X)) (ChordWord X)
      (Monoid.Coprod.lift
        (((Matrix.scalar (Fin 2)).toMonoidHom.comp (MonoidAlgebra.of R (ChordWord X))).comp
          Monoid.Coprod.inl)
        (FreeMonoid.lift fun x =>
          !![(-1 : R) ^ deg x • MonoidAlgebra.of R _ (chordLetter x), d x;
            0, MonoidAlgebra.of R _ (chordLetter x)]))).toLinearMap

variable (R X Y) in
/-- A finite count of discs: for each letter of `X` finitely many discs positive at it, each with a
coefficient, the classes of its arcs and the letters of `Y` between them. -/
structure DiscCount where
  /-- The discs positive at a letter. -/
  disc : X → Type
  /-- They are finitely many. -/
  fintype : ∀ c, Fintype (disc c)
  /-- The coefficient of a disc. -/
  coeff : ∀ {c}, disc c → R
  /-- The number of letters of its word. -/
  arity : ∀ {c}, disc c → ℕ
  /-- The classes of its word. -/
  arc : ∀ {c} (D : disc c), Fin (arity D + 1) → Multiplicative (ℤ × ℤ)
  /-- The letters of its word. -/
  chord : ∀ {c} (D : disc c), Fin (arity D) → Y

namespace DiscCount

variable (C : DiscCount R X Y)

instance (c : X) : Fintype (C.disc c) :=
  C.fintype c

/-- The word of a disc. -/
def word {c : X} (D : C.disc c) : ChordWord Y :=
  alternatingWord (C.arc D) (C.chord D)

/-- The value of the count at a letter. -/
def value (c : X) : WordAlgebra R Y :=
  ∑ D : C.disc c, C.coeff D • MonoidAlgebra.of R _ (C.word D)

/-- The word of a disc with the word `v` put in place of its letter `j`. -/
def wordWith {c : X} (D : C.disc c) (j : Fin (C.arity D)) (v : ChordWord Y) : ChordWord Y :=
  substWord (C.arc D) (Function.update (fun i => chordLetter (C.chord D i)) j v)

/-- The sign of moving a disc in front of the letter `j` past the letters before it. -/
def letterSign (deg : Y → ℕ) {c : X} (D : C.disc c) (j : Fin (C.arity D)) : R :=
  (-1) ^ ∑ i with i < j, deg (C.chord D i)

end DiscCount

end KnotContact

end
