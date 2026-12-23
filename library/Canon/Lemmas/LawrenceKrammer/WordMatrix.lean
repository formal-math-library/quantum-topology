import Canon.Lemmas.LawrenceKrammer.Rep
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The Lawrence–Krammer matrices of positive words

A positive word is a list of indices of Artin generators. This file introduces the braid
`wordBraid w` of a positive word and the product `wordMatrix q t w` of the matrices
`genMatrix q t n i` along the word, for arbitrary parameters `q`, `t` of a commutative ring
(not necessarily units, so that `t = 0` is allowed), and proves:

* `wordMatrix_map`: these products are compatible with ring homomorphisms;
* `rep_wordBraid`: for unit parameters, the product is the matrix of the braid of the word in
  the Lawrence–Krammer representation;
* `wordMatrix_congr`: two positive words with the same braid have the same product of matrices,
  for all parameters in all commutative rings. This is proved over the polynomial ring
  `ℤ[q, t]`, inside its field of fractions where the parameters are units, and then specialised.
-/

namespace LawrenceKrammer

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The braid of a positive word: the product of the Artin generators with the indices listed
in the word. -/
def wordBraid (w : List (Fin (n - 1))) : Braid.BraidGroup n :=
  (w.map Braid.BraidGroup.σ).prod

/-- The braid of the empty word is the trivial braid. -/
@[simp]
theorem wordBraid_nil : wordBraid ([] : List (Fin (n - 1))) = 1 :=
  rfl

/-- The braid of a word with a first letter `i` is `σ i` times the braid of the rest. -/
@[simp]
theorem wordBraid_cons (i : Fin (n - 1)) (w : List (Fin (n - 1))) :
    wordBraid (i :: w) = Braid.BraidGroup.σ i * wordBraid w := by
  simp [wordBraid]

/-- The product of the matrices `genMatrix q t n i` along a positive word. -/
def wordMatrix (q t : R) (w : List (Fin (n - 1))) : Matrix (Pair n) (Pair n) R :=
  (w.map (genMatrix q t n)).prod

/-- The matrix of the empty word is the identity matrix. -/
@[simp]
theorem wordMatrix_nil (q t : R) : wordMatrix q t ([] : List (Fin (n - 1))) = 1 :=
  rfl

/-- The matrix of a word with a first letter `i` is `genMatrix q t n i` times the matrix of the
rest. -/
@[simp]
theorem wordMatrix_cons (q t : R) (i : Fin (n - 1)) (w : List (Fin (n - 1))) :
    wordMatrix q t (i :: w) = genMatrix q t n i * wordMatrix q t w := by
  simp [wordMatrix]

/-- The matrices of positive words are compatible with ring homomorphisms. -/
theorem wordMatrix_map {S : Type*} [CommRing S] (f : R →+* S) (q t : R)
    (w : List (Fin (n - 1))) : (wordMatrix q t w).map f = wordMatrix (f q) (f t) w := by
  induction w with
  | nil => simp [Matrix.map_one]
  | cons i w ih => rw [wordMatrix_cons, wordMatrix_cons, Matrix.map_mul, ih, genMatrix_map]

/-- For unit parameters, the matrix of a positive word is the matrix of its braid in the
Lawrence–Krammer representation. -/
theorem rep_wordBraid (q t : Rˣ) (w : List (Fin (n - 1))) :
    (rep q t n (wordBraid w) : Matrix (Pair n) (Pair n) R) = wordMatrix (q : R) (t : R) w := by
  induction w with
  | nil => simp
  | cons i w ih => rw [wordBraid_cons, map_mul, Units.val_mul, ih, rep_σ_val, wordMatrix_cons]

/-- Two positive words with the same braid have the same matrix over the polynomial ring
`ℤ[q, t]`. -/
theorem wordMatrix_X_congr {w w' : List (Fin (n - 1))} (h : wordBraid w = wordBraid w') :
    wordMatrix (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) w =
      wordMatrix (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) w' := by
  let F := FractionRing (MvPolynomial (Fin 2) ℤ)
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 2) ℤ) F) :=
    IsFractionRing.injective _ _
  have h0 : algebraMap (MvPolynomial (Fin 2) ℤ) F (MvPolynomial.X 0) ≠ 0 := fun h0 =>
    MvPolynomial.X_ne_zero (R := ℤ) (0 : Fin 2) (hinj (h0.trans (map_zero _).symm))
  have h1 : algebraMap (MvPolynomial (Fin 2) ℤ) F (MvPolynomial.X 1) ≠ 0 := fun h1 =>
    MvPolynomial.X_ne_zero (R := ℤ) (1 : Fin 2) (hinj (h1.trans (map_zero _).symm))
  have key := congrArg (fun b => (rep (Units.mk0 _ h0) (Units.mk0 _ h1) n b).val) h
  simp only [rep_wordBraid, Units.val_mk0] at key
  rw [← wordMatrix_map, ← wordMatrix_map] at key
  exact Matrix.map_injective hinj key

/-- Two positive words with the same braid have the same product of Lawrence–Krammer matrices,
for all parameters `q`, `t` of any commutative ring, units or not. -/
theorem wordMatrix_congr {w w' : List (Fin (n - 1))} (h : wordBraid w = wordBraid w')
    (q t : R) : wordMatrix q t w = wordMatrix q t w' := by
  have key := congrArg
    (fun M => M.map (MvPolynomial.eval₂Hom (Int.castRingHom R) ![q, t])) (wordMatrix_X_congr h)
  simp only [wordMatrix_map, MvPolynomial.eval₂Hom_X'] at key
  simpa using key

end LawrenceKrammer
