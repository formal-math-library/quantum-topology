/-
The union of two alphabets given by their elementary symmetric functions.
-/
import Canon.Lemmas.FoamCategories.Comparison.TurnPair

/-!
# Unions of alphabets

An alphabet is given by its elementary symmetric functions, the coefficients of its generating
polynomial.  The union of two has the product of their generating polynomials.

* `FoamCat.alphabetPoly`: the generating polynomial.
* `FoamCat.unionAlphabet`: the elementary symmetric functions of the union of two alphabets.
* `FoamCat.segmentPoly_map_eq`: the alphabet of a segment at values of its variables.
-/

noncomputable section

open MvPolynomial

namespace FoamCat

variable {A B : Type*} [CommRing A] [CommRing B] {a c : ℕ}

/-- The generating polynomial of an alphabet with the elementary symmetric functions `u`. -/
def alphabetPoly (u : Fin a → A) : Polynomial A :=
  1 + ∑ i : Fin a, Polynomial.C (u i) * Polynomial.X ^ ((i : ℕ) + 1)

/-- The first `n` elementary symmetric functions of the union of two alphabets. -/
def unionAlphabet (n : ℕ) (u : Fin a → A) (w : Fin c → A) (j : Fin n) : A :=
  (alphabetPoly u * alphabetPoly w).coeff ((j : ℕ) + 1)

/-- The constant coefficient of an alphabet is one. -/
theorem coeff_zero_alphabetPoly (u : Fin a → A) : (alphabetPoly u).coeff 0 = 1 := by
  simp [alphabetPoly, Polynomial.coeff_X_pow]

/-- The other coefficients of an alphabet. -/
theorem coeff_succ_alphabetPoly (u : Fin a → A) (j : ℕ) :
    (alphabetPoly u).coeff (j + 1) = if h : j < a then u ⟨j, h⟩ else 0 := by
  rw [alphabetPoly, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_one,
    if_neg (Nat.succ_ne_zero j), zero_add]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩ (fun i _ hi => by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        if_neg (fun e => hi (Fin.ext (by simp only; omega))), mul_zero]) (by simp)]
    simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]

/-- The degree of an alphabet is at most its size. -/
theorem natDegree_alphabetPoly_le (u : Fin a → A) : (alphabetPoly u).natDegree ≤ a := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [coeff_succ_alphabetPoly, dif_neg (by omega)]

/-- An alphabet over another ring. -/
theorem map_alphabetPoly (φ : A →+* B) (u : Fin a → A) :
    (alphabetPoly u).map φ = alphabetPoly (φ ∘ u) := by
  simp [alphabetPoly, Polynomial.map_sum]

/-- A union over another ring. -/
theorem map_unionAlphabet (φ : A →+* B) {n : ℕ} (u : Fin a → A) (w : Fin c → A) :
    φ ∘ unionAlphabet n u w = unionAlphabet n (φ ∘ u) (φ ∘ w) := funext fun j => by
  simp only [Function.comp_apply, unionAlphabet, ← map_alphabetPoly, ← Polynomial.map_mul,
    Polynomial.coeff_map]

/-- The union is symmetric. -/
theorem unionAlphabet_comm (n : ℕ) (u : Fin a → A) (w : Fin c → A) :
    unionAlphabet n u w = unionAlphabet n w u :=
  funext fun j => by rw [unionAlphabet, unionAlphabet, mul_comm]

variable {k σ : Type} [CommRing k] {S : Type} {col : S → ℕ}

/-- The alphabet of a segment at values of its variables. -/
theorem segmentPoly_map_eq {A : Type*} [CommRing A]
    (φ : MvPolynomial (Σ s, Fin (col s)) k →+* A) (s : S) :
    (segmentPoly col k s).map φ = alphabetPoly fun i => φ (X ⟨s, i⟩) :=
  map_segmentPoly φ s (coeff_zero_alphabetPoly _) (natDegree_alphabetPoly_le _) fun i => by
    rw [coeff_succ_alphabetPoly, dif_pos i.isLt]

/-- A homogeneous alphabet is a graded polynomial. -/
theorem isGradedPoly_alphabetPoly {wt : σ → ℤ} {u : Fin a → MvPolynomial σ k}
    (hu : ∀ i, IsWeightedHomogeneous wt (u i) (2 * (((i : ℕ) : ℤ) + 1))) :
    IsGradedPoly wt (-2) (alphabetPoly u) 0 := fun j => by
  rcases j with _ | j
  · rw [coeff_zero_alphabetPoly]
    simpa using isWeightedHomogeneous_one k wt
  · rw [coeff_succ_alphabetPoly]
    split_ifs with h
    · convert hu ⟨j, h⟩ using 1
      push_cast
      ring
    · exact isWeightedHomogeneous_zero k wt _

/-- A union of homogeneous alphabets is homogeneous. -/
theorem isWeightedHomogeneous_unionAlphabet {wt : σ → ℤ} {n : ℕ}
    {u : Fin a → MvPolynomial σ k} {w : Fin c → MvPolynomial σ k}
    (hu : ∀ i, IsWeightedHomogeneous wt (u i) (2 * (((i : ℕ) : ℤ) + 1)))
    (hw : ∀ i, IsWeightedHomogeneous wt (w i) (2 * (((i : ℕ) : ℤ) + 1))) (j : Fin n) :
    IsWeightedHomogeneous wt (unionAlphabet n u w j) (2 * (((j : ℕ) : ℤ) + 1)) := by
  have h := ((isGradedPoly_alphabetPoly hu).mul (isGradedPoly_alphabetPoly hw)) ((j : ℕ) + 1)
  change IsWeightedHomogeneous wt ((alphabetPoly u * alphabetPoly w).coeff ((j : ℕ) + 1)) _
  rwa [show (2 : ℤ) * (((j : ℕ) : ℤ) + 1) = 0 + 0 - -2 * (((j : ℕ) + 1 : ℕ) : ℤ) by
    push_cast; ring]

end FoamCat
