import Canon.Lemmas.Links2.Polylogarithm.Multiple
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.ZetaLimit

/-!
# Polylogarithms of words

The proofs on the Drinfeld associator attach a power series to every word in `A = 0` and `B = 1`.
For a word that is empty or ends with `B` it is, up to the sign `(-1) ^ (number of B)`, the official
multiple polylogarithm of the exponents that the word spells: `A ^ (a - 1) B` stands for the
exponent `a`, and the last exponent comes first. For the other words, which are no multiple
polylogarithms, the power series is zero.

## Main statements

* `Published2.Links.KZ.polylogCoeff_eq`, `Published2.Links.KZ.polylogCoeff_eq_zero`: the Taylor
  coefficients.
* `Published2.Links.KZ.polylog_eq`: the functions on the unit disc.
-/

open Canon.FiniteType.KZ Finset

namespace Published2.Links.KZ

/-- The iterated sums of the proofs are the official Taylor coefficients. -/
theorem nestedTerm_eq (l : List ℕ) (n : ℕ) :
    nestedTerm l n = (Polylogarithm.coefficient l.reverse n : ℝ) := by
  induction l generalizing n with
  | nil => simp [nestedTerm, Polylogarithm.coefficient_nil, apply_ite]
  | cons a l ih => simp [nestedTerm, Polylogarithm.coefficient_concat, ih, div_eq_mul_inv]

/-- For a word that is empty or ends with `B` the Taylor coefficients of the proofs are the official
ones, up to the sign `(-1) ^ (number of B)`. -/
theorem polylogCoeff_eq {u : List (Fin 2)} (hu : u.getLast? ≠ some 0) (n : ℕ) :
    polylogCoeff u n = (-1) ^ u.count 1 * (Polylogarithm.coefficient (zetaArgs u) n : ℝ) := by
  have h := polylogCoeff_div_pow u 0 n hu (.inr rfl)
  rwa [pow_zero, div_one, nestedTerm_eq] at h

/-- For a word that ends with `A` the Taylor coefficients of the proofs are zero. -/
theorem polylogCoeff_eq_zero {u : List (Fin 2)} (hu : u.getLast? = some 0) (n : ℕ) :
    polylogCoeff u n = 0 := by
  induction u generalizing n with
  | nil => simp at hu
  | cons c u ih =>
    rcases eq_or_ne u [] with rfl | h
    · obtain rfl : c = 0 := by simpa using hu
      by_cases hn : n = 0 <;> simp [polylogCoeff, hn]
    · simp [polylogCoeff, ih (List.getLast?_cons_of_ne_nil h ▸ hu)]

/-- In the unit disc the polylogarithm of a word that is empty or ends with `B`, in the sense of the
proofs, is the official multiple polylogarithm, up to the sign `(-1) ^ (number of B)`. -/
theorem polylog_eq {u : List (Fin 2)} (hu : u.getLast? ≠ some 0) {t : ℝ} (ht : |t| < 1) :
    (polylog u t : ℂ) = (-1) ^ u.count 1 * Polylogarithm.multiple (zetaArgs u) t := by
  have h := (Polylogarithm.hasSum_multiple (zetaArgs u) (z := t) (by simpa using ht)).mul_left
    ((-1) ^ u.count 1)
  rw [← h.tsum_eq, polylog, Complex.ofReal_tsum]
  exact tsum_congr fun n => by rw [polylogCoeff_eq hu]; push_cast; ring

end Published2.Links.KZ
