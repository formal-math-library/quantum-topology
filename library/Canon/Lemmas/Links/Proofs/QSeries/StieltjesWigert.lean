import Canon.Published.QSeries.StieltjesWigert
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.TwistTransform
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# The Stieltjes–Wigert polynomials and sums with squares

The sum `∑ᵢ [n, i] q ^ (i²) z ^ i` over Gaussian binomial coefficients is the value of a
Stieltjes–Wigert polynomial at `-z`.

## Main results

* `Published.Links.StieltjesWigert.eval_stieltjesWigert`: the values.
* `Published.Links.StieltjesWigert.stieltjesWigert_eq_squareSum`: the polynomials.
* `Published.Links.StieltjesWigert.map_squareSum`: parameters `q` that become units in another ring.
-/

namespace Published.Links.StieltjesWigert

open Finset Polynomial VolumeConjecture.Expansion
open Canon.MelvinMorton (gaussian)

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The Gaussian binomial coefficients `Canon.MelvinMorton.gaussian` and `qBinomial` agree at a unit
`q`. -/
theorem gaussian_eq_qBinomial (q : Rˣ) : ∀ n k : ℕ, gaussian (q : R) n k = qBinomial q n k
  | 0, 0 => rfl
  | _ + 1, 0 => rfl
  | 0, _ + 1 => rfl
  | n + 1, k + 1 => by
    rw [gaussian, gaussian_eq_qBinomial q n k, gaussian_eq_qBinomial q n (k + 1)]
    simp only [qBinomial, qBinomialNat, Units.val_pow_eq_pow_val]

/-- Gaussian binomial coefficients are compatible with homomorphisms of rings. -/
theorem map_gaussian (f : R →+* S) (q : R) : ∀ n k : ℕ, f (gaussian q n k) = gaussian (f q) n k
  | 0, 0 => map_one f
  | _ + 1, 0 => map_one f
  | 0, _ + 1 => map_zero f
  | n + 1, k + 1 => by
    rw [gaussian, gaussian, map_add, map_mul, map_pow, map_gaussian f q n k,
      map_gaussian f q n (k + 1)]

/-- **The Stieltjes–Wigert polynomials.** The value of the polynomial
`Published.QSeries.stieltjesWigert q n` at `-z` is `VolumeConjecture.Expansion.squareSum q z n`. -/
theorem eval_stieltjesWigert (q : Rˣ) (n : ℕ) (z : R) :
    (QSeries.stieltjesWigert q n).eval (-z) = squareSum (q : R) z n := by
  simp only [QSeries.stieltjesWigert, squareSum, eval_finsetSum, eval_mul, eval_C, eval_pow,
    eval_neg, eval_X, neg_neg, gaussian_eq_qBinomial, sq]

/-- The polynomial `Published.QSeries.stieltjesWigert q n` is the sum
`VolumeConjecture.Expansion.squareSum q (-X) n` in the polynomial ring. -/
theorem stieltjesWigert_eq_squareSum (q : Rˣ) (n : ℕ) :
    QSeries.stieltjesWigert q n = squareSum (C (q : R)) (-X) n := by
  simp only [QSeries.stieltjesWigert, squareSum, C_mul, C_pow, ← gaussian_eq_qBinomial,
    map_gaussian C, sq]

/-- If the parameter `q` becomes a unit `u` under a homomorphism of rings, the sum
`VolumeConjecture.Expansion.squareSum q z n` becomes the value of
`Published.QSeries.stieltjesWigert u n`. -/
theorem map_squareSum (f : R →+* S) {q : R} {u : Sˣ} (h : f q = u) (z : R) (n : ℕ) :
    f (squareSum q z n) = (QSeries.stieltjesWigert u n).eval (-f z) := by
  simp only [eval_stieltjesWigert, squareSum, map_sum, map_mul, map_pow, map_gaussian, h]

end Published.Links.StieltjesWigert
