import Canon.Lemmas.LawrenceKrammer.Cap
import Canon.Published3.Braid.KrammerCupCap
import Mathlib.Tactic.LinearCombination

/-!
# The cup–cap operators on the Lawrence–Krammer module

`Published3.krammerCupCap q t n i` is the cup–cap operator of the Birman–Murakami–Wenzl algebra on
the Lawrence–Krammer module, for units `q` and `t` with `1 - q` invertible.  `LawrenceKrammer.cap`
is the same operator without the denominator, on the pairs of any numbers.

## Main results

* `cap_emb_eq`: on the pairs of numbers below `n` the second operator is `-(1 - q) q t` times the
  first one.
-/

open LawrenceKrammer
open scoped Matrix

namespace Published3.Links.KrammerCupCap

variable {R : Type*} [CommRing R] (q t : Rˣ) [Invertible (1 - (q : R))] {n : ℕ}

/-- The matrix of `LawrenceKrammer.cap` is a multiple of the cup–cap operator. -/
theorem capMatrix_eq (i : Fin (n - 1)) :
    capMatrix (q : R) (t : R) n i = (-((1 - (q : R)) * q * t)) • krammerCupCap q t n i := by
  have hS : (rep q t n (Braid.BraidGroup.σ i)).val = genMatrix (q : R) (t : R) n i := by
    rw [rep, Braid.BraidGroup.lift_σ, genUnit]
  have h1 := genMatrix_sq (q : R) (t : R) i
  have h2 := capMatrix_mul_genMatrix (q : R) (t : R) i
  have h3 : (1 - (q : R)) * ⅟(1 - (q : R)) = 1 := mul_invOf_self _
  rw [← hS] at h1 h2
  have h4 : krammerCupCap q t n i * (rep q t n (Braid.BraidGroup.σ i)).val =
      (⅟(1 - (q : R)) * q) • capMatrix (q : R) (t : R) n i := by
    rw [krammerCupCap, map_inv, sub_mul, Matrix.smul_mul, sub_mul, Matrix.smul_mul, Units.inv_mul,
      h1, one_mul]
    match_scalars
    · linear_combination h3
    · ring
    · ring
  rw [← Units.mul_left_inj (rep q t n (Braid.BraidGroup.σ i)), h2, Matrix.smul_mul, h4, smul_smul]
  congr 1
  linear_combination ((q : R) ^ 2 * t) * h3

/-- **The two cup–cap operators agree up to a factor.**  On the pairs `(j, k)` with `j < k < n` the
operator `LawrenceKrammer.cap` is `-(1 - q) q t` times the cup–cap operator on the Lawrence–Krammer
module of the braid group on `n` strands. -/
theorem cap_emb_eq (i : Fin (n - 1)) (c : Pair n → R) :
    cap (q : R) (t : R) i (emb n c) =
      (-((1 - (q : R)) * q * t)) • emb n (krammerCupCap q t n i *ᵥ c) := by
  rw [cap_emb, capMatrix_eq, Matrix.smul_mulVec, map_smul]

end Published3.Links.KrammerCupCap
