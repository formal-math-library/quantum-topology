/-
The exponential series of the framing operator at the first power sum.
-/
import Canon.Lemmas.Homfly.TorusKnot.Homogeneous

/-!
# The series of factorisations

The framing operator multiplies the Schur function `s_λ` by `exp (ħ κ_λ / 2)`, and `κ_λ / 2` is the
value of the sum of all transpositions on the representation of `λ`.  So its value at a product of
power sums, taken at `p_1 = 1` and `p_k = 0` for `k ≥ 2`, is the exponential series that counts the
factorisations of a permutation into transpositions.

## Main definitions

* `GromovWitten.evalFirst`: the evaluation `p_1 ↦ 1`, `p_k ↦ 0` for `k ≥ 2`.
* `GromovWitten.factorizationSeries`: the series of a list of cycle lengths.

## Main results

* `GromovWitten.evalFirst_cumulant`: its cumulants.
* `GromovWitten.eval_pow_mul`: the degree of a symmetric function by scaling.
-/

noncomputable section

open MvPolynomial SymmetricFunction Homfly.TorusKnot

namespace GromovWitten

/-- The evaluation of symmetric functions at `p_1 = 1` and `p_k = 0` for `k ≥ 2`. -/
def evalFirst (L : Type*) [CommRing L] : MvPolynomial ℕ L →+* L :=
  eval fun j => if j = 0 then 1 else 0

/-- The exponential series of the factorisations of a permutation with the given cycle lengths
into transpositions. -/
def factorizationSeries (K : List ℕ+) : LaurentSeries ℂ :=
  evalFirst _ (gPos 1 K)

/-- The cumulants of the series are the values of the cumulants of the framed products. -/
theorem evalFirst_cumulant (m : ℕ+) (K : List ℕ+) :
    evalFirst _ (cumulant (gPos 1) m K) = cumulant factorizationSeries m K :=
  map_connectedPart (evalFirst _) (fun S => gPos 1 (m :: S)) (gPos 1) rfl K

/-- Scaling `p_k` by `z ^ k` scales a symmetric function of degree `d` by `z ^ d`. -/
theorem eval_pow_mul {L : Type*} [CommRing L] {G : MvPolynomial ℕ L} {d : ℕ}
    (hG : IsWeightedHomogeneous partWeight G d) (z : L) (x : ℕ → L) :
    eval (fun j => z ^ (j + 1) * x j) G = z ^ d * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd := hG (mem_support_iff.1 hs)
  rw [Finsupp.weight_apply, Finsupp.sum] at hd
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← hd]
  simp only [partWeight, smul_eq_mul, mul_comm (s _)]
  ring

end GromovWitten
