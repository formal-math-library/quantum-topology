import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Other.Proofs.Lemmas.KnotPolynomial.FigureEight.ColoredJones
import Canon.Published3.JonesFunction.FigureEight

/-!
# Habiro's sum for the figure-eight knot

The proof that computes the coloured Jones polynomials of the figure-eight knot from a closed braid
ends with the sum `Canon.FigureEight.figureEightSum n` of products of consecutive differences
`A ^ (2 i) - A ^ (-2 i)`.  It is `A² - A⁻²` times the official function
`Published3.JonesFunction.figureEight` of the colour `n`.

## Main results

* `Published3.Links.qSub_mul_cyclotomicFactor`: the summands.
* `Published3.Links.figureEightSum_eq`: the sums.
-/

open Finset LaurentPolynomial
open Canon Canon.FigureEight Canon.Trefoil

namespace Published3.Links

/-- The factor of index `k` in the colour `n`, times `A ^ (2 n) - A ^ (-2 n)`, is the product of the
differences `A ^ (2 i) - A ^ (-2 i)` for `i` from `n - k` to `n + k`. -/
theorem qSub_mul_cyclotomicFactor (n : ℤ) (k : ℕ) :
    qSub n * JonesFunction.cyclotomicFactor (laurentVariable ^ 4) (laurentVariable ^ (4 * n)) k =
      qProd (n - k) (2 * k + 1) := by
  induction k with
  | zero => simp [JonesFunction.cyclotomicFactor, ColoredJones.sigma, qProd]
  | succ k ih =>
    have e : ((laurentVariable ^ 4 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 4 :=
      QHolonomicity.val_laurentVariable_zpow 4
    have e' : (((laurentVariable ^ 4)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-4) :=
      Units.inv_eq_of_mul_eq_one_right (by rw [e, ← T_add, add_neg_cancel, T_zero])
    have h : JonesFunction.cyclotomicFactor (laurentVariable ^ 4) (laurentVariable ^ (4 * n))
        (k + 1) =
          JonesFunction.cyclotomicFactor (laurentVariable ^ 4) (laurentVariable ^ (4 * n)) k *
            (qSub (n - (k + 1)) * qSub (n + (k + 1))) := by
      rw [JonesFunction.cyclotomicFactor, ColoredJones.sigma, prod_range_succ, Polynomial.eval_mul,
        ← ColoredJones.sigma, ← JonesFunction.cyclotomicFactor, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, ColoredJones.qSum, Int.natAbs_natCast, e, e',
        ← zpow_neg, QHolonomicity.val_laurentVariable_zpow, QHolonomicity.val_laurentVariable_zpow]
      simp only [T_pow, qSub, mul_sub, sub_mul, ← T_add]
      push_cast
      ring_nf
    rw [h, ← mul_assoc, ih, show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring,
      qProd_succ (n - ((k + 1 : ℕ) : ℤ)), qProd_succ' (n - ((k + 1 : ℕ) : ℤ)),
      show n - ((k + 1 : ℕ) : ℤ) + 1 = n - k by push_cast; ring,
      show n - ((k + 1 : ℕ) : ℤ) + ((2 * k + 1 + 1 : ℕ) : ℤ) = n + (k + 1) by push_cast; ring]
    push_cast
    ring

/-- **Habiro's sum**: the sum for the closed braid in the colour `n` is `A² - A⁻²` times the
function of the figure-eight knot. -/
theorem figureEightSum_eq (n : ℕ) :
    figureEightSum n = qSub 1 * JonesFunction.figureEight laurentVariable n := by
  have h : qSub 1 * QuantumGroup.qInt (laurentVariable ^ 2) n = qSub n := by
    have h := QuantumGroup.sub_inv_mul_qInt (laurentVariable ^ (2 : ℤ)) n
    rw [← zpow_neg, ← zpow_mul, ← zpow_mul] at h
    simp only [QHolonomicity.val_laurentVariable_zpow] at h
    rw [qSub, qSub, mul_one, mul_one, neg_mul, ← mul_neg]
    exact h
  rw [figureEightSum, JonesFunction.figureEight, ← mul_assoc, h, mul_sum, Int.natAbs_natCast]
  exact sum_congr rfl fun k _ => (qSub_mul_cyclotomicFactor n k).symm

end Published3.Links
