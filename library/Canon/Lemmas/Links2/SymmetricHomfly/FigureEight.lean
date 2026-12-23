/-
The symmetrically coloured invariants of the figure-eight knot.
-/
import Canon.Lemmas.ColoredJones.StateSumMultisum
import Canon.Lemmas.Homfly.SymmetricColoured.FigureEightRecurrence
import Canon.Lemmas.QuantumGroup.UqAtEquiv
import Canon.Published2.SymmetricHomfly.FigureEight

/-!
# The figure-eight knot coloured by symmetric powers

The proofs write the unreduced invariants of the figure-eight knot as a sum of quotients of products
of brackets `b v ^ t - b⁻¹ v ^ (-t)`. The official invariants are reduced, with Gaussian binomial
coefficients and `q`-Pochhammer symbols.

## Main result

* `Published2.Links.SymmetricHomfly.figureEightSeq_eq`: the sum of the proofs is the official
  reduced invariant times the invariant of the unknot.
-/

open Finset Polynomial

namespace Published2.Links.SymmetricHomfly

open Homfly.SymColour Published2.SymmetricHomfly QHolonomic

variable {K : Type*} [Field K]

/-- The factorial of brackets `v ^ t - v ^ (-t)` in terms of a Gaussian binomial coefficient. -/
theorem qFact_eq_qBinomial_mul (v : Kˣ) {n s : ℕ} (h : s ≤ n) :
    qFact v n = ((v : K) ^ (s * (n - s)))⁻¹ * qBinomial (v ^ 2) n s *
      (qFact v s * qFact v ((n - s : ℕ) : ℤ)) := by
  have h1 := QuantumGroup.qBinomial_mul_qFactorial v h
  rw [← QuantumGroup.Uq.balancedBinomial_natCast, balancedBinomial] at h1
  have h2 : (v ^ (-((s : ℤ) * (n - s))) : Kˣ) = (v ^ (s * (n - s)))⁻¹ := by
    rw [zpow_neg, ← Nat.cast_sub h, ← Nat.cast_mul, zpow_natCast]
  rw [h2] at h1
  rw [ColoredJones.qFact_natCast, ColoredJones.qFact_natCast, ColoredJones.qFact_natCast, ← h1]
  nth_rewrite 1 [← Nat.add_sub_cancel' h]
  rw [pow_add]
  push_cast
  ring

/-- The product of pairs of brackets in one summand of the invariant of the figure-eight knot. -/
theorem prod_shiftBrc_mul_shiftBrc (a v : Kˣ) {n s : ℕ} (h : s ≤ n) :
    ∏ j ∈ range s, shiftBrc a v ((n : ℤ) + j) * shiftBrc a v ((j : ℤ) - 1) =
      (v : K) ^ (s * (n - s)) * ((a ^ (2 * s) * v ^ (2 * (s ^ 2 - s)) : Kˣ) : K) *
        Ring.qPochhammer ((a ^ (-2 : ℤ) * v ^ 2 : Kˣ) : K) ((v ^ (-2 : ℤ) : Kˣ) : K) s *
        Ring.qPochhammer ((a ^ (-2 : ℤ) * v ^ (-2 * n : ℤ) : Kˣ) : K)
          ((v ^ (-2 : ℤ) : Kˣ) : K) s := by
  have h1 : ∀ s : ℕ, ∏ j ∈ range s, v ^ ((n : ℤ) + 2 * j - 1) = v ^ ((s : ℤ) * (n + s - 2)) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [prod_range_succ, ih, ← zpow_add]
      congr 1
      push_cast
      ring
  have h2 : v ^ (s * (n - s)) * (a ^ (2 * s) * v ^ (2 * (s ^ 2 - s))) =
      ∏ j ∈ range s, a ^ 2 * v ^ ((n : ℤ) + 2 * j - 1) := by
    rw [prod_mul_distrib, h1, prod_const, card_range, ← pow_mul, mul_left_comm, ← pow_add,
      ← zpow_natCast v (s * (n - s) + _)]
    congr 2
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h,
      Nat.cast_sub (Nat.le_self_pow two_ne_zero s)]
    push_cast
    ring
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, h2, Units.coe_prod, Ring.qPochhammer,
    Ring.qPochhammer, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [shiftBrc_eq, shiftBrc_eq]
  have ha := a.ne_zero
  have hv := v.ne_zero
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, zpow_neg,
    zpow_add₀ hv, zpow_sub₀ hv, zpow_natCast, zpow_one, zpow_mul, Units.val_inv_eq_inv_val,
    inv_pow]
  field_simp
  ring

/-- **The invariants of the figure-eight knot.**  In a field, for every `a` and every `v` that is
not a root of unity, the sum of the proofs is the official reduced invariant times the invariant of
the unknot. -/
theorem figureEightSeq_eq (a : Kˣ) {v : Kˣ} (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1) (n : ℕ) :
    figureEightSeq a v n = unknotValue a v n * figureEightValue a v n := by
  rw [figureEightSeq, figureEightValue, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hs' : s ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hs)
  have hf : ∀ m : ℕ, qFact v (m : ℤ) ≠ 0 := fun m => by
    simpa using qFact_ne_zero v hv one_ne_zero (Nat.cast_nonneg m)
  have hu : unknotValue a v n = shiftProd a v n / qFact v n := by
    rw [unknotValue, prod_div_distrib, shiftProd_natCast, qFact_natCast_eq_prod]
  rw [figureEightTerm, ← Nat.cast_sub hs', shiftProd_natCast_add,
    qFactInv_of_nonneg v (Nat.cast_nonneg s), qFactInv_of_nonneg v (Nat.cast_nonneg _), hu]
  have h1 := prod_shiftBrc_mul_shiftBrc a v hs'
  have h2 := qFact_eq_qBinomial_mul v hs'
  rw [prod_mul_distrib] at h1
  have h3 : shiftProd (a * v ^ (-1 : ℤ)) v s = ∏ j ∈ range s, shiftBrc a v ((j : ℤ) - 1) := by
    rw [shiftProd_natCast]
    exact prod_congr rfl fun j _ => by rw [shiftBrc_mul_zpow, neg_add_eq_sub]
  have := hf s
  have := hf (n - s)
  have := hf n
  have hv0 : (v : K) ^ (s * (n - s)) ≠ 0 := pow_ne_zero _ v.ne_zero
  rw [h3]
  rw [inv_mul_eq_div, div_mul_eq_mul_div, eq_div_iff hv0] at h2
  field_simp
  linear_combination shiftProd a v n * qFact v n * h1 +
    shiftProd a v n * ((a ^ (2 * s) * v ^ (2 * (s ^ 2 - s)) : Kˣ) : K) *
      Ring.qPochhammer ((a ^ (-2 : ℤ) * v ^ 2 : Kˣ) : K) ((v ^ (-2 : ℤ) : Kˣ) : K) s *
      Ring.qPochhammer ((a ^ (-2 : ℤ) * v ^ (-2 * n : ℤ) : Kˣ) : K)
        ((v ^ (-2 : ℤ) : Kˣ) : K) s * h2

end Published2.Links.SymmetricHomfly
