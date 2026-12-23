/-
The value of a circle at the points of the generic parameters is a quantum integer.
-/
import Canon.Lemmas.Homfly.SkeinCategory.GenericPoint
import Canon.QuantumGroup.QNumber

/-!
# The value of a circle at `(e, M)`

The specialisation of the generic parameters of the framed HOMFLY-PT skein at `(e, M)` sends the
value of a circle to the quantum integer `[M]` at the parameter `s = T ^ (e * M)`, a unit of the
Laurent polynomials.

## Main results

* `Published2.Links.Homfly.circleAt_eq`: the value of a circle is the quantum integer.
-/

noncomputable section

namespace Published2.Links.Homfly

/-- The monomial `T ^ n`, a unit of the Laurent polynomials. -/
def monomialUnit (n : ℤ) : (LaurentPolynomial ℂ)ˣ :=
  (LaurentPolynomial.isUnit_T n).unit

/-- The powers of a monomial. -/
theorem monomialUnit_zpow (n k : ℤ) :
    ((monomialUnit n ^ k : (LaurentPolynomial ℂ)ˣ) : LaurentPolynomial ℂ) =
      LaurentPolynomial.T (n * k) := by
  have h : ∀ m : ℕ, ((monomialUnit n ^ m : (LaurentPolynomial ℂ)ˣ) : LaurentPolynomial ℂ) =
      LaurentPolynomial.T (n * m) := fun m => by
    rw [Units.val_pow_eq_pow_val, monomialUnit, IsUnit.unit_spec, LaurentPolynomial.T_pow,
      mul_comm]
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, h]
  · rw [zpow_neg, zpow_natCast, Units.inv_eq_of_mul_eq_one_right]
    rw [h, ← LaurentPolynomial.T_add, ← mul_add, add_neg_cancel, mul_zero, LaurentPolynomial.T_zero]

/-- **The value of a circle is a quantum integer.**  For every integer `e` and every natural number
`M` the value of a circle at `(e, M)` is the balanced quantum integer of `M` at the parameter
`T ^ (e * M)`. -/
theorem circleAt_eq (e : ℤ) (M : ℕ) :
    _root_.Homfly.Generic.circleAt e M = QuantumGroup.qInt (monomialUnit (e * M)) M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [_root_.Homfly.Generic.circleAt, QuantumGroup.qInt]
  · rw [QuantumGroup.qInt, Int.sign_eq_one_of_pos (by exact_mod_cast hM), Int.cast_one, one_mul,
      Int.natAbs_natCast]
    exact Finset.sum_congr rfl fun i _ => (monomialUnit_zpow _ _).symm

end Published2.Links.Homfly
