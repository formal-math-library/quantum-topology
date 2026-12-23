/-
The quantum integers in the coefficients of the seminormal form.
-/
import Canon.Lemmas.Hecke.Seminormal.Module
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic

/-!
# The coefficients of the seminormal form as quotients of quantum integers

The coefficients of the seminormal form of the Hecke algebra, which the library writes in the
eigenvalues of the Jucys–Murphy elements, are `q ^ d / [d]` and `[d + 1] / [d]`.
-/

namespace Published3.Hecke

open HeckeAlgebraB

variable {k : Type*} [Field k]

/-- The two forms of the quantum integers agree. -/
theorem qInt_eq (q : kˣ) (d : ℤ) : qInt q d = Seminormal.qInt (q : k) d := by
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · rw [Seminormal.qInt_natCast, qInt, Int.toNat_natCast, Int.toNat_neg_natCast, Finset.range_zero,
      Finset.sum_empty, sub_zero]
    simp only [Units.val_pow_eq_pow_val]
  · rw [Seminormal.qInt_neg q.ne_zero, Seminormal.qInt_natCast, qInt, neg_neg, Int.toNat_natCast,
      Int.toNat_neg_natCast, Finset.range_zero, Finset.sum_empty, zero_sub, Finset.mul_sum,
      ← Finset.sum_range_reflect]
    refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
    rw [Finset.mem_range] at hj
    rw [← zpow_natCast, ← zpow_add₀ q.ne_zero, Units.val_zpow_eq_zpow_val]
    exact congrArg _ (by omega)

/-- A unit is a generic parameter when the positive quantum integers do not vanish. -/
theorem isGeneric {q : kˣ} (hq : ∀ m : ℕ, qInt q (m + 1) ≠ 0) : Seminormal.IsGeneric (q : k) := by
  have h (m : ℕ) (hm : m ≠ 0) : Seminormal.qInt (q : k) m ≠ 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    simpa only [qInt_eq, Nat.cast_succ] using hq m
  refine ⟨q.ne_zero, fun d hd => ?_⟩
  obtain ⟨m, rfl | rfl⟩ := d.eq_nat_or_neg
  · exact h m (by omega)
  · rw [Seminormal.qInt_neg q.ne_zero]
    exact neg_ne_zero.2 (mul_ne_zero (zpow_ne_zero _ q.ne_zero) (h m (by omega)))

/-- In characteristic zero the parameter 1 is generic. -/
theorem qInt_one_ne_zero [CharZero k] (m : ℕ) : qInt (1 : kˣ) (m + 1) ≠ 0 := by
  rw [qInt, show ((m : ℤ) + 1).toNat = m + 1 by omega, show (-((m : ℤ) + 1)).toNat = 0 by omega]
  simpa using Nat.cast_add_one_ne_zero (R := k) m

/-- The quantum factorials at the inverse parameter do not vanish either. -/
theorem qFactorial_inv_ne_zero {q : kˣ} (hq : ∀ m : ℕ, qInt q (m + 1) ≠ 0) (n : ℕ) :
    qFactorial q⁻¹ n ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun m _ h => hq m ?_
  have key : qInt q (m + 1) = (q : k) ^ m * qInt q⁻¹ (m + 1) := by
    rw [qInt, qInt, show ((m : ℤ) + 1).toNat = m + 1 by omega,
      show (-((m : ℤ) + 1)).toNat = 0 by omega, Finset.sum_range_zero, Finset.sum_range_zero,
      sub_zero, sub_zero, Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, ← pow_sub _ (Nat.le_of_lt_succ hj)]
    rfl
  rw [key, h, mul_zero]

variable (q : kˣ) {a b : ℕ × ℕ}

/-- The diagonal coefficient. -/
theorem wA_eq : Seminormal.wA (q : k) (Seminormal.wt q) a b =
    ((q ^ (Seminormal.content b - Seminormal.content a) : kˣ) : k) /
      qInt q (Seminormal.content b - Seminormal.content a) := by
  have h := Seminormal.qInt_sub_qInt q.ne_zero (Seminormal.content b + 1) (Seminormal.content b)
  rw [Seminormal.qInt_add_one q.ne_zero, add_sub_cancel_left, Seminormal.qInt_one q.ne_zero,
    mul_one] at h
  rw [Seminormal.wA, Seminormal.wt, Seminormal.wt, Seminormal.qInt_sub_qInt q.ne_zero, qInt_eq,
    sub_one_mul, ← add_sub_assoc, h, Units.val_zpow_eq_zpow_val, zpow_sub₀ q.ne_zero, div_div]

/-- The other coefficient. -/
theorem wB_eq (h : qInt q (Seminormal.content b - Seminormal.content a) ≠ 0) :
    Seminormal.wB (q : k) (Seminormal.wt q) a b =
      qInt q (Seminormal.content b - Seminormal.content a + 1) /
        qInt q (Seminormal.content b - Seminormal.content a) := by
  rw [Seminormal.wB, wA_eq, ← div_self h, ← add_div]
  refine congrArg (· / _) ?_
  have h' := Seminormal.qInt_sub_qInt q.ne_zero (Seminormal.content b - Seminormal.content a + 1)
    (Seminormal.content b - Seminormal.content a)
  rw [add_sub_cancel_left, Seminormal.qInt_one q.ne_zero, mul_one] at h'
  rw [qInt_eq, qInt_eq, Units.val_zpow_eq_zpow_val, ← h', add_sub_cancel]

end Published3.Hecke
