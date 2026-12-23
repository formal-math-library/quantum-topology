/-
The parameters of the braidings of the fusion categories with both bounds at least three.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Fusion

/-!
# The parameters of a fusion triple

* `TubaWenzl.IsRegularTriple`: what is used of a fusion triple with both bounds at least `3`.
* `TubaWenzl.IsFusionTriple.isRegularTriple`: such a triple has these properties.
* `TubaWenzl.IsRegularTriple.transpose`: they pass to the transposed parameters.
-/

namespace TubaWenzl

/-- The order of `q ^ 2` is `l`, and `r` is up to sign the power `q ^ n` with `2 ≤ n ≤ l - 2`, where
for the exponents `3` and `5` of `r` or of its inverse one of the two signs does not occur. -/
structure IsRegularTriple (l n : ℕ) (q r γ : ℂ) : Prop where
  /-- The order of `q ^ 2` is `l`. -/
  isPrimitiveRoot : IsPrimitiveRoot (q ^ 2) l
  /-- The exponent of `r` is at least `2`. -/
  two_le : 2 ≤ n
  /-- So is the exponent of the inverse of `r`. -/
  add_two_le : n + 2 ≤ l
  /-- Up to sign `r` is the power `q ^ n`. -/
  sq_eq : r ^ 2 = (q ^ 2) ^ n
  /-- The common factor of the eigenvalues is a fourth root of unity. -/
  gamma_pow : γ ^ 4 = 1
  /-- For the exponent `3` of `r` the sign is positive. -/
  ne_neg_pow_three : r ≠ -q ^ 3
  /-- For the exponent `5` of `r` the sign is positive. -/
  ne_neg_pow_five : r ≠ -q ^ 5
  /-- For the exponent `3` of the inverse of `r` the sign is negative. -/
  mul_pow_three_ne : r * q ^ 3 ≠ 1
  /-- For the exponent `5` of the inverse of `r` the sign is negative. -/
  mul_pow_five_ne : r * q ^ 5 ≠ 1

variable {o o' : Bool} {N M l n : ℕ} {q r γ : ℂ}

/-- The exponent of a bound that is at least `3` is at least `2`. -/
theorem two_le_exponent (hN : 3 ≤ N) : 2 ≤ exponent o N := by
  cases o <;> simp only [exponent] <;> omega

/-- In a relation with a bound that is at least `3`, and with at least four powers of `q ^ 2`, the
parameter `r` is neither `-q ^ 3` nor `-q ^ 5`. -/
theorem Bound.ne_neg_pow (hN : 3 ≤ N) (hl : IsPrimitiveRoot (q ^ 2) l) (hl4 : 4 ≤ l)
    (h : Bound o l N q r) {k : ℕ} (hk : k = 3 ∨ k = 5) : r ≠ -q ^ k := by
  intro hr
  have hq : q ≠ 0 := ne_zero_pow two_ne_zero (hl.ne_zero (by omega))
  have h2 := two_le_exponent (o := o) hN
  obtain ⟨-, hlt, he, -⟩ := h.eq_pow
  have hsq : (q ^ 2) ^ exponent o N = (q ^ 2) ^ k := by
    rw [← pow_mul, ← pow_mul, mul_comm, mul_comm 2, pow_mul, pow_mul]
    rcases he with he | he
    · rw [← he, hr, neg_sq]
    · rw [← neg_sq, ← he, hr, neg_sq]
  have hmod : exponent o N = k := by
    rcases lt_or_ge k l with hkl | hkl
    · exact hl.pow_inj hlt hkl hsq
    · have h3 : exponent o N = k - l := hl.pow_inj hlt (by omega) (by
        rw [hsq, ← Nat.sub_add_cancel hkl, pow_add, hl.pow_eq_one, mul_one, Nat.add_sub_cancel])
      omega
  cases o
  · simp only [exponent] at hmod
    omega
  · obtain ⟨-, -, h3 | ⟨h3, -⟩⟩ := h
    · simp only [exponent] at hmod
      rw [hmod, hr] at h3
      exact pow_ne_zero k hq (self_eq_neg.1 h3.symm)
    · simp only [exponent] at hmod
      obtain ⟨j, rfl⟩ := h3
      omega

/-- A fusion triple with both bounds at least `3` is regular. -/
theorem IsFusionTriple.isRegularTriple (hN : 3 ≤ N) (hM : 3 ≤ M)
    (h : IsFusionTriple (labelSet o o' N M) q r γ) :
    IsRegularTriple (exponent o N + exponent o' M) (exponent o N) q r γ := by
  obtain ⟨hγ, -, -, -, -, hp⟩ := h
  have hp' : IsFusionParameter (labelSet o o' N M) q r :=
    hp.elim id fun h => by simpa only [neg_neg] using isFusionParameter_neg_neg h
  obtain ⟨l, hl, hb, hb'⟩ := exists_bounds_of_isFusionParameter hN hM hp'
  obtain rfl := order_eq_exponent_add hl hb hb'
  have h2 := two_le_exponent (o := o) hN
  have h2' := two_le_exponent (o := o') hM
  have hinv : ∀ {k : ℕ}, k = 3 ∨ k = 5 → r * q ^ k ≠ 1 := fun {k} hk e =>
    hb'.ne_neg_pow hM hl (by omega) hk (by rw [inv_eq_of_mul_eq_one_right e])
  refine ⟨hl, h2, by omega, ?_, ?_, hb.ne_neg_pow hN hl (by omega) (.inl rfl),
    hb.ne_neg_pow hN hl (by omega) (.inr rfl), hinv (.inl rfl), hinv (.inr rfl)⟩
  · rw [← pow_mul, mul_comm, pow_mul]
    rcases hb.eq_pow.2.2.1 with e | e <;> rw [e]
    rw [neg_sq]
  · rcases hγ with rfl | rfl
    · exact one_pow 4
    · exact Complex.I_pow_four

/-- The three numbers of a regular triple are not zero. -/
theorem IsRegularTriple.ne_zero (h : IsRegularTriple l n q r γ) : q ≠ 0 ∧ r ≠ 0 ∧ γ ≠ 0 := by
  have h2 := h.add_two_le
  have hq := h.isPrimitiveRoot.ne_zero (by omega)
  exact ⟨ne_zero_pow two_ne_zero hq, ne_zero_pow two_ne_zero (h.sq_eq ▸ pow_ne_zero n hq),
    ne_zero_pow four_ne_zero (h.gamma_pow ▸ one_ne_zero)⟩

/-- The transposed parameters are regular. -/
theorem IsRegularTriple.transpose (h : IsRegularTriple l n q r γ) :
    IsRegularTriple l (l - n) (-q⁻¹) r γ := by
  have h2 := h.two_le
  have h2' := h.add_two_le
  have hq := h.ne_zero.1
  have e : (-q⁻¹) ^ 2 = (q ^ 2)⁻¹ := by rw [neg_sq, inv_pow]
  have hodd : ∀ k : ℕ, Odd k → -(-q⁻¹) ^ k = (q ^ k)⁻¹ := fun k hk => by
    rw [hk.neg_pow, neg_neg, inv_pow]
  refine ⟨e ▸ h.isPrimitiveRoot.inv, by omega, by omega, ?_, h.gamma_pow, fun hr => ?_,
    fun hr => ?_, fun hr => ?_, fun hr => ?_⟩
  · rw [e, h.sq_eq, inv_pow]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_add, Nat.add_sub_cancel' (by omega), h.isPrimitiveRoot.pow_eq_one]
  · exact h.mul_pow_three_ne (by
      rw [hr, hodd 3 (by decide), inv_mul_cancel₀ (pow_ne_zero 3 hq)])
  · exact h.mul_pow_five_ne (by
      rw [hr, hodd 5 (by decide), inv_mul_cancel₀ (pow_ne_zero 5 hq)])
  · refine h.ne_neg_pow_three ?_
    rw [← neg_neg ((-q⁻¹) ^ 3), hodd 3 (by decide), mul_neg, neg_eq_iff_eq_neg,
      mul_inv_eq_iff_eq_mul₀ (pow_ne_zero 3 hq), neg_one_mul] at hr
    exact hr
  · refine h.ne_neg_pow_five ?_
    rw [← neg_neg ((-q⁻¹) ^ 5), hodd 5 (by decide), mul_neg, neg_eq_iff_eq_neg,
      mul_inv_eq_iff_eq_mul₀ (pow_ne_zero 5 hq), neg_one_mul] at hr
    exact hr

end TubaWenzl
