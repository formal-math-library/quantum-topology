import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.Galois
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The bounds of the classical groups at the root of unity `exp (π i / ℓ)`

A number `r` satisfies the relation of one bound only.  At `q = exp (π i / ℓ)` the powers
`q ^ (m - 1)` and `-q ^ (2 k + 1)`, which belong to `O(m)` and to `Sp(2 k)`, satisfy the relation of
this group and their negated inverses that of another one.

* `TubaWenzl.bound_unique`: the bound is unique.
* `TubaWenzl.loop_ne_zero_of_pow`: the value of a loop is not zero.
* `TubaWenzl.bounds_orthogonal`, `TubaWenzl.bounds_symplectic`: the two bounds.
-/

namespace TubaWenzl

/-- A number satisfies the relation of one group only. -/
theorem bound_unique {o p : Bool} {l N M : ℕ} {q r : ℂ} (hl : IsPrimitiveRoot (q ^ 2) l)
    (h : Bound o l N q r) (h' : Bound p l M q r) : o = p ∧ N = M := by
  obtain ⟨he, hel, hr, -⟩ := h.eq_pow
  obtain ⟨hf, hfl, hr', -⟩ := h'.eq_pow
  have hsq : ∀ {e : ℕ}, r = q ^ e ∨ r = -q ^ e → (q ^ 2) ^ e = r ^ 2 := by
    rintro e (rfl | rfl) <;> ring
  have hef : exponent o N = exponent p M :=
    hl.pow_inj hel hfl ((hsq hr).trans (hsq hr').symm)
  have hq : q ≠ 0 := fun hq => by
    have h1 := hl.pow_eq_one
    rw [hq, zero_pow two_ne_zero, zero_pow (by omega)] at h1
    exact zero_ne_one h1
  have key : ∀ {N M : ℕ}, OrthogonalBound l N q r → SymplecticBound l M q r →
      N - 1 = 2 * M + 1 → False := by
    rintro N M ⟨hN, -, h1 | ⟨⟨j, hj⟩, -⟩⟩ ⟨-, h2⟩ h3
    · rw [h3] at h1
      exact (pow_ne_zero (2 * M + 1) hq) (self_eq_neg.1 (h1.symm.trans h2))
    · omega
  cases o <;> cases p
  · exact ⟨rfl, by simp only [exponent] at hef; omega⟩
  · exact (key h' h hef.symm).elim
  · exact (key h h' hef).elim
  · refine ⟨rfl, ?_⟩
    have h1 : 1 < N := h.1
    have h2 : 1 < M := h'.1
    simp only [exponent] at hef
    omega

/-- The value of a loop is not zero when `r` is, up to sign, a power of `q` with an exponent between
`1` and the order of `q ^ 2` less one. -/
theorem loop_ne_zero_of_pow {l n : ℕ} {q r : ℂ} (hl : IsPrimitiveRoot (q ^ 2) l)
    (hr : r = q ^ n ∨ r = -q ^ n) (h1 : 1 < n) (h2 : n + 1 < l) :
    (r - r⁻¹) / (q - q⁻¹) + 1 ≠ 0 := by
  have hq : q ≠ 0 := fun hq => by
    have h1 := hl.pow_eq_one
    rw [hq, zero_pow two_ne_zero, zero_pow (by omega)] at h1
    exact zero_ne_one h1
  have hsq : r ^ 2 = (q ^ 2) ^ n := by rcases hr with rfl | rfl <;> ring
  have hr0 : r ≠ 0 := by rcases hr with rfl | rfl <;> simp [hq]
  have hqq : q - q⁻¹ ≠ 0 := fun h => hl.ne_one (by omega) (by
    rw [sub_eq_zero] at h
    rw [sq]
    nth_rw 2 [h]
    exact mul_inv_cancel₀ hq)
  intro h
  have h3 : (r + q) * (r * q - 1) = 0 := by
    have h4 := (div_eq_iff hqq).1 (eq_neg_of_add_eq_zero_left h)
    field_simp at h4
    linear_combination h4
  rcases mul_eq_zero.1 h3 with h3 | h3
  · refine hl.pow_ne_one_of_pos_of_lt (l := n - 1) (by omega) (by omega) ?_
    have h4 : (q ^ 2) ^ (n - 1) * q ^ 2 = 1 * q ^ 2 := by
      rw [← pow_succ, Nat.sub_add_cancel h1.le, ← hsq, eq_neg_of_add_eq_zero_left h3]
      ring
    exact mul_right_cancel₀ (pow_ne_zero 2 hq) h4
  · refine hl.pow_ne_one_of_pos_of_lt (l := n + 1) (by omega) h2 ?_
    rw [pow_succ, ← hsq, ← mul_pow, sub_eq_zero.1 h3, one_pow]

variable {ℓ : ℕ} {q : ℂ}

/-- The root of unity `exp (π i / ℓ)`: its square has order `ℓ`, and its `ℓ`-th power is `-1`. -/
theorem isPrimitiveRoot_sq_and_pow_eq (hℓ : ℓ ≠ 0)
    (hq : q = Complex.exp (Real.pi * Complex.I / ℓ)) : IsPrimitiveRoot (q ^ 2) ℓ ∧ q ^ ℓ = -1 := by
  have h0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hℓ
  constructor
  · have h := Complex.isPrimitiveRoot_exp ℓ hℓ
    rwa [hq, ← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Real.pi * Complex.I / ℓ) =
      2 * Real.pi * Complex.I / ℓ by push_cast; ring]
  · rw [hq, ← Complex.exp_nat_mul, mul_div_cancel₀ _ h0, Complex.exp_pi_mul_I]

/-- The bounds of `O(m)` at `exp (π i / ℓ)`: `m` for the first two columns, `ℓ + 2 - m` for the
first two rows. -/
theorem bounds_orthogonal {m : ℕ} (hm : 3 ≤ m) (hl : m < ℓ)
    (hq : q = Complex.exp (Real.pi * Complex.I / ℓ)) :
    IsPrimitiveRoot (q ^ 2) ℓ ∧
      (q ^ (m - 1) - (q ^ (m - 1))⁻¹) / (q - q⁻¹) + 1 ≠ 0 ∧
      Bound true ℓ m q (q ^ (m - 1)) ∧ Bound true ℓ (ℓ + 2 - m) q (-(q ^ (m - 1))⁻¹) := by
  obtain ⟨h1, h2⟩ := isPrimitiveRoot_sq_and_pow_eq (by omega) hq
  refine ⟨h1, loop_ne_zero_of_pow h1 (Or.inl rfl) (by omega) (by omega),
    ⟨by omega, by omega, Or.inl rfl⟩, ⟨by omega, by omega, Or.inl ?_⟩⟩
  rw [neg_eq_iff_eq_neg]
  apply inv_eq_of_mul_eq_one_right
  rw [mul_neg, ← pow_add, show m - 1 + (ℓ + 2 - m - 1) = ℓ by omega, h2, neg_neg]

/-- The bounds of `Sp(2 k)` at `exp (π i / ℓ)`: `k` for the first column, `ℓ / 2 - k - 1` for the
first row if `ℓ` is even, and `ℓ - 2 k` for the first two rows if `ℓ` is odd. -/
theorem bounds_symplectic {k : ℕ} (hk : 1 ≤ k) (hl : 2 * k + 2 < ℓ)
    (hq : q = Complex.exp (Real.pi * Complex.I / ℓ)) :
    IsPrimitiveRoot (q ^ 2) ℓ ∧
      (-q ^ (2 * k + 1) - (-q ^ (2 * k + 1))⁻¹) / (q - q⁻¹) + 1 ≠ 0 ∧
      Bound false ℓ k q (-q ^ (2 * k + 1)) ∧
      (Even ℓ → Bound false ℓ (ℓ / 2 - k - 1) q (-(-q ^ (2 * k + 1))⁻¹)) ∧
      (Odd ℓ → Bound true ℓ (ℓ - 2 * k) q (-(-q ^ (2 * k + 1))⁻¹)) := by
  obtain ⟨h1, h2⟩ := isPrimitiveRoot_sq_and_pow_eq (by omega) hq
  have h3 : -(-q ^ (2 * k + 1))⁻¹ = -q ^ (ℓ - 2 * k - 1) := by
    rw [neg_inj]
    apply inv_eq_of_mul_eq_one_right
    rw [neg_mul, ← pow_add, show 2 * k + 1 + (ℓ - 2 * k - 1) = ℓ by omega, h2, neg_neg]
  refine ⟨h1, loop_ne_zero_of_pow h1 (Or.inr rfl) (by omega) (by omega), ⟨by omega, rfl⟩, ?_, ?_⟩
  · rintro ⟨j, rfl⟩
    exact ⟨by omega, by rw [h3, show j + j - 2 * k - 1 = 2 * ((j + j) / 2 - k - 1) + 1 by omega]⟩
  · rintro ⟨j, rfl⟩
    exact ⟨by omega, by omega, Or.inr ⟨⟨j - k, by omega⟩, h3⟩⟩

end TubaWenzl
