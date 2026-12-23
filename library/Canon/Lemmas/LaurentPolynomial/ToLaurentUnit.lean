/-
Polynomials with integer coefficients that are associated as Laurent polynomials.
-/
import Canon.Lemmas.LaurentPolynomial.Units

/-!
# Polynomials associated in `ℤ[t, t⁻¹]`

The units of the ring of Laurent polynomials with integer coefficients are the monomials
`± t ^ m`.  So a polynomial `p` is associated in that ring to a polynomial `q` with non-zero
constant term exactly when `p = ± X ^ n * q` for a natural number `n`
(`LaurentPolynomial.associated_toLaurent_iff`), and it is a unit exactly when it is `± X ^ n`
(`LaurentPolynomial.isUnit_toLaurent_int_iff`).
-/

open Polynomial

namespace LaurentPolynomial

/-- If the Laurent polynomial of `p` is `t ^ m` times that of a polynomial `q` with non-zero
constant term, then `m` is a natural number `n` and `p = X ^ n * q`. -/
theorem eq_X_pow_mul_of_toLaurent_eq {p q : ℤ[X]} {m : ℤ} (hq : q.eval 0 ≠ 0)
    (h : toLaurent p = T m * toLaurent q) : ∃ n : ℕ, p = X ^ n * q := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · refine ⟨n, toLaurent_injective ?_⟩
    rw [h, map_mul, toLaurent_X_pow]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨0, toLaurent_injective ?_⟩
      rw [h, pow_zero, one_mul]
      simp
    · exfalso
      -- `X ^ n * p = q` is impossible at `0`
      have h1 : toLaurent (X ^ n * p) = toLaurent q := by
        rw [map_mul, h, toLaurent_X_pow, ← mul_assoc, ← T_add, add_neg_cancel, T_zero, one_mul]
      have h2 := congrArg (Polynomial.eval 0) (toLaurent_injective h1)
      rw [eval_mul, eval_pow, eval_X, zero_pow hn.ne', zero_mul] at h2
      exact hq h2.symm

/-- For a polynomial `q` with non-zero constant term, a polynomial `p` with integer coefficients
is associated to `q` in `ℤ[t, t⁻¹]` exactly when `p = X ^ n * q` or `p = -(X ^ n * q)` for a
natural number `n`. -/
theorem associated_toLaurent_iff {p q : ℤ[X]} (hq : q.eval 0 ≠ 0) :
    Associated (toLaurent p) (toLaurent q) ↔ ∃ n : ℕ, p = X ^ n * q ∨ p = -(X ^ n * q) := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := h.symm
    obtain ⟨m, hm | hm⟩ := int_isUnit_iff.1 u.isUnit
    · obtain ⟨n, hn⟩ := eq_X_pow_mul_of_toLaurent_eq hq (hu.symm.trans (by rw [hm, mul_comm]))
      exact ⟨n, Or.inl hn⟩
    · have h1 : toLaurent (-p) = T m * toLaurent q := by
        rw [map_neg, ← hu, hm]
        ring
      obtain ⟨n, hn⟩ := eq_X_pow_mul_of_toLaurent_eq hq h1
      exact ⟨n, Or.inr (by rw [← hn, neg_neg])⟩
  · rintro ⟨n, rfl | rfl⟩
    · refine Associated.symm ⟨(isUnit_T n).unit, ?_⟩
      rw [IsUnit.unit_spec, map_mul, toLaurent_X_pow, mul_comm]
    · refine Associated.symm ⟨-(isUnit_T (R := ℤ) n).unit, ?_⟩
      rw [Units.val_neg, IsUnit.unit_spec, map_neg, map_mul, toLaurent_X_pow]
      ring

/-- A polynomial with integer coefficients is a unit of `ℤ[t, t⁻¹]` exactly when it is `X ^ n`
or `-X ^ n`. -/
theorem isUnit_toLaurent_int_iff (p : ℤ[X]) :
    IsUnit (toLaurent p) ↔ ∃ n : ℕ, p = X ^ n ∨ p = -X ^ n := by
  have h := associated_toLaurent_iff (p := p) (q := 1) (by simp)
  rw [map_one, associated_one_iff_isUnit] at h
  simpa using h

end LaurentPolynomial
