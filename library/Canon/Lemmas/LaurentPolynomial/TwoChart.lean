/-
The Čech complex of the two charts of the projective line.
-/
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Cohomology of `O(-1)` and of `O` on the projective line

Over a ring `R` let the projective line be glued from `Spec R[X]` and a second copy by `X ↦ T⁻¹`.
The Čech differential of `O(m)` sends sections `p`, `q` on the two charts to `p(T) - T ^ m q(T⁻¹)`.
It is onto for `m ≥ -1`; for `m = -1` it is also injective, and for `m = 0` its kernel consists of
the constants.  These are the pushforwards along the lines of a projective line bundle that occur
in the invariance proof of Cautis and Kamnitzer.

## Main results

* `LaurentPolynomial.exists_twoChart_eq`: surjectivity for `m ≥ -1`.
* `LaurentPolynomial.exists_twoChart_eq_of_coeff`: for `m = -2` the image is cut out by the
  coefficient at `T⁻¹`.
* `LaurentPolynomial.twoChart_eq_zero_iff_of_neg`: no sections for `m < 0`.
* `LaurentPolynomial.twoChart_eq_zero_iff`: the constants for `m = 0`.
-/

namespace LaurentPolynomial

open Polynomial hiding C

variable {R : Type*} [CommRing R] {m : ℤ} {p q : R[X]}

/-- The coefficients of a polynomial at exponents that are negative vanish. -/
theorem coeff_toLaurent_of_neg (p : R[X]) {k : ℤ} (hk : k < 0) : (toLaurent p).coeff k = 0 := by
  rw [coeff_toLaurent, Finsupp.mapDomain_of_notMem_range]
  rintro ⟨n, rfl⟩
  exact (Int.natCast_nonneg n).not_gt hk

/-- The coefficients of a polynomial among the Laurent polynomials. -/
theorem coeff_toLaurent_natCast (p : R[X]) (n : ℕ) :
    (toLaurent p).coeff (n : ℤ) = p.coeff n := by
  rw [coeff_toLaurent]
  exact Finsupp.mapDomain_apply Nat.castEmbedding.injective _ n

/-- The coefficients of a section on the second chart. -/
theorem coeff_T_mul_invert (m k : ℤ) (q : R[X]) :
    (T m * invert (toLaurent q)).coeff k = (toLaurent q).coeff (m - k) := by
  rw [show k = m + (k - m) by omega, T, AddMonoidAlgebra.coeff_single_mul_add, one_mul,
    invert_apply]
  congr 1
  omega

/-- The differential is onto for `m ≥ -1`. -/
theorem exists_twoChart_eq (hm : -1 ≤ m) (f : R[T;T⁻¹]) :
    ∃ p q : R[X], toLaurent p - T m * invert (toLaurent q) = f := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨p, q, rfl⟩ := hf
    obtain ⟨p', q', rfl⟩ := hg
    exact ⟨p + p', q + q', by rw [map_add, map_add, map_add, mul_add, add_sub_add_comm]⟩
  | C_mul_T n r =>
    rcases le_or_gt 0 n with hn | hn
    · refine ⟨Polynomial.C r * X ^ n.toNat, 0, ?_⟩
      rw [map_zero, map_zero, mul_zero, sub_zero, toLaurent_C_mul_X_pow, Int.toNat_of_nonneg hn]
    · refine ⟨0, -(Polynomial.C r * X ^ (m - n).toNat), ?_⟩
      rw [map_zero, map_neg, map_neg, mul_neg, sub_neg_eq_add, zero_add, toLaurent_C_mul_X_pow,
        map_mul, invert_C, invert_T, Int.toNat_of_nonneg (by omega), mul_left_comm, ← T_add]
      congr 2
      omega

/-- For `m = -2` everything without a term in `T⁻¹` is hit: that term spans the cokernel. -/
theorem exists_twoChart_eq_of_coeff (f : R[T;T⁻¹]) (hf : f.coeff (-1) = 0) :
    ∃ p q : R[X], toLaurent p - T (-2) * invert (toLaurent q) = f := by
  suffices ∃ p q : R[X],
      toLaurent p - T (-2) * invert (toLaurent q) = f - C (f.coeff (-1)) * T (-1) by
    simpa [hf] using this
  clear hf
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨p, q, hpq⟩ := hf
    obtain ⟨p', q', hpq'⟩ := hg
    refine ⟨p + p', q + q', ?_⟩
    rw [map_add, map_add, map_add, mul_add, add_sub_add_comm, hpq, hpq', AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, map_add, add_mul]
    ring
  | C_mul_T n r =>
    have hc : (C r * T n : R[T;T⁻¹]).coeff (-1) = if n = -1 then r else 0 := by
      rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [hc]
    rcases eq_or_ne n (-1) with rfl | hn
    · exact ⟨0, 0, by simp⟩
    rw [if_neg hn, map_zero, zero_mul, sub_zero]
    rcases le_or_gt 0 n with hn' | hn'
    · refine ⟨Polynomial.C r * X ^ n.toNat, 0, ?_⟩
      rw [map_zero, map_zero, mul_zero, sub_zero, toLaurent_C_mul_X_pow, Int.toNat_of_nonneg hn']
    · refine ⟨0, -(Polynomial.C r * X ^ (-2 - n).toNat), ?_⟩
      rw [map_zero, map_neg, map_neg, mul_neg, sub_neg_eq_add, zero_add, toLaurent_C_mul_X_pow,
        map_mul, invert_C, invert_T, Int.toNat_of_nonneg (by omega), mul_left_comm, ← T_add]
      congr 2
      omega

/-- For `m < 0` there are no sections. -/
theorem twoChart_eq_zero_iff_of_neg (hm : m < 0) :
    toLaurent p - T m * invert (toLaurent q) = 0 ↔ p = 0 ∧ q = 0 := by
  refine ⟨fun h => ?_, fun ⟨hp, hq⟩ => by simp [hp, hq]⟩
  have h' : ∀ k, (toLaurent p).coeff k = (toLaurent q).coeff (m - k) := fun k => by
    rw [sub_eq_zero.1 h, coeff_T_mul_invert]
  refine ⟨Polynomial.ext fun n => ?_, Polynomial.ext fun n => ?_⟩
  · rw [← coeff_toLaurent_natCast, h', coeff_toLaurent_of_neg _ (by omega), Polynomial.coeff_zero]
  · rw [← coeff_toLaurent_natCast, show (n : ℤ) = m - (m - n) by omega, ← h',
      coeff_toLaurent_of_neg _ (by omega), Polynomial.coeff_zero]

/-- For `m = 0` the sections are the constants. -/
theorem twoChart_eq_zero_iff :
    toLaurent p - T 0 * invert (toLaurent q) = 0 ↔
      ∃ a : R, p = Polynomial.C a ∧ q = Polynomial.C a := by
  refine ⟨fun h => ⟨p.coeff 0, ?_, ?_⟩, ?_⟩
  rotate_left 2
  · rintro ⟨a, rfl, rfl⟩
    simp
  all_goals
    have h' : ∀ k, (toLaurent p).coeff k = (toLaurent q).coeff (-k) := fun k => by
      rw [sub_eq_zero.1 h, coeff_T_mul_invert, zero_sub]
    refine Polynomial.ext fun n => ?_
    rcases n.eq_zero_or_pos with rfl | hn
  · rw [Polynomial.coeff_C_zero]
  · rw [Polynomial.coeff_C, if_neg hn.ne', ← coeff_toLaurent_natCast, h',
      coeff_toLaurent_of_neg _ (by omega)]
  · rw [Polynomial.coeff_C_zero, ← coeff_toLaurent_natCast, ← coeff_toLaurent_natCast p, h']
    simp
  · rw [Polynomial.coeff_C, if_neg hn.ne', ← coeff_toLaurent_natCast, ← neg_neg (n : ℤ), ← h',
      coeff_toLaurent_of_neg _ (by omega)]

end LaurentPolynomial
