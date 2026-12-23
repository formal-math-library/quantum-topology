/-
Inverse square roots of elements congruent to one modulo h.
-/
import Canon.Lemmas.Hadic.Bicharacter
import Mathlib.RingTheory.PowerSeries.Binomial

/-!
# Inverse square roots in separated and complete algebras

Let `k` be a `ℚ`-algebra, `h = X` the variable of `k⟦X⟧` and `A` a separated and complete
algebra over `k⟦X⟧`.  An element `x ≡ 1` modulo `h` has an inverse square root
`x ^ (-1/2) = ∑ₘ binom(-1/2, m) (x - 1) ^ m`, the sum of the binomial series.

## Main definitions

* `Hadic.invSqrt k x`: the sum of the binomial series of exponent `-1/2` at `x - 1`.

## Main statements

* `Hadic.invSqrt_mul_self_mul`: `x ^ (-1/2) * x ^ (-1/2) * x = 1`.
* `Hadic.invSqrt_mul_of_mul_eq`: if `x a = a x'` then `x ^ (-1/2) a = a x' ^ (-1/2)`.
* `Hadic.eq_invSqrt_of_mul_self_mul_eq_one`: `x ^ (-1/2)` is the only `N ≡ 1` modulo `h` with
  `N * N * x = 1`.
* `Hadic.map_invSqrt`: algebra maps commute with inverse square roots.
* `Hadic.invSqrt_mul`: `(x y) ^ (-1/2) = x ^ (-1/2) y ^ (-1/2)` for commuting `x` and `y`.
-/

open PowerSeries

namespace Hadic

section Polynomial

variable {R Q : Type*} [CommRing R] [Algebra ℚ R] [Ring Q] [Algebra R Q]

/-- The binomial series of exponent `-1/2` is an inverse square root of `1 + X`. -/
theorem binomialSeries_neg_half_mul_self_mul :
    binomialSeries R (-(1 / 2) : ℚ) * binomialSeries R (-(1 / 2) : ℚ) * (1 + X) = 1 := by
  have h1 : (1 + X : R⟦X⟧) = binomialSeries R ((1 : ℕ) : ℚ) := by
    rw [binomialSeries_nat, pow_one]
  rw [h1, ← binomialSeries_add, ← binomialSeries_add]
  have h2 : (-(1 / 2) + -(1 / 2) + ((1 : ℕ) : ℚ) : ℚ) = 0 := by norm_num
  rw [h2, binomialSeries_zero]

/-- At a nilpotent element `u` with `u ^ N = 0`, the first `N` terms of the binomial series of
exponent `-1/2` give an inverse square root of `1 + u`. -/
theorem aeval_trunc_binomialSeries_mul_self_mul (N : ℕ) {u : Q} (hu : u ^ N = 0) :
    Polynomial.aeval u (trunc N (binomialSeries R (-(1 / 2) : ℚ))) *
        Polynomial.aeval u (trunc N (binomialSeries R (-(1 / 2) : ℚ))) * (1 + u) = 1 := by
  set B : R⟦X⟧ := binomialSeries R (-(1 / 2) : ℚ) with hB
  have hBB : B * B * (1 + X) = 1 := binomialSeries_neg_half_mul_self_mul
  set P : Polynomial R := trunc N B with hP
  have hcoe : ((P * P * (1 + Polynomial.X) : Polynomial R) : R⟦X⟧) =
      (P : R⟦X⟧) * ((P : R⟦X⟧) * (1 + X)) := by
    rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_X, mul_assoc]
  have htr : trunc N ((P : R⟦X⟧) * ((P : R⟦X⟧) * (1 + X))) = trunc N (1 : R⟦X⟧) := by
    rw [hP, trunc_trunc_mul, mul_left_comm, trunc_trunc_mul, ← mul_assoc, hBB]
  have hdvd : Polynomial.X ^ N ∣ P * P * (1 + Polynomial.X) - 1 := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    have e1 : (P * P * (1 + Polynomial.X)).coeff d = (1 : Polynomial R).coeff d := by
      rw [← Polynomial.coeff_coe, hcoe, ← coeff_coe_trunc_of_lt hd, htr,
        coeff_coe_trunc_of_lt hd, ← Polynomial.coe_one, Polynomial.coeff_coe]
    rw [Polynomial.coeff_sub, e1, sub_self]
  obtain ⟨g, hg⟩ := hdvd
  have h1 : Polynomial.aeval u (P * P * (1 + Polynomial.X) - 1) = 0 := by
    rw [hg, map_mul, map_pow, Polynomial.aeval_X, hu, zero_mul]
  rw [map_sub, map_mul, map_mul, map_add, map_one, Polynomial.aeval_X, sub_eq_zero] at h1
  exact h1

omit [Algebra ℚ R] in
/-- The value at `u` of the first `N` terms of a power series. -/
theorem aeval_trunc_eq_sum_range (f : R⟦X⟧) (N : ℕ) (u : Q) :
    Polynomial.aeval u (trunc N f) = ∑ m ∈ Finset.range N, coeff m f • u ^ m := by
  cases N with
  | zero =>
    have h0 : trunc 0 f = 0 := by
      ext d
      rw [coeff_trunc, if_neg (Nat.not_lt_zero d), Polynomial.coeff_zero]
    rw [h0, map_zero, Finset.range_zero, Finset.sum_empty]
  | succ n =>
    rw [Polynomial.aeval_eq_sum_range' (natDegree_trunc_lt f n)]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [coeff_trunc, if_pos (Finset.mem_range.1 hm)]

end Polynomial

variable (k : Type*) [CommRing k] [Algebra ℚ k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The inverse square root `x ^ (-1/2) = ∑ₘ binom(-1/2, m) (x - 1) ^ m` of an element `x` of an
algebra `A` over `k⟦X⟧`, for a `ℚ`-algebra `k`: the sum of the binomial series of exponent
`-1/2` at `x - 1` in the `h`-adic topology, `h = X`.  The series converges when `A` is complete
and `x ≡ 1` modulo `h`. -/
noncomputable def invSqrt (x : A) : A :=
  tsum k fun m : ℕ => (coeff m (binomialSeries k⟦X⟧ (-(1 / 2) : ℚ)) : k⟦X⟧) • (x - 1) ^ m

variable {k}

omit [Algebra ℚ k] in
/-- For `x ≡ 1` modulo `h` the difference `x - 1` is a multiple of `h`. -/
theorem exists_sub_one_eq_X_smul {x : A} (hx : ∃ c : A, x = 1 + (X : k⟦X⟧) • c) :
    ∃ y : A, x - 1 = (X : k⟦X⟧) • y := by
  obtain ⟨c, rfl⟩ := hx
  exact ⟨c, add_sub_cancel_left _ _⟩

/-- The class of `x ^ (-1/2)` modulo `hᴺ` is the value of the first `N` terms of the binomial
series at the class of `x - 1`. -/
theorem mk_invSqrt [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {x : A}
    (hx : ∃ c : A, x = 1 + (X : k⟦X⟧) • c) (N : ℕ) :
    Ideal.Quotient.mk (powIdeal k A N) (invSqrt k x) =
      Polynomial.aeval (Ideal.Quotient.mk (powIdeal k A N) (x - 1))
        (trunc N (binomialSeries k⟦X⟧ (-(1 / 2) : ℚ))) := by
  rw [invSqrt, mk_tsum_smul_pow k _ (exists_sub_one_eq_X_smul hx) N, aeval_trunc_eq_sum_range]

/-- `x ^ (-1/2) * x ^ (-1/2) * x = 1` for `x ≡ 1` modulo `h` in a separated and complete
algebra. -/
theorem invSqrt_mul_self_mul [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {x : A}
    (hx : ∃ c : A, x = 1 + (X : k⟦X⟧) • c) : invSqrt k x * invSqrt k x * x = 1 := by
  rw [← sub_eq_zero]
  refine (isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun N => ?_
  suffices h : Ideal.Quotient.mk (powIdeal k A N) (invSqrt k x * invSqrt k x * x) =
      Ideal.Quotient.mk (powIdeal k A N) 1 by
    obtain ⟨w, hw⟩ := (mem_powIdeal k A).1 (Ideal.Quotient.eq.1 h)
    exact ⟨w, hw.symm⟩
  have hnil : Ideal.Quotient.mk (powIdeal k A N) (x - 1) ^ N = 0 := by
    obtain ⟨y, hy⟩ := exists_sub_one_eq_X_smul hx
    rw [hy, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, mem_powIdeal]
    exact ⟨y ^ N, (smul_pow _ _ _).symm⟩
  have hx1 : Ideal.Quotient.mk (powIdeal k A N) x =
      1 + Ideal.Quotient.mk (powIdeal k A N) (x - 1) := by
    rw [map_sub, map_one, add_sub_cancel]
  rw [map_mul, map_mul, mk_invSqrt hx N, hx1, map_one]
  exact aeval_trunc_binomialSeries_mul_self_mul N hnil

/-- `x ^ (-1/2) ≡ 1` modulo `h` for `x ≡ 1` modulo `h`. -/
theorem exists_invSqrt_eq_one_add_X_smul [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {x : A}
    (hx : ∃ c : A, x = 1 + (X : k⟦X⟧) • c) :
    ∃ c : A, invSqrt k x = 1 + (X : k⟦X⟧) • c := by
  have h := mk_invSqrt hx 1
  rw [aeval_trunc_eq_sum_range, Finset.sum_range_one, pow_zero, coeff_zero_eq_constantCoeff_apply,
    binomialSeries_constantCoeff, one_smul, ← map_one (Ideal.Quotient.mk (powIdeal k A 1))] at h
  obtain ⟨w, hw⟩ := (mem_powIdeal k A).1 (Ideal.Quotient.eq.1 h)
  rw [pow_one] at hw
  exact ⟨w, by rw [hw]; abel⟩

/-- If `x a = a x'` for `x`, `x' ≡ 1` modulo `h` in a separated and complete algebra, then
`x ^ (-1/2) a = a x' ^ (-1/2)`. -/
theorem invSqrt_mul_of_mul_eq [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {x x' a : A}
    (hx : ∃ c : A, x = 1 + (X : k⟦X⟧) • c) (hx' : ∃ c : A, x' = 1 + (X : k⟦X⟧) • c)
    (h : x * a = a * x') : invSqrt k x * a = a * invSqrt k x' := by
  have h' : (x - 1) * a = a * (x' - 1) := by rw [sub_mul, mul_sub, h, one_mul, mul_one]
  have hpow : ∀ m : ℕ, (x - 1) ^ m * a = a * (x' - 1) ^ m := fun m => by
    induction m with
    | zero => rw [pow_zero, pow_zero, one_mul, mul_one]
    | succ m ih => rw [pow_succ, mul_assoc, h', ← mul_assoc, ih, mul_assoc, ← pow_succ]
  have h1 := (hasSum_tsum_smul_pow k
    (fun m : ℕ => (coeff m (binomialSeries k⟦X⟧ (-(1 / 2) : ℚ)) : k⟦X⟧))
      (exists_sub_one_eq_X_smul hx)).map k (LinearMap.mulRight k⟦X⟧ a)
  have h2 := (hasSum_tsum_smul_pow k
    (fun m : ℕ => (coeff m (binomialSeries k⟦X⟧ (-(1 / 2) : ℚ)) : k⟦X⟧))
      (exists_sub_one_eq_X_smul hx')).map k (LinearMap.mulLeft k⟦X⟧ a)
  simp only [LinearMap.mulRight_apply, LinearMap.mulLeft_apply, smul_mul_assoc, hpow,
    mul_smul_comm] at h1 h2
  exact h1.unique k h2

/-- An element commuting with `x ≡ 1` modulo `h` commutes with `x ^ (-1/2)`. -/
theorem commute_invSqrt [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {x a : A}
    (hx : ∃ c : A, x = 1 + (X : k⟦X⟧) • c) (h : Commute x a) : Commute (invSqrt k x) a :=
  invSqrt_mul_of_mul_eq hx hx h.eq

omit [Algebra ℚ k] in
/-- An element `≡ 1` modulo `h` of a separated and complete algebra is invertible. -/
theorem isUnit_one_add_X_smul [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] (c : A) :
    IsUnit (1 + (X : k⟦X⟧) • c) := by
  have h := isUnit_one_sub_smul k (-c)
  rwa [smul_neg, sub_neg_eq_add] at h

/-- `x ^ (-1/2)` is the only element `N ≡ 1` modulo `h` with `N * N * x = 1`. -/
theorem eq_invSqrt_of_mul_self_mul_eq_one [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    {x N : A} (hx : ∃ c : A, x = 1 + (X : k⟦X⟧) • c) (hN : ∃ c : A, N = 1 + (X : k⟦X⟧) • c)
    (h : N * N * x = 1) : N = invSqrt k x := by
  have hxu : IsUnit x := by
    obtain ⟨c, rfl⟩ := hx
    exact isUnit_one_add_X_smul c
  obtain ⟨u, rfl⟩ := hxu
  have hNN : N * N = ↑u⁻¹ := (Units.eq_mul_inv_iff_mul_eq u).2 h |>.trans (one_mul _)
  have hSS : invSqrt k (u : A) * invSqrt k (u : A) = ↑u⁻¹ :=
    (Units.eq_mul_inv_iff_mul_eq u).2 (invSqrt_mul_self_mul hx) |>.trans (one_mul _)
  have hNu : Commute (u : A) N := by
    have h1 : Commute (↑u⁻¹ : A) N := by
      rw [← hNN]
      exact (Commute.refl N).mul_left (Commute.refl N)
    exact Commute.units_inv_left_iff.1 h1
  have hSN : Commute (invSqrt k (u : A)) N := commute_invSqrt hx hNu
  have hprod : (N - invSqrt k (u : A)) * (N + invSqrt k (u : A)) = 0 := by
    rw [sub_mul, mul_add, mul_add, hNN, hSS, hSN.eq]
    abel
  obtain ⟨c, hc⟩ := hN
  obtain ⟨c', hc'⟩ := exists_invSqrt_eq_one_add_X_smul (k := k) hx
  have hunit : IsUnit (N + invSqrt k (u : A)) := by
    have e : N + invSqrt k (u : A) =
        (2 : k⟦X⟧) • (1 + (X : k⟦X⟧) • ((algebraMap ℚ k⟦X⟧ (1 / 2)) • (c + c'))) := by
      have h2 : (2 : k⟦X⟧) * algebraMap ℚ k⟦X⟧ (1 / 2) = 1 := by
        rw [← map_ofNat (algebraMap ℚ k⟦X⟧) 2, ← map_mul]
        norm_num
      rw [hc, hc', smul_add (2 : k⟦X⟧), smul_comm (2 : k⟦X⟧) (X : k⟦X⟧), smul_smul (2 : k⟦X⟧),
        h2, one_smul, smul_add (X : k⟦X⟧), two_smul]
      abel
    rw [e]
    have h2u : IsUnit (2 : k⟦X⟧) := by
      refine IsUnit.of_mul_eq_one (algebraMap ℚ k⟦X⟧ (1 / 2)) ?_
      rw [← map_ofNat (algebraMap ℚ k⟦X⟧) 2, ← map_mul]
      norm_num
    obtain ⟨v, hv⟩ := h2u
    rw [← hv]
    exact (isUnit_one_add_X_smul _).smul v
  obtain ⟨w, hw⟩ := hunit
  have := congrArg (· * (↑w⁻¹ : A)) hprod
  simp only [zero_mul] at this
  rw [← hw, mul_assoc, Units.mul_inv, mul_one] at this
  exact sub_eq_zero.1 this

variable {B : Type*} [Ring B] [Algebra k⟦X⟧ B]

/-- An algebra map from a complete algebra to a separated one sends `x ^ (-1/2)` to
`φ(x) ^ (-1/2)`, for `x ≡ 1` modulo `h`. -/
theorem map_invSqrt [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B] (φ : A →ₐ[k⟦X⟧] B) {x : A}
    (hx : ∃ c : A, x = 1 + (X : k⟦X⟧) • c) : φ (invSqrt k x) = invSqrt k (φ x) := by
  rw [invSqrt, map_tsum_smul_pow k φ _ (exists_sub_one_eq_X_smul hx), invSqrt, map_sub, map_one]

/-- `(x y) ^ (-1/2) = x ^ (-1/2) y ^ (-1/2)` for commuting `x`, `y ≡ 1` modulo `h`. -/
theorem invSqrt_mul [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {x y : A}
    (hx : ∃ c : A, x = 1 + (X : k⟦X⟧) • c) (hy : ∃ c : A, y = 1 + (X : k⟦X⟧) • c)
    (h : Commute x y) : invSqrt k (x * y) = invSqrt k x * invSqrt k y := by
  have hxy : ∃ c : A, x * y = 1 + (X : k⟦X⟧) • c := by
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hy
    refine ⟨c + c' + c * ((X : k⟦X⟧) • c'), ?_⟩
    rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, smul_add, smul_add]
    abel
  obtain ⟨d, hd⟩ := exists_invSqrt_eq_one_add_X_smul (k := k) hx
  obtain ⟨d', hd'⟩ := exists_invSqrt_eq_one_add_X_smul (k := k) hy
  have hN : ∃ c : A, invSqrt k x * invSqrt k y = 1 + (X : k⟦X⟧) • c := by
    refine ⟨d + d' + d * ((X : k⟦X⟧) • d'), ?_⟩
    rw [hd, hd', add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, smul_add, smul_add]
    abel
  have c1 : Commute (invSqrt k x) y := commute_invSqrt hx h
  have c2 : Commute (invSqrt k y) x := commute_invSqrt hy h.symm
  have c3 : Commute (invSqrt k x) (invSqrt k y) := commute_invSqrt hx c2.symm
  refine (eq_invSqrt_of_mul_self_mul_eq_one hxy hN ?_).symm
  calc invSqrt k x * invSqrt k y * (invSqrt k x * invSqrt k y) * (x * y)
      = invSqrt k x * invSqrt k x * (invSqrt k y * invSqrt k y) * (x * y) := by
        rw [c3.symm.mul_mul_mul_comm]
    _ = invSqrt k x * invSqrt k x * x * (invSqrt k y * invSqrt k y * y) :=
        (c2.mul_left c2).mul_mul_mul_comm _ _
    _ = 1 := by rw [invSqrt_mul_self_mul hx, invSqrt_mul_self_mul hy, one_mul]

end Hadic
