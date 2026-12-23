import Canon.Lemmas.LambdaLattice.MultiStep
import Canon.Lemmas.LambdaLattice.PrincipalGraph

/-!
# The trace weights of a standard λ-lattice are at least `1`

In a standard λ-lattice a nonzero projection `p` of `A 0 k` has `d ^ k * tr p ≥ 1`: the
statistical dimension of a nonzero bimodule is at least `1`. The proof is the usual one for a
conjugate pair. With the `k`-step Jones projection `f` of `A 0 (2 k)`, the mirror pull-down gives
`y` in `A k (2 k)` with `y * f = p * f`, the conjugate of `p`; it commutes with `p` because the
lattice is standard, and `tr (y * y⋆) = tr p`. The projection `q = (tr p)⁻¹ • p * f * p` has trace
`d ^ (-2 k)` and `p * y * q = q`, so `tr q ≤ tr (p * y * y⋆ * p) = (tr p) ^ 2`, since the trace is
multiplicative across the corner `k`.

## Main statements

* `LambdaLattice.IsStandard.one_le_modulus_pow_mul_tr`: `1 ≤ d ^ k * tr p` for a nonzero
  projection `p` of `A 0 k` of a standard λ-lattice.
* `LambdaLattice.IsStandard.one_le_traceWeight`: the trace weights of the principal graph of a
  standard λ-lattice are at least `1`.
-/

namespace LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

variable (L) in
/-- The trace is multiplicative across a corner: `tr (x * v) = tr x * tr v` for `x` in `A 0 k`
and `v` in `A k l`. -/
private theorem tr_mul_of_mem_of_mem {k l : ℕ} (hkl : k ≤ l) {x v : 𝔄} (hx : x ∈ L.alg 0 k)
    (hv : v ∈ L.alg k l) : L.tr (x * v) = L.tr x * L.tr v := by
  have h1 : L.cond 0 k v = algebraMap ℂ 𝔄 (L.tr v) := by
    rw [← L.cond_eq_algebraMap_tr (le_refl k) v, ← L.cond_cond 0 k k l (Nat.zero_le _) le_rfl hkl v,
      L.cond_of_mem hv]
  rw [← L.tr_cond 0 k, L.cond_mul_of_mem_left hx, h1, Algebra.algebraMap_eq_smul_one,
    mul_smul_comm, mul_one, map_smul, smul_eq_mul, mul_comm]

/-- In a standard λ-lattice, a nonzero projection `p` of `A 0 k` has `d ^ k * tr p ≥ 1`. -/
theorem IsStandard.one_le_modulus_pow_mul_tr (hst : L.IsStandard) {k : ℕ} {p : 𝔄}
    (hp : p ∈ L.alg 0 k) (hproj : IsStarProjection p) (h0 : p ≠ 0) :
    1 ≤ L.modulus ^ k * (L.tr p).re := by
  obtain ⟨t, ht, htr⟩ := L.exists_tr_eq_pos hproj h0
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hlam := pow_ne_zero k L.inv_modulus_sq_ne_zero
  have hf := L.multiJones_isStarProjection k
  obtain ⟨y, hy, hyf⟩ := L.exists_mem_mul_multiJones_eq' (k := k)
    (L.alg_mono _ _ _ _ le_rfl (by omega) hp)
  have hcomm : p * y = y * p := hst 0 k k (2 * k) le_rfl (Nat.zero_le _) (by omega) p hp y hy
  have hfy : L.multiJones k * star y = L.multiJones k * p := by
    have h := congrArg star hyf
    rwa [star_mul, star_mul, hf.isSelfAdjoint.star_eq, hproj.isSelfAdjoint.star_eq] at h
  have hpfp : L.tr (p * L.multiJones k * p) = ((L.modulus : ℂ)⁻¹ ^ 2) ^ k * t := by
    rw [L.tr_mul_comm, ← mul_assoc, hproj.isIdempotentElem.eq, L.tr_mul_comm,
      L.tr_multiJones_mul_of_mem hp, htr]
  -- the conjugate has the trace of `p`
  have hyy : L.tr (y * star y) = t := by
    have e1 := L.tr_multiJones_mul (mul_mem (star_mem hy) hy)
    rw [← mul_assoc, hfy, L.tr_mul_comm, ← mul_assoc, hyf, hpfp] at e1
    rw [L.tr_mul_comm]
    exact (mul_left_cancel₀ hlam e1).symm
  -- the projection `q`
  have hq1 : star ((t : ℂ)⁻¹ • (p * L.multiJones k * p)) =
      (t : ℂ)⁻¹ • (p * L.multiJones k * p) := by
    rw [star_smul, star_mul, star_mul, hf.isSelfAdjoint.star_eq, hproj.isSelfAdjoint.star_eq,
      mul_assoc]
    congr 1
    simp
  have hq2 : p * y * ((t : ℂ)⁻¹ • (p * L.multiJones k * p)) =
      (t : ℂ)⁻¹ • (p * L.multiJones k * p) := by
    rw [mul_smul_comm]
    congr 1
    calc p * y * (p * L.multiJones k * p) = p * (y * p) * L.multiJones k * p := by
          simp only [mul_assoc]
      _ = p * p * (y * L.multiJones k) * p := by
          rw [← hcomm]
          simp only [mul_assoc]
      _ = p * L.multiJones k * p := by
          rw [hproj.isIdempotentElem.eq, hyf, ← mul_assoc, hproj.isIdempotentElem.eq]
  have hq3 : L.tr ((t : ℂ)⁻¹ • (p * L.multiJones k * p)) = ((L.modulus : ℂ)⁻¹ ^ 2) ^ k := by
    rw [map_smul, smul_eq_mul, hpfp, mul_comm, mul_assoc, mul_inv_cancel₀ htc, mul_one]
  have hq4 : (t : ℂ)⁻¹ • (p * L.multiJones k * p) * ((t : ℂ)⁻¹ • (p * L.multiJones k * p)) =
      (t : ℂ)⁻¹ • (p * L.multiJones k * p) := by
    have h1 : p * L.multiJones k * p * (p * L.multiJones k * p) =
        (t : ℂ) • (p * L.multiJones k * p) := by
      calc p * L.multiJones k * p * (p * L.multiJones k * p)
          = p * (L.multiJones k * (p * p) * L.multiJones k) * p := by
            simp only [mul_assoc]
        _ = (t : ℂ) • (p * L.multiJones k * p) := by
            rw [hproj.isIdempotentElem.eq, L.multiJones_mul_mul_multiJones hp, htr,
              mul_smul_comm, smul_mul_assoc]
    rw [smul_mul_smul_comm, h1, smul_smul, mul_assoc, inv_mul_cancel₀ htc, mul_one]
  -- positivity of the trace on `star (p * y) - q`
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 0 ≤ r ∧
      L.tr (star (star (p * y) - (t : ℂ)⁻¹ • (p * L.multiJones k * p)) *
        (star (p * y) - (t : ℂ)⁻¹ • (p * L.multiJones k * p))) = r := by
    by_cases hx : star (p * y) - (t : ℂ)⁻¹ • (p * L.multiJones k * p) = 0
    · exact ⟨0, le_rfl, by rw [hx, mul_zero, map_zero, Complex.ofReal_zero]⟩
    · obtain ⟨r, hr, h⟩ := L.tr_star_mul_self_pos _ hx
      exact ⟨r, hr.le, h⟩
  have e : star (star (p * y) - (t : ℂ)⁻¹ • (p * L.multiJones k * p)) *
      (star (p * y) - (t : ℂ)⁻¹ • (p * L.multiJones k * p)) =
      p * y * star (p * y) - (t : ℂ)⁻¹ • (p * L.multiJones k * p) := by
    have h2 : (t : ℂ)⁻¹ • (p * L.multiJones k * p) * star (p * y) =
        (t : ℂ)⁻¹ • (p * L.multiJones k * p) := by
      have h := congrArg star hq2
      rwa [star_mul, hq1] at h
    rw [star_sub, star_star, hq1, sub_mul, mul_sub, mul_sub, hq2, h2, hq4]
    abel
  have hzz : L.tr (p * y * star (p * y)) = (t : ℂ) * t := by
    rw [star_mul, hproj.isSelfAdjoint.star_eq, ← mul_assoc, L.tr_mul_comm, ← mul_assoc,
      ← mul_assoc, hproj.isIdempotentElem.eq, mul_assoc,
      L.tr_mul_of_mem_of_mem (by omega) hp (mul_mem hy (star_mem hy)), htr, hyy]
  rw [e, map_sub, hzz, hq3, L.inv_modulus_sq_eq_ofReal] at hr'
  have hreal : t * t - (L.modulus⁻¹ ^ 2) ^ k = r := by
    exact_mod_cast hr'
  rw [htr, Complex.ofReal_re]
  have hd := L.modulus_pos
  have h3 : (L.modulus⁻¹ ^ 2) ^ k * (L.modulus ^ k) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_mul, mul_comm k 2, ← mul_pow, inv_mul_cancel₀ hd.ne', one_pow]
  have h4 : 0 < L.modulus ^ k * t := mul_pos (pow_pos hd k) ht
  by_contra hlt
  rw [not_le] at hlt
  have h5 : (L.modulus ^ k * t) ^ 2 < 1 := by nlinarith
  have h6 : (L.modulus⁻¹ ^ 2) ^ k * (L.modulus ^ k) ^ 2 ≤ t * t * (L.modulus ^ k) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  nlinarith

/-- The trace weights of the principal graph of a standard λ-lattice are at least `1`. -/
theorem IsStandard.one_le_traceWeight (hst : L.IsStandard) (v : L.PrincipalVertex) :
    1 ≤ L.traceWeight v :=
  hst.one_le_modulus_pow_mul_tr v.2.out.2.1.1 v.2.out.2.1.2.1 v.2.out.2.1.2.2.1

end LambdaLattice
