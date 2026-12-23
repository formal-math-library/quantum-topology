import Canon.Lemmas.LinearAlgebra.TraceRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The trace of a power of an endomorphism whose `p`-th power is a scalar

An endomorphism `A` of a finite-dimensional complex vector space with `A ^ p = z ^ p`, `z ≠ 0`, is
`z` times an endomorphism of order dividing `p`, so the spectral formula
`Module.End.trace_pow_eq_sum_of_pow_eq_one` for endomorphisms of finite order computes the traces
of all its powers: `LinearMap.exists_trace_pow_eq_of_pow_eq_smul`.
-/

/-- An endomorphism `A` of a finite-dimensional complex vector space whose `p`-th power is the
scalar `z ^ p`, `z ≠ 0`, has its eigenvalues among the numbers `z ω ^ j`, `ω = exp (2π i / p)`, and
is diagonalisable: with `m j` the dimension of the eigenspace of `z⁻¹ A` for `ω ^ j`, the numbers
`m j` add up to the dimension of the space and the trace of `A ^ q` is `z ^ q ∑ j, m j ω ^ (j q)`
for every `q`. -/
theorem LinearMap.exists_trace_pow_eq_of_pow_eq_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (A : V →ₗ[ℂ] V) {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : z ≠ 0)
    (hA : A ^ p = (z ^ p) • (1 : V →ₗ[ℂ] V)) :
    ∃ m : Fin p → ℕ, ∑ j, m j = Module.finrank ℂ V ∧
      ∀ q : ℕ, LinearMap.trace ℂ V (A ^ q) =
        z ^ q * ∑ j : Fin p, (m j : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * q / p) := by
  set B : Module.End ℂ V := z⁻¹ • A with hB
  have hBp : B ^ p = 1 := by
    rw [hB, smul_pow, hA, smul_smul, ← mul_pow, inv_mul_cancel₀ hz, one_pow, one_smul]
  have hAB : ∀ q : ℕ, A ^ q = z ^ q • B ^ q := fun q => by
    rw [hB, smul_pow, smul_smul, ← mul_pow, mul_inv_cancel₀ hz, one_pow, one_smul]
  have hζ := Complex.isPrimitiveRoot_exp p hp.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p) with hζdef
  have key := fun q : ℕ => Module.End.trace_pow_eq_sum_of_pow_eq_one hp hζ hBp q
  refine ⟨fun j => Module.finrank ℂ (B.eigenspace (ζ ^ (j : ℕ))), ?_, fun q => ?_⟩
  · have h0 := key 0
    rw [pow_zero, LinearMap.trace_one] at h0
    simp only [mul_zero, pow_zero, mul_one] at h0
    rw [← Fin.sum_univ_eq_sum_range
      (fun i => ((Module.finrank ℂ (B.eigenspace (ζ ^ i)) : ℕ) : ℂ))] at h0
    exact_mod_cast h0.symm
  · rw [hAB q, map_smul, smul_eq_mul, key q, ← Fin.sum_univ_eq_sum_range
      (fun i => ((Module.finrank ℂ (B.eigenspace (ζ ^ i)) : ℕ) : ℂ) * ζ ^ (i * q))]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [hζdef, ← Complex.exp_nat_mul]
    congr 1
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    push_cast
    field_simp
