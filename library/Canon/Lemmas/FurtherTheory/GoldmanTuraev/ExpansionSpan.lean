/-
A letter is no finite combination of exponentials of Lie series.
-/
import Canon.Lemmas.KashiwaraVergne.TanExp
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The span of the exponentials of Lie series

On the powers of one letter `xᵢ` the exponential of a Lie series has the coefficients of an ordinary
exponential. So a finite combination of such exponentials is no letter, and the values of an
expansion do not span the space of series, although they are dense in it.

## Main results

* `FurtherTheory.gen_notMem_span_exp`: a letter is no finite combination of exponentials of Lie
  series.
* `FurtherTheory.exists_dual_exp_eq_zero`: a linear functional that vanishes at all values of an
  expansion, but not at a letter.
-/

open KV GradedCompletion

namespace FurtherTheory

variable {K : Type*} [Field K] {X : Type*}

/-- The powers of a Lie series have one coefficient at the powers of a letter. -/
theorem coeff_replicate_pow_of_mem_lie {u : Ass K X} (hu : u ∈ lie K X) (i : X) (m k : ℕ) :
    Ass.coeff (List.replicate m i) (u ^ k) = if k = m then Ass.coeff [i] u ^ m else 0 := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero, Ass.coeff_one]
    cases m <;> simp [List.replicate_succ]
  | succ k ih =>
    rw [pow_succ', Ass.coeff_mul, List.length_replicate]
    rcases m with - | m
    · simp [coeff_nil_of_mem_lie hu]
    · rw [Finset.sum_eq_single 1]
      · rw [List.take_replicate, List.drop_replicate, Nat.add_sub_cancel, ih,
          min_eq_left (Nat.le_add_left 1 m)]
        simp [pow_succ']
      · intro j hj hj1
        rw [List.take_replicate, min_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)),
          coeff_replicate_of_mem_lie hu i hj1, zero_mul]
      · exact fun h => absurd (Finset.mem_range.2 (by omega)) h

variable [CharZero K]

/-- On the powers of a letter the exponential of a Lie series is an ordinary exponential. -/
theorem coeff_replicate_exp_of_mem_lie {u : Ass K X} (hu : u ∈ lie K X) (i : X) (m : ℕ) :
    Ass.coeff (List.replicate m i) (exp u) = (m.factorial : K)⁻¹ * Ass.coeff [i] u ^ m := by
  simp [Ass.coeff_exp, coeff_replicate_pow_of_mem_lie hu]

/-- **A letter is no finite combination of exponentials of Lie series.** -/
theorem gen_notMem_span_exp (i : X) :
    (Ass.gen i : Ass K X) ∉ Submodule.span K (exp '' (lie K X : Set (Ass K X))) := by
  classical
  intro h
  obtain ⟨T, hT, h⟩ := Submodule.mem_span_finite_of_mem_span h
  set q : Polynomial K :=
    ∏ t ∈ T with Ass.coeff [i] t ≠ 0, (Polynomial.X - Polynomial.C (Ass.coeff [i] t)) with hq
  set p := Polynomial.X * q with hp
  have hp1 : p.coeff 1 ≠ 0 := by
    rw [hp, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero, hq, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun t ht => ?_
    simpa using (Finset.mem_filter.1 ht).2
  set L : Ass K X →ₗ[K] K := ∑ m ∈ Finset.range (p.natDegree + 1),
    (p.coeff m * m.factorial) • Ass.coeff (List.replicate m i) with hL
  have hz : ∀ t ∈ T, L t = 0 := fun t ht => by
    obtain ⟨u, hu, rfl⟩ := hT ht
    have hc : Ass.coeff [i] (exp u) = Ass.coeff [i] u := by
      simpa using coeff_replicate_exp_of_mem_lie hu i 1
    have e : L (exp u) = p.eval (Ass.coeff [i] u) := by
      rw [hL, Polynomial.eval_eq_sum_range, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [LinearMap.smul_apply, coeff_replicate_exp_of_mem_lie hu, smul_eq_mul, mul_assoc,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 m.factorial_ne_zero)]
    rw [e, hp, Polynomial.eval_mul, Polynomial.eval_X]
    by_cases h0 : Ass.coeff [i] u = 0
    · rw [h0, zero_mul]
    · rw [hq, Polynomial.eval_prod, Finset.prod_eq_zero (i := exp u), mul_zero]
      · exact Finset.mem_filter.2 ⟨ht, by rwa [hc]⟩
      · simp [hc]
  have h0 : L (Ass.gen i) = 0 := (Submodule.span_le.2 fun t ht => LinearMap.mem_ker.2 (hz t ht) :
    Submodule.span K (T : Set (Ass K X)) ≤ LinearMap.ker L) h
  have h1 : L (Ass.gen i) = p.coeff 1 := by
    rw [hL, LinearMap.sum_apply, Finset.sum_eq_single 1]
    · simp [Ass.coeff_gen]
    · intro m _ hm
      rw [LinearMap.smul_apply, coeff_replicate_of_mem_lie (gen_mem_lie i) i hm, smul_zero]
    · intro h
      have := Polynomial.le_natDegree_of_ne_zero hp1
      exact absurd (Finset.mem_range.2 (by omega)) h
  exact hp1 (h1.symm.trans h0)

/-- A linear functional that vanishes at all values of an expansion, but not at a letter. -/
theorem exists_dual_exp_eq_zero {G : Type*} {θ : G → Ass K X}
    (hexp : ∀ α, ∃ u ∈ lie K X, θ α = exp u) (i : X) :
    ∃ φ : Ass K X →ₗ[K] K, (∀ α, φ (θ α) = 0) ∧ φ (Ass.gen i) = 1 := by
  obtain ⟨φ, hφ, h⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (gen_notMem_span_exp (K := K) i) inferInstance
  refine ⟨(φ (Ass.gen i))⁻¹ • φ, fun α => ?_, inv_mul_cancel₀ hφ⟩
  obtain ⟨u, hu, e⟩ := hexp α
  have : φ (θ α) ∈ Submodule.map φ (Submodule.span K (exp '' (lie K X : Set (Ass K X)))) :=
    Submodule.mem_map_of_mem (Submodule.subset_span ⟨u, hu, e.symm⟩)
  rw [h, Submodule.mem_bot] at this
  rw [LinearMap.smul_apply, this, smul_zero]

end FurtherTheory
