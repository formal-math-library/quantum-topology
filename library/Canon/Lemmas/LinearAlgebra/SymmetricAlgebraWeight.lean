import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.PolynomialAlgebra

/-!
# Elements of weight one of a symmetric algebra

An element of a symmetric algebra over an infinite field that the scaling of the generators by `c`
multiplies by `c`, for all units `c` of the field, is linear in the generators.

## Main results

* `SymmetricAlgebra.exists_eq_ι`
-/

open Polynomial

/-- A polynomial over an algebra over an infinite field that vanishes at all units of the field is
zero. -/
theorem Polynomial.eq_zero_of_forall_eval_algebraMap {k S : Type*} [Field k] [Infinite k]
    [CommRing S] [Algebra k S] {p : S[X]} (h : ∀ c : k, c ≠ 0 → p.eval (algebraMap k S c) = 0) :
    p = 0 := by
  refine Polynomial.ext fun n ↦ (Module.forall_dual_apply_eq_zero_iff k _).1 fun φ ↦ ?_
  let q : k[X] := ∑ i ∈ Finset.range (p.natDegree + 1), monomial i (φ (p.coeff i))
  have hq : q = 0 := eq_zero_of_infinite_isRoot q
    ((Set.finite_singleton (0 : k)).infinite_compl.mono fun c hc ↦ by
      have e := congrArg φ (h c hc)
      rw [eval_eq_sum_range, map_sum, map_zero] at e
      rw [Set.mem_ofPred_eq, IsRoot, eval_finsetSum, ← e]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [eval_monomial, ← map_pow, mul_comm (p.coeff i), ← Algebra.smul_def, map_smul,
        smul_eq_mul, mul_comm])
  by_cases hn : n < p.natDegree + 1
  · simpa [q, coeff_monomial, hn] using congrArg (fun r : k[X] ↦ r.coeff n) hq
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

/-- An element of weight one is linear. -/
theorem SymmetricAlgebra.exists_eq_ι {k R M : Type*} [Field k] [Infinite k] [CommRing R]
    [Algebra k R] [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    {x : SymmetricAlgebra R M}
    (h : ∀ c : k, c ≠ 0 → lift (algebraMap k R c • ι R M) x = algebraMap k R c • x) :
    ∃ v, x = ι R M v := by
  let Θ : SymmetricAlgebra R M →ₐ[R] (SymmetricAlgebra R M)[X] :=
    lift ((monomial 1).restrictScalars R ∘ₗ ι R M)
  have hΘ (y : SymmetricAlgebra R M) : (∃ r, (Θ y).coeff 0 = algebraMap R _ r) ∧
      ∃ v, (Θ y).coeff 1 = ι R M v := by
    induction y using SymmetricAlgebra.induction with
    | algebraMap r => exact ⟨⟨r, by simp [Polynomial.algebraMap_apply]⟩, 0,
        by simp [Polynomial.algebraMap_apply]⟩
    | ι v => exact ⟨⟨0, by simp [Θ]⟩, v, by simp [Θ]⟩
    | mul a b ha hb =>
      obtain ⟨⟨r, hr⟩, v, hv⟩ := ha
      obtain ⟨⟨s, hs⟩, w, hw⟩ := hb
      refine ⟨⟨r * s, by rw [map_mul, mul_coeff_zero, hr, hs, map_mul]⟩, r • w + s • v, ?_⟩
      rw [map_mul, mul_coeff_one, hr, hs, hv, hw, map_add, map_smul, map_smul, Algebra.smul_def,
        Algebra.smul_def, mul_comm (ι R M v)]
    | add a b ha hb =>
      obtain ⟨⟨r, hr⟩, v, hv⟩ := ha
      obtain ⟨⟨s, hs⟩, w, hw⟩ := hb
      exact ⟨⟨r + s, by rw [map_add, coeff_add, hr, hs, map_add]⟩, v + w,
        by rw [map_add, coeff_add, hv, hw, map_add]⟩
  have e : Θ x - monomial 1 x = 0 := eq_zero_of_forall_eval_algebraMap (k := k) fun c hc ↦ by
    have e : ((aeval (algebraMap k (SymmetricAlgebra R M) c)).restrictScalars R).comp Θ =
        lift (algebraMap k R c • ι R M) := algHom_ext (LinearMap.ext fun v ↦ by
      simpa [Θ, Algebra.smul_def] using mul_comm _ _)
    rw [eval_sub, eval_monomial, pow_one, sub_eq_zero]
    refine (DFunLike.congr_fun e x).trans ((h c hc).trans ?_)
    rw [algebraMap_smul, Algebra.smul_def, mul_comm]
  obtain ⟨v, hv⟩ := (hΘ x).2
  exact ⟨v, by rw [← hv, sub_eq_zero.1 e, coeff_monomial_same]⟩
