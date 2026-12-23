/-
Resolvents in finite-dimensional algebras and the values of polynomials.
-/
import Canon.Lemmas.Algebra.DividedDifference
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Order.Filter.Cofinite
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Resolvents and values of polynomials in a finite-dimensional algebra

* `TubaWenzl.eventually_exists_resolvent`: `u - a` is invertible for all but finitely many `u`.
* `TubaWenzl.apply_aeval_eq_of_resolvent`: a linear map with the value `∑ i, (u - v i)⁻¹ • w i` at
  the resolvents of `a` has the value `∑ i, h (v i) • w i` at `h a` for every polynomial `h`.
-/

open Filter Polynomial

namespace TubaWenzl

variable {k : Type*} [Field k] {B : Type*} [Ring B] [Algebra k B]

/-- For all but finitely many `u` the element `u - a` is invertible. -/
theorem eventually_exists_resolvent [Module.Finite k B] (a : B) :
    ∀ᶠ u : k in cofinite, ∃ R : B, R * (u • 1 - a) = 1 ∧ (u • 1 - a) * R = 1 := by
  obtain ⟨p, hp, hp0⟩ := IsIntegral.of_finite k a
  rw [← aeval_def] at hp0
  refine (Polynomial.finite_setOfPred_isRoot hp.ne_zero).eventually_cofinite_notMem.mono
    fun u hu => ?_
  have hu' : p.eval u ≠ 0 := hu
  obtain ⟨g, hg⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := u) (p := p)
  have h1 : (u • 1 - a) * aeval a g = p.eval u • 1 := by
    have h := congrArg (aeval a) hg
    rw [map_sub, hp0, map_mul, map_sub, aeval_X, aeval_C, aeval_C, zero_sub,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
    rw [← neg_sub a, neg_mul, ← h, neg_neg]
  have h2 : aeval a g * (u • 1 - a) = p.eval u • 1 := by
    have hc : Commute (u • 1 - a) (aeval a g) := by
      have h : u • 1 - a = aeval a (C u - X) := by
        rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
      rw [h]
      exact (Commute.all (C u - X) g).map (aeval a)
    rw [← hc.eq, h1]
  refine ⟨(p.eval u)⁻¹ • aeval a g, ?_, ?_⟩
  · rw [smul_mul_assoc, h2, smul_smul, inv_mul_cancel₀ hu', one_smul]
  · rw [mul_smul_comm, h1, smul_smul, inv_mul_cancel₀ hu', one_smul]

/-- What commutes with `a` commutes with the inverse of `u - a`. -/
theorem commute_resolvent {u : k} {x a R : B} (hR : R * (u • 1 - a) = 1)
    (hR' : (u • 1 - a) * R = 1) (h : Commute x a) : Commute x R := by
  have h' : Commute x (u • 1 - a) := ((Commute.one_right x).smul_right u).sub_right h
  show x * R = R * x
  calc x * R = R * ((u • 1 - a) * x) * R := by rw [← mul_assoc R, hR, one_mul]
    _ = R * x * ((u • 1 - a) * R) := by rw [← h'.eq]; simp only [mul_assoc]
    _ = R * x := by rw [hR', mul_one]

/-- On an eigenvector the resolvent acts by the inverse number. -/
theorem resolvent_mul_eq {u v : k} {a R x : B} (hR : R * (u • 1 - a) = 1) (hx : a * x = v • x)
    (huv : u - v ≠ 0) : R * x = (u - v)⁻¹ • x := by
  rw [eq_inv_smul_iff₀ huv, ← mul_smul_comm, show (u - v) • x = (u • 1 - a) * x by
    rw [sub_mul, smul_mul_assoc, one_mul, hx, sub_smul], ← mul_assoc, hR, one_mul]

variable [Infinite k]

/-- The moments of a linear form from its values at resolvents. -/
theorem form_aeval_eq_of_resolvent [Module.Finite k B] (a : B) (f : B →ₗ[k] k) {ι : Type*}
    (s : Finset ι) (w v : ι → k)
    (h : ∀ᶠ u : k in cofinite, ∀ R : B, R * (u • 1 - a) = 1 → (u • 1 - a) * R = 1 →
      f R = ∑ i ∈ s, w i / (u - v i))
    (g : k[X]) : f (aeval a g) = ∑ i ∈ s, w i * g.eval (v i) := by
  obtain ⟨p, hp, hp0⟩ := IsIntegral.of_finite k a
  rw [← aeval_def] at hp0
  set M : k[X] := p * ∏ i ∈ s, (X - C (v i)) with hM
  have hMm : M.Monic := hp.mul (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _)
  have hMa : aeval a M = 0 := by rw [hM, map_mul, hp0, zero_mul]
  have hMv : ∀ i ∈ s, M.eval (v i) = 0 := fun i hi => by
    rw [hM, eval_mul, eval_prod, Finset.prod_eq_zero hi (by simp), mul_zero]
  let κ : k[X] →ₗ[k] k :=
    f ∘ₗ (aeval a).toLinearMap - ∑ i ∈ s, w i • (Polynomial.aeval (R := k) (v i)).toLinearMap
  have hκ : ∀ g, κ g = f (aeval a g) - ∑ i ∈ s, w i * g.eval (v i) := fun g => by
    simp [κ, coe_aeval_eq_eval]
  have h0 : κ = 0 := by
    refine eq_zero_of_dividedDifference hMm κ (fun g => ?_) ?_
    · rw [hκ, map_mul, hMa, zero_mul, map_zero, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun i hi => by rw [eval_mul, hMv i hi, zero_mul, mul_zero]
    · have hfin : ∀ᶠ u : k in cofinite, ¬ M.IsRoot u :=
        (Polynomial.finite_setOfPred_isRoot hMm.ne_zero).eventually_cofinite_notMem
      filter_upwards [eventually_exists_resolvent a, h, hfin] with u hu hf hMu g hg
      obtain ⟨R, hR, hR'⟩ := hu
      have hne : ∀ i ∈ s, u - v i ≠ 0 := fun i hi h0 => hMu (by
        rw [IsRoot, sub_eq_zero.mp h0]; exact hMv i hi)
      have hga : aeval a g = M.eval u • R := by
        have h1 := congrArg (aeval a) hg
        rw [map_sub, hMa, map_mul, map_sub, aeval_X, aeval_C, aeval_C, zero_sub,
          Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h1
        calc aeval a g = R * ((u • 1 - a) * aeval a g) := by rw [← mul_assoc, hR, one_mul]
          _ = M.eval u • R := by
            rw [← neg_sub a, neg_mul, ← h1, neg_neg, mul_smul_comm, mul_one]
      have hgv : ∀ i ∈ s, g.eval (v i) = M.eval u / (u - v i) := fun i hi => by
        have h1 := congrArg (Polynomial.eval (v i)) hg
        simp only [eval_sub, eval_C, eval_mul, eval_X, hMv i hi, zero_sub] at h1
        rw [eq_div_iff (hne i hi)]
        linear_combination h1
      rw [hκ, hga, map_smul, hf R hR hR', smul_eq_mul, Finset.mul_sum, sub_eq_zero]
      exact Finset.sum_congr rfl fun i hi => by rw [hgv i hi]; ring
  have := LinearMap.congr_fun h0 g
  rwa [hκ, LinearMap.zero_apply, sub_eq_zero] at this

/-- **The values at polynomials from the values at resolvents**, for a linear map. -/
theorem apply_aeval_eq_of_resolvent [Module.Finite k B] {M : Type*} [AddCommGroup M] [Module k M]
    (a : B) (f : B →ₗ[k] M) {ι : Type*} (s : Finset ι) (w : ι → M) (v : ι → k)
    (h : ∀ᶠ u : k in cofinite, ∀ R : B, R * (u • 1 - a) = 1 → (u • 1 - a) * R = 1 →
      f R = ∑ i ∈ s, (u - v i)⁻¹ • w i)
    (g : k[X]) : f (aeval a g) = ∑ i ∈ s, g.eval (v i) • w i := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  rw [map_sub, sub_eq_zero, map_sum, ← LinearMap.comp_apply,
    form_aeval_eq_of_resolvent a (φ ∘ₗ f) s (fun i => φ (w i)) v ?_ g]
  · exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  · refine h.mono fun u hu R hR hR' => ?_
    rw [LinearMap.comp_apply, hu R hR hR', map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, inv_mul_eq_div]

end TubaWenzl
