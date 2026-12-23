import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Maps from a field to a vector space given by polynomials

A map `t ↦ ∑ t ^ j • m_j` from an infinite field to a vector space that vanishes outside the roots
of a non-zero polynomial is zero. Linear and bilinear maps send such maps to such maps.

## Main definitions and results

* `FurtherNotions.GraphCoproduct.polynomialMaps`: the space of these maps.
* `FurtherNotions.GraphCoproduct.apply_eq_zero_of_mem_polynomialMaps`: the vanishing.
-/

open Polynomial

namespace FurtherNotions.GraphCoproduct

variable {k M N P : Type*} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [AddCommGroup P] [Module k P]

variable (k M) in
/-- The maps `t ↦ ∑ t ^ j • m_j` from a field to a vector space. -/
def polynomialMaps : Submodule k (k → M) :=
  Submodule.span k {f | ∃ (j : ℕ) (m : M), f = fun t => t ^ j • m}

/-- A monomial. -/
theorem pow_smul_mem_polynomialMaps (j : ℕ) (m : M) :
    (fun t => t ^ j • m) ∈ polynomialMaps k M :=
  Submodule.subset_span ⟨j, m, rfl⟩

/-- A constant. -/
theorem const_mem_polynomialMaps (m : M) : (fun _ => m) ∈ polynomialMaps k M := by
  simpa using pow_smul_mem_polynomialMaps (k := k) 0 m

/-- The multiples of a vector by the values of a polynomial. -/
theorem eval_smul_mem_polynomialMaps (q : k[X]) (m : M) :
    (fun t => q.eval t • m) ∈ polynomialMaps k M := by
  refine Set.mem_of_eq_of_mem (funext fun t => ?_) (sum_mem fun i
    (_ : i ∈ Finset.range (q.natDegree + 1)) => pow_smul_mem_polynomialMaps i (q.coeff i • m))
  rw [eval_eq_sum_range, Finset.sum_smul, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]

/-- A linear map after a map given by a polynomial. -/
theorem comp_mem_polynomialMaps (φ : M →ₗ[k] N) {f : k → M} (hf : f ∈ polynomialMaps k M) :
    (fun t => φ (f t)) ∈ polynomialMaps k N := by
  refine Submodule.span_le (p := (polynomialMaps k N).comap (φ.compLeft k)).2 ?_ hf
  rintro _ ⟨j, m, rfl⟩
  have h : φ.compLeft k (fun t => t ^ j • m) = fun t => t ^ j • φ m :=
    funext fun t => map_smul φ _ m
  exact Submodule.mem_comap.2 (h ▸ pow_smul_mem_polynomialMaps j (φ m))

/-- A bilinear map at two maps given by polynomials. -/
theorem map₂_mem_polynomialMaps (β : M →ₗ[k] N →ₗ[k] P) {f : k → M} {g : k → N}
    (hf : f ∈ polynomialMaps k M) (hg : g ∈ polynomialMaps k N) :
    (fun t => β (f t) (g t)) ∈ polynomialMaps k P := by
  let B : (k → M) →ₗ[k] (k → N) →ₗ[k] k → P := LinearMap.mk₂ k (fun f g t => β (f t) (g t))
    (fun _ _ _ => funext fun _ => LinearMap.map_add₂ β _ _ _)
    (fun _ _ _ => funext fun _ => LinearMap.map_smul₂ β _ _ _)
    (fun _ _ _ => funext fun _ => map_add _ _ _) (fun _ _ _ => funext fun _ => map_smul _ _ _)
  have h := Submodule.apply_mem_map₂ B hf hg
  rw [polynomialMaps, polynomialMaps, Submodule.map₂_span_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨i, m, rfl⟩, _, ⟨j, n, rfl⟩, rfl⟩
  have e : B (fun t => t ^ i • m) (fun t => t ^ j • n) = fun t => t ^ (i + j) • β m n :=
    funext fun t => by
      rw [pow_add, mul_smul]
      exact (LinearMap.map_smul₂ β _ _ _).trans (congrArg _ (map_smul _ _ _))
  exact Set.mem_of_eq_of_mem e (pow_smul_mem_polynomialMaps (i + j) (β m n))

/-- A map given by a polynomial that vanishes outside the roots of a non-zero polynomial is
zero. -/
theorem apply_eq_zero_of_mem_polynomialMaps [Infinite k] {f : k → M}
    (hf : f ∈ polynomialMaps k M) {q : k[X]} (hq : q ≠ 0) (h : ∀ t, q.eval t ≠ 0 → f t = 0)
    (t : k) : f t = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff k (f t)).1 fun φ => ?_
  obtain ⟨p, hp⟩ : ∃ p : k[X], ∀ t, φ (f t) = p.eval t := by
    clear h
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨j, m, rfl⟩ := h
      exact ⟨C (φ m) * X ^ j, fun t => by simp [mul_comm (φ m)]⟩
    | zero => exact ⟨0, fun t => by simp⟩
    | add f g _ _ h h' =>
      obtain ⟨p, hp⟩ := h
      obtain ⟨p', hp'⟩ := h'
      exact ⟨p + p', fun t => by simp [hp, hp']⟩
    | smul r f _ h =>
      obtain ⟨p, hp⟩ := h
      exact ⟨C r * p, fun t => by simp [hp]⟩
  have hpq : p * q = 0 := Polynomial.funext fun t => by
    by_cases ht : q.eval t = 0
    · simp [ht]
    · simp [← hp, h t ht]
  rw [hp, (mul_eq_zero.1 hpq).resolve_right hq, eval_zero]

end FurtherNotions.GraphCoproduct
