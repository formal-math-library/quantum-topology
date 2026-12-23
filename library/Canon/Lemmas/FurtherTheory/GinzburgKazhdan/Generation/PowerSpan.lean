/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Forms of degree `n` as combinations of powers

Over a field of characteristic zero the function `v ↦ f (v, …, v)` of a multilinear form `f` is a
combination of powers of linear forms, and these may be taken from any additive subgroup that
spans the dual space.

## Main statements

* `diagonal_mem_powerSpan`
-/

noncomputable section

open Module

namespace FurtherTheory.GinzburgKazhdan.Generation

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The span of the `n`-th powers of the linear forms in an additive subgroup. -/
def powerSpan (Λ : AddSubgroup (Dual K V)) (n : ℕ) : Submodule K (V → K) :=
  Submodule.span K ((fun ν : Dual K V => (ν : V → K) ^ n) '' Λ)

variable {Λ : AddSubgroup (Dual K V)}

/-- Every linear form is a combination of those in an additive subgroup that spans the dual
space. -/
theorem coe_mem_powerSpan_one (hΛ : Submodule.span K (Λ : Set (Dual K V)) = ⊤) (ξ : Dual K V) :
    (ξ : V → K) ∈ powerSpan Λ 1 := by
  have h := Submodule.mem_map_of_mem (f := LinearMap.ltoFun K V K K)
    (hΛ ▸ Submodule.mem_top : ξ ∈ _)
  rw [Submodule.map_span] at h
  simp only [powerSpan, pow_one]
  exact h

/-- The product of a linear form and a power is a combination of powers. -/
theorem powerSpan_one_mul_le [CharZero K] (n : ℕ) :
    powerSpan Λ 1 * powerSpan Λ n ≤ powerSpan Λ (n + 1) := by
  rw [powerSpan, powerSpan, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨ν, hν, rfl⟩, _, ⟨μ, hμ, rfl⟩, rfl⟩
  by_contra hc
  obtain ⟨L, hL, hker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hc inferInstance
  set c : ℕ → K := fun k => L ((ν : V → K) ^ k * (μ : V → K) ^ (n + 1 - k) * (n + 1).choose k)
    with hc'
  set P : Polynomial K := ∑ k ∈ Finset.range (n + 1 + 1), Polynomial.monomial k (c k) with hP
  have hroot : ∀ t : ℕ, P.IsRoot (t : K) := fun t => by
    have hmem : ((t : K) • (ν : V → K) + μ) ^ (n + 1) ∈ powerSpan Λ (n + 1) :=
      Submodule.subset_span ⟨t • ν + μ, add_mem (AddSubgroup.nsmul_mem _ hν t) hμ, by
        rw [← Nat.cast_smul_eq_nsmul K]; rfl⟩
    have h0 := Submodule.mem_map_of_mem (f := L) hmem
    rw [hker, Submodule.mem_bot, add_pow, map_sum] at h0
    rw [Polynomial.IsRoot, hP, Polynomial.eval_finsetSum, ← h0]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_monomial, smul_pow, smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul,
      mul_comm]
  have h0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P <|
    (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono
      (Set.range_subset_iff.2 hroot)
  have h1 : P.coeff 1 = c 1 := by
    rw [hP, Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem 1 (by simp)
      fun k _ hk => by rw [Polynomial.coeff_monomial, if_neg hk], Polynomial.coeff_monomial,
      if_pos rfl]
  simp only [h0, Polynomial.coeff_zero, hc', Nat.choose_one_right, add_tsub_cancel_right] at h1
  rw [mul_comm, ← nsmul_eq_mul, map_nsmul, ← Nat.cast_smul_eq_nsmul K, smul_eq_mul] at h1
  exact hL ((mul_eq_zero.1 h1.symm).resolve_left (Nat.cast_ne_zero.2 n.succ_ne_zero))

/-- The diagonal of a multilinear form is a combination of powers of linear forms from any additive
subgroup that spans the dual space. -/
theorem diagonal_mem_powerSpan [CharZero K] [FiniteDimensional K V]
    (hΛ : Submodule.span K (Λ : Set (Dual K V)) = ⊤) {n : ℕ}
    (f : MultilinearMap K (fun _ : Fin n => V) K) : (fun v => f fun _ => v) ∈ powerSpan Λ n := by
  induction n with
  | zero =>
    have h : (fun v => f fun _ => v) = f 0 • ((0 : Dual K V) : V → K) ^ 0 := by
      funext v
      rw [Pi.smul_apply, pow_zero, Pi.one_apply, smul_eq_mul, mul_one]
      exact congrArg f (Subsingleton.elim _ _)
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, zero_mem _, rfl⟩)
  | succ n ih =>
    let e := finBasis K V
    have h : (fun v => f fun _ => v) =
        ∑ i, (e.coord i : V → K) * fun v => f.curryLeft (e i) fun _ => v := by
      funext v
      have h1 : (f fun _ => v) = f.curryLeft v fun _ => v := by
        rw [MultilinearMap.curryLeft_apply]
        exact congrArg f (funext fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp)
      have h2 := congrArg (fun u => f.curryLeft u fun _ => v) (e.sum_repr v).symm
      simp only [map_sum, map_smul, sum_apply, smul_apply] at h2
      rw [h1, h2, Finset.sum_apply]
      rfl
    rw [h]
    exact sum_mem fun i _ => powerSpan_one_mul_le n
      (Submodule.mul_mem_mul (coe_mem_powerSpan_one hΛ _) (ih _))

end FurtherTheory.GinzburgKazhdan.Generation
