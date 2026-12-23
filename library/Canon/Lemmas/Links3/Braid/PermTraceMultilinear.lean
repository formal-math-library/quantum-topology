import Mathlib.LinearAlgebra.Multilinear.Basic
import Canon.Lemmas.InvariantTheory.PermTrace

/-!
# Trace monomials as multilinear maps

The trace monomial of a permutation, the product over its cycles of the values of a trace at the
products of the labels along the cycle, is linear in every label.

## Main definition

* `Published3.permTraceMultilinear τ hτ σ`: the trace monomial of `σ` as a multilinear map.
-/

namespace Published3

open InvariantTheory Function

variable {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
variable {α : Type*} [Fintype α]

omit [Fintype α] in
/-- The product along part of an orbit does not change with a label that it does not meet. -/
theorem orbitProd_update_of_ne {M : Type*} [Monoid M] [DecidableEq α] (σ : Equiv.Perm α)
    (x : α → M) (i : α) (a : M) (c : α) (m : ℕ) (h : ∀ j < m, σ^[j] c ≠ i) :
    orbitProd σ (update x i a) m c = orbitProd σ x m c := by
  unfold orbitProd
  refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
  exact update_of_ne (h j (List.mem_range.mp hj)) a x

/-- The trace monomial as a function of one label: there is a label `r` and a scalar `c`, given by
the other labels, such that the label `a` at `i` has the value `τ (a r) c`. -/
theorem exists_permTrace_update [DecidableEq α] (τ : A →ₗ[k] k) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (σ : Equiv.Perm α) (x : α → A) (i : α) :
    ∃ (r : A) (c : k), ∀ a, permTrace τ hτ σ (update x i a) = τ (a * r) * c := by
  classical
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (minimalPeriod_perm_pos σ i).ne'
  refine ⟨orbitProd σ x p (σ i), ∏ q ∈ Finset.univ.erase (Quotient.mk (cycleSetoid σ) i),
    Quotient.lift (cycleTrace τ σ x) (fun _ _ h => cycleTrace_congr τ hτ σ x h) q, fun a => ?_⟩
  unfold permTrace
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (Quotient.mk (cycleSetoid σ) i))]
  congr 1
  · change cycleTrace τ σ (update x i a) i = _
    rw [cycleTrace, hp, Nat.succ_eq_add_one, orbitProd_succ', update_self,
      orbitProd_update_of_ne σ x i a (σ i) p]
    intro j hj hji
    have h1 : σ^[j + 1] i = i := by rwa [iterate_succ_apply]
    have h2 := IsPeriodicPt.minimalPeriod_le (Nat.succ_pos j) h1
    omega
  · refine Finset.prod_congr rfl fun q hq => ?_
    induction q using Quotient.inductionOn with
    | h c =>
      change cycleTrace τ σ (update x i a) c = cycleTrace τ σ x c
      have hne : Quotient.mk (cycleSetoid σ) c ≠ Quotient.mk (cycleSetoid σ) i :=
        Finset.ne_of_mem_erase hq
      unfold cycleTrace
      rw [orbitProd_update_of_ne]
      intro j _ hji
      exact hne (Quotient.sound ((sameCycle_iff_exists_iterate σ c i).mpr ⟨j, hji⟩))

/-- The trace monomial of the permutation `σ` for the trace `τ`, as a multilinear map in the
labels. -/
noncomputable def permTraceMultilinear (τ : A →ₗ[k] k) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (σ : Equiv.Perm α) : MultilinearMap k (fun _ : α => A) k where
  toFun x := permTrace τ hτ σ x
  map_update_add' x i a b := by
    obtain ⟨r, c, h⟩ := exists_permTrace_update τ hτ σ x i
    rw [h, h, h, add_mul, map_add, add_mul]
  map_update_smul' x i t a := by
    obtain ⟨r, c, h⟩ := exists_permTrace_update τ hτ σ x i
    rw [h, h, smul_mul_assoc, map_smul, smul_mul_assoc]

end Published3
