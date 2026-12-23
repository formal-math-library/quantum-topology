/-
Functions on the points of a cycle, from their changes along it.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Periodic
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Functions on one cycle

A permutation of `n` points with one cycle goes through all of them in `n` steps.  So a function on
the points is given by its value at one of them and its changes, if these lead back to that value.

## Main result

* `KnotContact.Cord.exists_apply_eq`.
-/

namespace KnotContact.Cord

variable {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : ∀ i j, σ.SameCycle i j) {k : Fin n}

include hσ

/-- The cycle has `n` points. -/
theorem iterate_eq_iff {i j : ℕ} : σ^[i] k = σ^[j] k ↔ i ≡ j [MOD n] := by
  have h : σ.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
    ⟨by simp, fun i _ j _ => hσ i j⟩
  simpa [Equiv.Perm.iterate_eq_pow] using
    h.pow_apply_eq_pow_apply (Finset.mem_univ k) (m := i) (n := j)

/-- The first `n` steps go through all points. -/
theorem bijective_iterate : Function.Bijective fun i : Fin n => σ^[i] k :=
  Finite.injective_iff_bijective.1 fun i j h =>
    Fin.ext (((iterate_eq_iff hσ).1 h).eq_of_lt_of_lt i.isLt j.isLt)

/-- Products along the cycle. -/
theorem prod_iterate {A : Type*} [CommMonoid A] {γ : Fin n → A} :
    ∏ i ∈ Finset.range n, γ (σ^[i] k) = ∏ i, γ i := by
  rw [← Fin.prod_univ_eq_prod_range fun i => γ (σ^[i] k)]
  exact (bijective_iterate hσ).prod_comp γ

/-- **Functions on one cycle** from their changes. -/
theorem exists_apply_eq {A : Type*} {f : Fin n → A → A} {P : ℕ → A}
    (hP : ∀ j, P (j + 1) = f (σ^[j] k) (P j)) (h : P n = P 0) :
    ∃ g : Fin n → A, (∀ j, g (σ^[j] k) = P j) ∧ ∀ i, g (σ i) = f i (g i) := by
  have hn j : P (j + n) = P j := by
    induction j with
    | zero => rwa [zero_add]
    | succ j ih =>
      rw [add_right_comm, hP, hP, ih, (iterate_eq_iff hσ).2 (Nat.add_modEq_right (a := j) (n := n))]
  choose a ha using (bijective_iterate hσ (k := k)).surjective
  have hP' (j) : P (a (σ^[j] k)) = P j := by
    rw [← Function.Periodic.map_mod_nat hn, ← Function.Periodic.map_mod_nat hn j]
    exact congrArg P ((iterate_eq_iff hσ).1 (ha _))
  refine ⟨fun i => P (a i), hP', fun i => ?_⟩
  obtain ⟨j, rfl⟩ := (bijective_iterate hσ (k := k)).surjective i
  beta_reduce
  rw [← Function.iterate_succ_apply' σ, hP', hP', hP]

end KnotContact.Cord
