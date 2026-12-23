/-
Sums over increasing tuples for all orders of a finite set.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Fintype

/-!
# Increasing tuples for all orders

A sum over the tuples of different elements of a finite set can be taken over the increasing tuples
for all orders of the set: each tuple is increasing for the same number of orders.

## Main statement

* `Published2.Links.Triangulation.factorial_mul_sum_strictMono`
-/

open Equiv
open scoped Nat

namespace Published2.Links.Triangulation

variable {V : Type*} {n k : ℕ}

/-- Exactly one reordering of a tuple of different numbers is increasing. -/
theorem existsUnique_strictMono {h : Fin k → Fin n} (hh : Function.Injective h) :
    ∃! π : Perm (Fin k), StrictMono (h ∘ π) :=
  ⟨Tuple.sort h, (Tuple.monotone_sort h).strictMono_of_injective (hh.comp (Tuple.sort h).injective),
    fun _ hπ => Equiv.ext fun i =>
      hh (congrFun (Tuple.unique_monotone hπ.monotone (Tuple.monotone_sort h)) i)⟩

variable [Fintype V] [DecidableEq V]

open Classical in
/-- A tuple of different elements is increasing for as many orders as each of its reorderings. -/
theorem sum_strictMono_comp {g : Fin k → V} (hg : Function.Injective g) (π : Perm (Fin k)) :
    ∑ e : Fin n ≃ V, (if StrictMono (e.symm ∘ g ∘ π) then (1 : ℝ) else 0) =
      ∑ e : Fin n ≃ V, if StrictMono (e.symm ∘ g) then 1 else 0 := by
  let σ : Perm V := π.viaFintypeEmbedding ⟨g, hg⟩
  have hσ : σ ∘ g = g ∘ π := funext fun i => π.viaFintypeEmbedding_apply_image ⟨g, hg⟩ i
  refine Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl _) σ.symm) _ _ fun e => ?_
  have h : (Equiv.equivCongr (Equiv.refl _) σ.symm e).symm ∘ g = e.symm ∘ g ∘ π := by
    rw [← hσ]
    rfl
  rw [h]

/-- **Increasing tuples for all orders.**  For a function of tuples that vanishes unless all entries
are different, the sum over all tuples can be taken over the increasing tuples for all orders. -/
theorem factorial_mul_sum_strictMono (hn : Fintype.card V = n) {F : (Fin k → V) → ℝ}
    (hF : ∀ g, ¬ Function.Injective g → F g = 0) :
    (k ! : ℝ) * ∑ e : Fin n ≃ V, ∑ f : {f : Fin k → Fin n // StrictMono f}, F (e ∘ f.1) =
      (n ! : ℝ) * ∑ g, F g := by
  classical
  have h1 : ∀ e : Fin n ≃ V, ∑ f : {f : Fin k → Fin n // StrictMono f}, F (e ∘ f.1) =
      ∑ g, F g * if StrictMono (e.symm ∘ g) then 1 else 0 := fun e => by
    rw [← Finset.sum_subtype (Finset.univ.filter StrictMono) (by simp)
      fun f : Fin k → Fin n => F (e ∘ f), Finset.sum_filter]
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) e) _ _ fun f => ?_
    have h : e.symm ∘ Equiv.arrowCongr (Equiv.refl _) e f = f :=
      funext fun i => e.symm_apply_apply (f i)
    rw [h, mul_ite, mul_one, mul_zero]
    rfl
  have h2 : ∀ g, F g * ((k ! : ℝ) * ∑ e : Fin n ≃ V, if StrictMono (e.symm ∘ g) then 1 else 0) =
      F g * n ! := fun g => by
    by_cases hg : Function.Injective g
    · have h3 (e : Fin n ≃ V) :
          ∑ π : Perm (Fin k), (if StrictMono (e.symm ∘ g ∘ π) then (1 : ℝ) else 0) = 1 := by
        obtain ⟨π, hπ, hu⟩ := existsUnique_strictMono (e.symm.injective.comp hg)
        exact (Finset.sum_eq_single π (fun π' _ hne => if_neg fun h => hne (hu π' h))
          fun h => (h (Finset.mem_univ π)).elim).trans (if_pos hπ)
      have h4 := Finset.sum_congr rfl fun (π : Perm (Fin k)) (_ : π ∈ Finset.univ) =>
        sum_strictMono_comp (n := n) hg π
      rw [Finset.sum_comm, Finset.sum_congr rfl fun e _ => h3 e, Finset.sum_const,
        Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        Fintype.card_equiv (Fintype.equivFinOfCardEq hn).symm, Fintype.card_fin, nsmul_eq_mul,
        nsmul_eq_mul, mul_one] at h4
      rw [h4]
    · rw [hF g hg, zero_mul, zero_mul]
  simp only [h1]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.mul_sum, mul_left_comm, h2, mul_comm]

end Published2.Links.Triangulation
