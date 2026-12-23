import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finsupp.SMul

/-!
# Multilinear expansion over the terms of finitely supported combinations

For a finite family of finitely supported combinations `c ℓ` and a function `f` of the
selections of one term from each, the sum of the products of the selected coefficients times the
values of `f` is additive and homogeneous in each combination, reduces to one term for
combinations with one term, and can be taken over any sets containing the supports.
-/

namespace Jacobi

namespace LabelSum

open Finset

variable {ι Y k M : Type*} [Fintype ι] [DecidableEq ι] [CommRing k]
  [AddCommGroup M] [Module k M]

/-- The sum over the selections of one term from each support can be taken over the selections
from any larger sets. -/
theorem sum_eq_of_subset (c : ι → Y →₀ k) (f : (ι → Y) → M) (s : ι → Finset Y)
    (hs : ∀ ℓ, (c ℓ).support ⊆ s ℓ) :
    ∑ i ∈ Fintype.piFinset fun ℓ => (c ℓ).support, (∏ ℓ, c ℓ (i ℓ)) • f i
      = ∑ i ∈ Fintype.piFinset s, (∏ ℓ, c ℓ (i ℓ)) • f i := by
  refine Finset.sum_subset (Fintype.piFinset_subset _ _ hs) fun i _ hi => ?_
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, i ℓ ∉ (c ℓ).support :=
    not_forall.mp fun h => hi (Fintype.mem_piFinset.mpr h)
  have h0 : ∏ ℓ, c ℓ (i ℓ) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ℓ) (Finsupp.notMem_support_iff.mp hℓ)
  rw [h0, zero_smul]

/-- With finitely many variables the sum is over all selections. -/
theorem sum_eq_univ [Fintype Y] (c : ι → Y →₀ k) (f : (ι → Y) → M) :
    ∑ i ∈ Fintype.piFinset fun ℓ => (c ℓ).support, (∏ ℓ, c ℓ (i ℓ)) • f i
      = ∑ i : ι → Y, (∏ ℓ, c ℓ (i ℓ)) • f i := by
  rw [sum_eq_of_subset c f (fun _ => Finset.univ) fun _ => Finset.subset_univ _,
    Fintype.piFinset_univ]

/-- The selections from the supports of combinations with one term, with coefficients that are
not zero: there is exactly one. -/
theorem piFinset_support_single (y : ι → Y) (a : ι → k) (ha : ∀ ℓ, a ℓ ≠ 0) :
    (Fintype.piFinset fun ℓ => (Finsupp.single (y ℓ) (a ℓ)).support) = {y} := by
  have : (fun ℓ => (Finsupp.single (y ℓ) (a ℓ)).support) = fun ℓ => {y ℓ} :=
    funext fun ℓ => Finsupp.support_single _ (ha ℓ)
  rw [this, Fintype.piFinset_singleton]

/-- Combinations with one term each: the sum has one term. -/
theorem sum_single (y : ι → Y) (a : ι → k) (f : (ι → Y) → M) :
    ∑ i ∈ Fintype.piFinset fun ℓ => (Finsupp.single (y ℓ) (a ℓ)).support,
        (∏ ℓ, Finsupp.single (y ℓ) (a ℓ) (i ℓ)) • f i
      = (∏ ℓ, a ℓ) • f y := by
  rw [sum_eq_of_subset (fun ℓ => Finsupp.single (y ℓ) (a ℓ)) f (fun ℓ => {y ℓ})
    fun ℓ => Finsupp.support_single_subset, Fintype.piFinset_singleton, Finset.sum_singleton]
  simp

/-- The product of the selected coefficients when one combination has been replaced. -/
theorem prod_update (c : ι → Y →₀ k) (ℓ₀ : ι) (w : Y →₀ k) (i : ι → Y) :
    ∏ ℓ, Function.update c ℓ₀ w ℓ (i ℓ)
      = w (i ℓ₀) * ∏ ℓ ∈ Finset.univ.erase ℓ₀, c ℓ (i ℓ) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ₀), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun ℓ hℓ => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hℓ)]

/-- The sum is additive in each combination. -/
theorem sum_update_add (c : ι → Y →₀ k) (ℓ₀ : ι) (u v : Y →₀ k) (f : (ι → Y) → M) :
    ∑ i ∈ Fintype.piFinset fun ℓ => (Function.update c ℓ₀ (u + v) ℓ).support,
        (∏ ℓ, Function.update c ℓ₀ (u + v) ℓ (i ℓ)) • f i
      = ∑ i ∈ Fintype.piFinset fun ℓ => (Function.update c ℓ₀ u ℓ).support,
          (∏ ℓ, Function.update c ℓ₀ u ℓ (i ℓ)) • f i
        + ∑ i ∈ Fintype.piFinset fun ℓ => (Function.update c ℓ₀ v ℓ).support,
          (∏ ℓ, Function.update c ℓ₀ v ℓ (i ℓ)) • f i := by
  classical
  set s : ι → Finset Y := Function.update (fun ℓ => (c ℓ).support) ℓ₀ (u.support ∪ v.support)
  have hs : ∀ (w : Y →₀ k), w.support ⊆ u.support ∪ v.support →
      ∀ ℓ, (Function.update c ℓ₀ w ℓ).support ⊆ s ℓ := by
    intro w hw ℓ
    by_cases h : ℓ = ℓ₀
    · subst h
      simpa [s] using hw
    · simp [s, h]
  rw [sum_eq_of_subset _ f s (hs (u + v) Finsupp.support_add),
    sum_eq_of_subset _ f s (hs u Finset.subset_union_left),
    sum_eq_of_subset _ f s (hs v Finset.subset_union_right), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [prod_update, prod_update, prod_update, Finsupp.add_apply, add_mul, add_smul]

/-- The sum is homogeneous in each combination. -/
theorem sum_update_smul (c : ι → Y →₀ k) (ℓ₀ : ι) (a : k) (u : Y →₀ k) (f : (ι → Y) → M) :
    ∑ i ∈ Fintype.piFinset fun ℓ => (Function.update c ℓ₀ (a • u) ℓ).support,
        (∏ ℓ, Function.update c ℓ₀ (a • u) ℓ (i ℓ)) • f i
      = a • ∑ i ∈ Fintype.piFinset fun ℓ => (Function.update c ℓ₀ u ℓ).support,
          (∏ ℓ, Function.update c ℓ₀ u ℓ (i ℓ)) • f i := by
  classical
  set s : ι → Finset Y := Function.update (fun ℓ => (c ℓ).support) ℓ₀ u.support
  have hs : ∀ (w : Y →₀ k), w.support ⊆ u.support →
      ∀ ℓ, (Function.update c ℓ₀ w ℓ).support ⊆ s ℓ := by
    intro w hw ℓ
    by_cases h : ℓ = ℓ₀
    · subst h
      simpa [s] using hw
    · simp [s, h]
  rw [sum_eq_of_subset _ f s (hs (a • u) Finsupp.support_smul),
    sum_eq_of_subset _ f s (hs u subset_rfl), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [prod_update, prod_update, Finsupp.smul_apply, smul_eq_mul, mul_assoc, mul_smul]

/-- The sum of the products of the selected coefficients is the product of the sums of the
coefficients of the combinations. -/
theorem sum_prod (c : ι → Y →₀ k) :
    ∑ i ∈ Fintype.piFinset fun ℓ => (c ℓ).support, ∏ ℓ, c ℓ (i ℓ)
      = ∏ ℓ, ∑ y ∈ (c ℓ).support, c ℓ y :=
  (Finset.prod_univ_sum (fun ℓ => (c ℓ).support) fun ℓ y => c ℓ y).symm

/-- A sum over the selections of one of two variables for each of two legs has four terms. -/
theorem sum_two_bool {N : Type*} [AddCommMonoid N] (e : ι ≃ Fin 2) (F : (ι → Bool) → N) :
    ∑ i : ι → Bool, F i
      = F (fun ℓ => ![true, true] (e ℓ)) + F (fun ℓ => ![true, false] (e ℓ))
        + F (fun ℓ => ![false, true] (e ℓ)) + F (fun ℓ => ![false, false] (e ℓ)) := by
  have h1 : ∑ i : ι → Bool, F i = ∑ j : Fin 2 → Bool, F (fun ℓ => j (e ℓ)) :=
    Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ fun i => by
      congr 1
      funext ℓ
      simp [Equiv.arrowCongr]
  have h2 : ∑ j : Fin 2 → Bool, F (fun ℓ => j (e ℓ))
      = ∑ p : Bool × Bool, F (fun ℓ => ![p.1, p.2] (e ℓ)) :=
    Fintype.sum_equiv (piFinTwoEquiv fun _ => Bool) _ _ fun j => by
      congr 1
      funext ℓ
      generalize e ℓ = m
      fin_cases m <;> rfl
  rw [h1, h2, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
    ← add_assoc]

/-- A sum over the selections of one of two variables for a single leg has two terms. -/
theorem sum_one_bool {N : Type*} [AddCommMonoid N] (e : ι ≃ Unit) (F : (ι → Bool) → N) :
    ∑ i : ι → Bool, F i = F (fun _ => true) + F (fun _ => false) := by
  have : Unique ι := e.unique
  have h : ∑ i : ι → Bool, F i = ∑ b : Bool, F fun _ => b :=
    Fintype.sum_equiv (Equiv.funUnique ι Bool) _ _ fun i => by
      congr 1
      funext ℓ
      rw [Equiv.funUnique_apply, Subsingleton.elim ℓ default]
  rw [h, Fintype.sum_bool]

end LabelSum

end Jacobi
