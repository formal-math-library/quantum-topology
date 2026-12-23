import Canon.Lemmas.Cluster.ExchangeType
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Mutations at vertices without arrows between them

Mutations at vertices without arrows between them act on the quiver as one substitution in its
form.  A matrix may carry a rest `S` that does not see the mutated vertices, as twice the matrix
carries the half arrows along the sides of a triangle.

## Main statements

* `GarsideBaxter.DonaldsonThomas.Involution.two_mul_foldl_matrixMutation`: the substitution.
-/

open Cluster Finset

namespace GarsideBaxter.DonaldsonThomas.Involution

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The vertices of the list have no arrows between them. -/
def IsIndependent (M : Matrix I I ℤ) (ks : List I) : Prop :=
  ks.Nodup ∧ ∀ k ∈ ks, ∀ l ∈ ks, M k l = 0

omit [Fintype I] in
/-- The mutation at one of the vertices keeps the rows of the others. -/
theorem matrixMutation_row {M : Matrix I I ℤ} {k l : I} (hkl : M k l = 0) (hlk : M l k = 0)
    (hne : l ≠ k) (j : I) : matrixMutation id M k l j = M l j := by
  rcases eq_or_ne j k with rfl | hj
  · rw [matrixMutation_of_eq id M j l j (.inr rfl), hlk, neg_zero]
  · rw [matrixMutation_of_ne id M k l j hne hj, hlk]
    simp

omit [Fintype I] in
/-- The rest of an independent list is independent after the first mutation. -/
theorem IsIndependent.tail {M : Matrix I I ℤ} {k : I} {ks : List I}
    (h : IsIndependent M (k :: ks)) : IsIndependent (matrixMutation id M k) ks := by
  refine ⟨(List.nodup_cons.1 h.1).2, fun a ha b hb => ?_⟩
  rw [matrixMutation_row (h.2 k List.mem_cons_self a (List.mem_cons_of_mem _ ha))
    (h.2 a (List.mem_cons_of_mem _ ha) k List.mem_cons_self)
    (fun e => (List.nodup_cons.1 h.1).1 (e ▸ ha))]
  exact h.2 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)

omit [Fintype I] in
/-- The first mutation keeps the rows of the rest of an independent list. -/
theorem IsIndependent.row {M : Matrix I I ℤ} {k : I} {ks : List I}
    (h : IsIndependent M (k :: ks)) {a : I} (ha : a ∈ ks) (j : I) :
    matrixMutation id M k a j = M a j :=
  matrixMutation_row (h.2 k List.mem_cons_self a (List.mem_cons_of_mem _ ha))
    (h.2 a (List.mem_cons_of_mem _ ha) k List.mem_cons_self)
    (fun e => (List.nodup_cons.1 h.1).1 (e ▸ ha)) j

/-- The substitution of a set of mutations: the value at a mutated vertex becomes the sum over
the arrows out of it less itself. -/
def pullback (M : Matrix I I ℤ) (ks : List I) : (I → ℤ) →+ (I → ℤ) :=
  AddMonoidHom.mk' (fun f i => if i ∈ ks then (∑ j, max (M i j) 0 * f j) - f i else f i)
    fun f g => funext fun i => by
      by_cases h : i ∈ ks
      · simp [h, mul_add, sum_add_distrib]
        ring
      · simp [h]

/-- The substitution, place by place. -/
theorem pullback_apply (M : Matrix I I ℤ) (ks : List I) (f : I → ℤ) (i : I) :
    pullback M ks f i = if i ∈ ks then (∑ j, max (M i j) 0 * f j) - f i else f i :=
  rfl

/-- The substitution of a list is composed of those of its head and its tail. -/
theorem pullback_cons {M : Matrix I I ℤ} {k : I} {ks : List I} (h : IsIndependent M (k :: ks))
    (f : I → ℤ) :
    pullback M [k] (pullback (matrixMutation id M k) ks f) = pullback M (k :: ks) f := by
  have hk : k ∉ ks := (List.nodup_cons.1 h.1).1
  funext i
  simp only [pullback_apply, List.mem_cons, List.not_mem_nil, or_false]
  by_cases hi : i = k
  · subst hi
    simp only [true_or, if_true, if_neg hk]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ ks
    · simp [h.2 i List.mem_cons_self j (List.mem_cons_of_mem _ hj)]
    · rw [if_neg hj]
  · simp only [hi, false_or, if_false]
    split_ifs with h'
    · simp only [h.row h']
    · rfl

omit [DecidableEq I] in
/-- A form is determined by its values at the unit vectors. -/
theorem sum_single_mul (f : I → ℤ) [DecidableEq I] (i : I) :
    ∑ j, f j * (Pi.single i 1 : I → ℤ) j = f i := by
  simp [Pi.single_apply]

/-- The substitution of one mutation at a unit vector. -/
theorem pullback_single {M : Matrix I I ℤ} (k i : I) :
    pullback M [k] (Pi.single i 1) =
      if i = k then (max (M k k) 0 - 1) • Pi.single k 1
      else Pi.single i 1 + max (M k i) 0 • Pi.single k 1 := by
  funext a
  simp only [pullback_apply, List.mem_singleton, sum_single_mul]
  by_cases hi : i = k <;> by_cases ha : a = k <;>
    simp_all [Pi.single_apply, eq_comm]

/-- One mutation is a substitution in the form. -/
theorem two_mul_matrixMutation {M S : Matrix I I ℤ} (B : (I → ℤ) →+ (I → ℤ) →+ ℤ)
    (hskew : ∀ i j, M i j = -M j i) {k : I} (hS : ∀ i, S i k = 0 ∧ S k i = 0)
    (hB : ∀ i j, 2 * M i j + S i j = B (Pi.single i 1) (Pi.single j 1)) (i j : I) :
    2 * matrixMutation id M k i j + S i j =
      B (pullback M [k] (Pi.single i 1)) (pullback M [k] (Pi.single j 1)) := by
  have hkk : M k k = 0 := by have := hskew k k; omega
  rw [pullback_single, pullback_single, hkk]
  simp only [max_self, zero_sub, neg_one_zsmul]
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst hi hj
    rw [matrixMutation_of_eq id M j j j (.inl rfl), if_pos rfl]
    simp only [map_neg, AddMonoidHom.neg_apply, ← hB, hkk, (hS j).1]
    ring
  · subst hi
    rw [matrixMutation_of_eq id M i i j (.inl rfl)]
    simp only [if_pos, hj, if_false, map_add, map_zsmul, map_neg, AddMonoidHom.neg_apply, ← hB,
      hkk, (hS i).1, (hS j).2, smul_eq_mul]
    ring
  · subst hj
    rw [matrixMutation_of_eq id M j i j (.inr rfl)]
    simp only [if_pos, hi, if_false, map_add, map_zsmul, map_neg, AddMonoidHom.add_apply,
      AddMonoidHom.zsmul_apply, ← hB, hkk, (hS i).1, (hS j).1, smul_eq_mul]
    ring
  · rw [matrixMutation_of_ne id M k i j hi hj]
    simp only [hi, hj, if_false, map_add, map_zsmul, AddMonoidHom.add_apply,
      AddMonoidHom.zsmul_apply, ← hB, hkk, (hS i).1, (hS j).2, (hS k).1, smul_eq_mul, id,
      hskew k i]
    linear_combination (2 * M k j) * max_zero_sub_max_neg_zero (M i k) -
      (2 * M i k) * max_zero_sub_max_neg_zero (M k j)

/-- **Independent mutations are a substitution in the form.** -/
theorem two_mul_foldl_matrixMutation {S : Matrix I I ℤ} :
    ∀ {ks : List I} {M : Matrix I I ℤ} (B : (I → ℤ) →+ (I → ℤ) →+ ℤ),
      (∀ i j, M i j = -M j i) → IsIndependent M ks →
      (∀ k ∈ ks, ∀ i, S i k = 0 ∧ S k i = 0) →
      (∀ i j, 2 * M i j + S i j = B (Pi.single i 1) (Pi.single j 1)) → ∀ i j,
      2 * ks.foldl (matrixMutation id) M i j + S i j =
        B (pullback M ks (Pi.single i 1)) (pullback M ks (Pi.single j 1)) := by
  intro ks
  induction ks with
  | nil =>
    intro M B _ _ _ hB i j
    have e : ∀ f, pullback M [] f = f := fun f => funext fun a => by simp [pullback_apply]
    rw [List.foldl_nil, e, e, hB]
  | cons k ks ih =>
    intro M B hskew h hS hB i j
    rw [List.foldl_cons, ← pullback_cons h, ← pullback_cons h]
    exact ih ((AddMonoidHom.compHom' (pullback M [k])).comp (B.comp (pullback M [k])))
      (fun a b => matrixMutation_apply_eq_neg M hskew k a b) h.tail
      (fun a ha => hS a (List.mem_cons_of_mem _ ha))
      (fun a b => two_mul_matrixMutation B hskew (hS k List.mem_cons_self) hB a b) i j

end GarsideBaxter.DonaldsonThomas.Involution
