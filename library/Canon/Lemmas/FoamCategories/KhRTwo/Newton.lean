/-
Functions on the subsets of a set whose differences are divisible.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.Ring

/-!
# Newton expansions on subsets

A function on the finite subsets of a set has differences, one for each subset.  We consider the
functions whose difference for `S` is divisible by the power of an element `h` given by the number
of elements of `S`, and expand them by the quotients.

## Main definitions

* `FoamCat.KhRTwo.newton`: the function with given quotients.
* `FoamCat.KhRTwo.newtonMul`: the quotients after multiplication by `h` on the subsets with a given
  element and by zero on the others.

## Main results

* `FoamCat.KhRTwo.newton_injective`, `FoamCat.KhRTwo.newton_newtonMul`.
-/

namespace FoamCat.KhRTwo

variable {C R : Type*} [CommRing R] (h : R)

/-- The function on subsets whose differences are `h ^ |S| * p S`. -/
def newton (p : Finset C → R) (T : Finset C) : R :=
  ∑ S ∈ T.powerset, h ^ S.card * p S

/-- The quotients are determined. -/
theorem newton_injective [IsDomain R] (hh : h ≠ 0) : Function.Injective (newton (C := C) h) := by
  classical
  intro p q hpq
  funext T
  induction T using Finset.strongInduction with
  | H T ih =>
    have hT := congr_fun hpq T
    unfold newton at hT
    rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self T),
      ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self T),
      Finset.sum_congr rfl fun S hS => by
        rw [ih S ((Finset.mem_powerset.1 (Finset.mem_of_mem_erase hS)).ssubset_of_ne
          (Finset.ne_of_mem_erase hS))]] at hT
    exact mul_left_cancel₀ (pow_ne_zero _ hh) (add_right_cancel hT)

/-- The expansion is additive. -/
theorem newton_add (p q : Finset C → R) (T : Finset C) :
    newton h (p + q) T = newton h p T + newton h q T := by
  simp only [newton, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Constants come out of the expansion. -/
theorem newton_smul (a : R) (p : Finset C → R) (T : Finset C) :
    newton h (a • p) T = a * newton h p T := by
  simp only [newton, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => mul_left_comm _ _ _

variable [DecidableEq C]

/-- The expansion of the constant one. -/
theorem newton_single_empty (T : Finset C) : newton h (Pi.single ∅ 1) T = 1 := by
  rw [newton, Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset T) fun S _ hS => by
    rw [Pi.single_eq_of_ne hS, mul_zero], Pi.single_eq_same, Finset.card_empty, pow_zero, one_mul]

/-- The quotients after multiplication by `h` on the subsets with the element `c` and by zero on
the others. -/
def newtonMul (c : C) (p : Finset C → R) (S : Finset C) : R :=
  if c ∈ S then p (S.erase c) + h * p S else 0

/-- **Multiplication by the function of one element.** -/
theorem newton_newtonMul (c : C) (p : Finset C → R) (T : Finset C) :
    newton h (newtonMul h c p) T = if c ∈ T then h * newton h p T else 0 := by
  split_ifs with hc
  · obtain ⟨T, hT, rfl⟩ : ∃ T', c ∉ T' ∧ insert c T' = T :=
      ⟨T.erase c, Finset.notMem_erase c T, Finset.insert_erase hc⟩
    simp only [newton, Finset.sum_powerset_insert hT, mul_add, Finset.mul_sum]
    rw [Finset.sum_eq_zero fun S hS => by
      rw [newtonMul, if_neg fun h => hT (Finset.mem_powerset.1 hS h), mul_zero], zero_add,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hS' : c ∉ S := fun h => hT (Finset.mem_powerset.1 hS h)
    rw [newtonMul, if_pos (Finset.mem_insert_self c S), Finset.erase_insert hS',
      Finset.card_insert_of_notMem hS']
    ring
  · exact Finset.sum_eq_zero fun S hS => by
      rw [newtonMul, if_neg fun h => hc (Finset.mem_powerset.1 hS h), mul_zero]

/-- The quotients of a product of functions of elements. -/
theorem newtonMul_single {c : C} {S : Finset C} (hc : c ∉ S) :
    newtonMul h c (Pi.single S 1) = Pi.single (insert c S) 1 := by
  funext U
  unfold newtonMul
  by_cases hU : U = insert c S
  · have hS : insert c S ≠ S := fun e => hc (Finset.insert_eq_self.1 e)
    rw [hU, if_pos (Finset.mem_insert_self c S), Finset.erase_insert hc, Pi.single_eq_same,
      Pi.single_eq_same, Pi.single_eq_of_ne hS, mul_zero, add_zero]
  · rw [Pi.single_eq_of_ne hU]
    split_ifs with h'
    · have hS : U ≠ S := fun e => hc (e ▸ h')
      rw [Pi.single_eq_of_ne fun e => hU (by rw [← e, Finset.insert_erase h']),
        Pi.single_eq_of_ne hS, mul_zero, add_zero]
    · rfl

end FoamCat.KhRTwo
