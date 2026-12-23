import Canon.Lemmas.InvariantTheory.PermTrace
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Factorial.Cast

/-!
# Alternating sums of trace monomials

For a function `t` on a monoid with `t (a * b) = t (b * a)` and labels `s` on a finite type, the
alternating sum of the trace monomials of all permutations. Splitting off one point expresses it
through the sums on one point fewer, so it can be evaluated when `t 1` is a natural number and all
labels but one are `1`.

## Main definitions

* `InvariantTheory.altTrace`: the alternating sum.

## Main results

* `InvariantTheory.altTrace_option`: splitting off a point.
* `InvariantTheory.altTrace_one`, `InvariantTheory.altTrace_update_one`: the two evaluations.
* `InvariantTheory.altTrace_eq_zero_of_mul`: a product formula for the sums on `n` points implies
  that the sum on `n + 1` points vanishes.
-/

namespace InvariantTheory

open Equiv Function Nat

universe u u' v w

variable {M : Type v} [Monoid M] {B : Type w} [CommRing B] (t : M → B)
  (ht : ∀ a b, t (a * b) = t (b * a))
variable {α : Type u} [Fintype α] [DecidableEq α] {β : Type u'} [Fintype β] [DecidableEq β]

/-- The alternating sum of the trace monomials of the permutations of `α` with labels `s`. -/
noncomputable def altTrace (s : α → M) : B :=
  ∑ π : Perm α, ((Perm.sign π : ℤ) : B) * permTrace t ht π s

/-- Relabelling the points does not change the alternating sum. -/
theorem altTrace_relabel (e : α ≃ β) (s : β → M) :
    altTrace t ht s = altTrace t ht (s ∘ e) := by
  refine (Fintype.sum_equiv e.permCongr _ _ fun π => ?_).symm
  rw [permTrace_relabel, Perm.sign_permCongr]

/-- **Splitting off a point**: either it is fixed, or it is merged into the point before it. -/
theorem altTrace_option (s : Option α → M) :
    altTrace t ht s = t (s none) * altTrace t ht (s ∘ some) -
      ∑ a, altTrace t ht (update (s ∘ some) a (s (some a) * s none)) := by
  let δ := (Perm.decomposeOption (α := α)).symm
  have hr : ∀ i e, (δ (i, e)).removeNone = e := fun i e =>
    congrArg Prod.snd (Perm.decomposeOption.apply_symm_apply (i, e))
  have hfix : ∀ e : Perm α, ((Perm.sign (δ (none, e)) : ℤ) : B) * permTrace t ht (δ (none, e)) s =
      t (s none) * (((Perm.sign e : ℤ) : B) * permTrace t ht e (s ∘ some)) := by
    intro e
    rw [permTrace_option_fixed t ht _ _ (by simp [δ]), hr, Perm.decomposeOption_symm_sign]
    ring
  have hmerge : ∀ (e : Perm α) (a : α),
      ((Perm.sign (δ (some (e a), e)) : ℤ) : B) * permTrace t ht (δ (some (e a), e)) s =
      -(((Perm.sign e : ℤ) : B) *
        permTrace t ht e (update (s ∘ some) a (s (some a) * s none))) := by
    intro e a
    rw [permTrace_option_merge t ht _ _ (a := a) (by simp [δ]), hr]
    have hsgn : Perm.sign (δ (some (e a), e)) = -Perm.sign e := by
      simp [δ, Perm.sign_mul, Perm.sign_swap (show (none : Option α) ≠ some (e a) by simp)]
    rw [hsgn]
    push_cast
    ring
  unfold altTrace
  rw [← δ.sum_comp, Fintype.sum_prod_type_right]
  simp only [Fintype.sum_option, Finset.sum_add_distrib, hfix, ← Finset.mul_sum]
  rw [sub_eq_add_neg, Finset.sum_comm (s := (Finset.univ : Finset α)), ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun e _ => ?_)
  rw [← Equiv.sum_comp e, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => hmerge e a

/-- Splitting off a point labelled `1` multiplies by `t 1` minus the number of the other
points. -/
theorem altTrace_option_of_eq_one {s : Option α → M} (hs : s none = 1) :
    altTrace t ht s = (t 1 - Fintype.card α) * altTrace t ht (s ∘ some) := by
  have h : ∀ a, update (s ∘ some) a (s (some a) * s none) = s ∘ some := fun a => by
    rw [hs, mul_one]
    exact update_eq_self a _
  rw [altTrace_option, hs]
  have hsum : (∑ a, altTrace t ht (update (s ∘ some) a (s (some a) * 1))) =
      (Fintype.card α : B) * altTrace t ht (s ∘ some) := by
    rw [← hs]
    simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum]
  ring

/-- With all labels `1` and `t 1 = N` the alternating sum is a falling factorial of `N`. -/
theorem altTrace_one {N : ℕ} (h1 : t 1 = (N : B)) :
    ∀ k, k ≤ N → altTrace t ht (fun _ : Fin k => (1 : M)) = (N.descFactorial k : B)
  | 0, _ => by
    rw [altTrace, Fintype.sum_unique, permTrace_of_isEmpty,
      Subsingleton.elim (default : Perm (Fin 0)) 1, map_one]
    simp
  | k + 1, hk => by
    rw [altTrace_relabel t ht (finSuccEquiv k).symm, altTrace_option_of_eq_one t ht rfl, h1,
      Fintype.card_fin, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega)]
    exact congrArg _ (altTrace_one h1 k (Nat.le_of_succ_le hk))

/-- With all labels `1` but one, `t 1 = N`, the alternating sum on `k + 1` points is the value of
`t` at that label times a falling factorial of `N - 1`. -/
theorem altTrace_update_one {N : ℕ} (h1 : t 1 = (N : B)) (x : M) :
    ∀ k, k < N → ∀ a : Fin (k + 1), altTrace t ht (update (fun _ => (1 : M)) a x) =
      t x * ((N - 1).descFactorial k : B)
  | 0, _, a => by
    obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) a 0
    rw [altTrace_relabel t ht (finSuccEquiv 0).symm, altTrace_option]
    simp [altTrace, Subsingleton.elim (default : Perm (Fin 0)) 1, permTrace_of_isEmpty]
  | k + 1, hk, a => by
    obtain ⟨b, hb⟩ := exists_ne a
    rw [altTrace_relabel t ht (finSuccEquiv' b).symm,
      altTrace_option_of_eq_one t ht (by simp [update_of_ne hb])]
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hb.symm
    have hs : (update (fun _ : Fin (k + 2) => (1 : M)) (b.succAbove a') x ∘
        (finSuccEquiv' b).symm) ∘ some = update (fun _ => (1 : M)) a' x := by
      funext i
      by_cases hi : i = a'
      · simp [hi]
      · simp [hi]
    rw [hs, altTrace_update_one h1 x k (Nat.lt_of_succ_lt hk) a', h1, Fintype.card_fin,
      Nat.descFactorial_succ, Nat.cast_mul, show N - 1 - k = N - (k + 1) by omega,
      Nat.cast_sub (by omega)]
    ring

/-- If the alternating sums on `n` points multiply by multiplying the labels along every
matching, and `t 1 = n` with `(n - 1)!` cancellable, the alternating sums on `n + 1` points
vanish. -/
theorem altTrace_eq_zero_of_mul {n : ℕ} (hn : 0 < n) (h1 : t 1 = (n : B))
    (hunit : IsUnit ((n - 1)! : B))
    (hmul : ∀ g g' : Fin n → M, altTrace t ht g * altTrace t ht g' =
      ∑ τ : Perm (Fin n), altTrace t ht fun i => g i * g' (τ i))
    (s : Option (Fin n) → M) : altTrace t ht s = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hD := altTrace_update_one t ht h1 (s none) m (Nat.lt_succ_self m) 0
  rw [Nat.add_sub_cancel, Nat.descFactorial_self] at hD
  have key := hmul (s ∘ some) (update (fun _ => (1 : M)) 0 (s none))
  rw [hD] at key
  -- group the permutations by the point sent to `0`
  have hprod : ∀ τ : Perm (Fin (m + 1)),
      (fun i => (s ∘ some) i * update (fun _ => (1 : M)) 0 (s none) (τ i)) =
        update (s ∘ some) (τ.symm 0) (s (some (τ.symm 0)) * s none) := by
    intro τ
    funext i
    by_cases hi : i = τ.symm 0
    · subst hi
      simp
    · rw [update_of_ne hi, update_of_ne fun h => hi (by rw [← h, symm_apply_apply]), mul_one]
  simp only [hprod] at key
  have hsum : ∀ F : Fin (m + 1) → B,
      ∑ τ : Perm (Fin (m + 1)), F (τ.symm 0) = (m ! : B) * ∑ a, F a := by
    intro F
    rw [← Equiv.sum_comp (Equiv.inv (Perm (Fin (m + 1)))),
      ← (Perm.decomposeFin (n := m)).symm.sum_comp,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Perm.inv_def, Fintype.card_perm, Perm.decomposeFin_symm_apply_zero]
  rw [hsum fun a => altTrace t ht (update (s ∘ some) a (s (some a) * s none))] at key
  rw [altTrace_option]
  simp only [Nat.add_sub_cancel] at hunit
  refine (IsUnit.mul_right_eq_zero hunit).1 ?_
  rw [mul_sub, ← key]
  ring

end InvariantTheory
