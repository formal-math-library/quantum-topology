import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting the cycles of a permutation

The holes and the vertices of a ribbon graph are the cycles of permutations of its edge ends.
The first two lemmas of this file separate and count the cycles of a permutation by means of a
function that is constant on them. The others compare the cycles of two permutations that pass
in the same way through the complement of a set which both leave at once: the cycles of the one
correspond to the cycles of the other, and sums over corresponding cycles can be compared term
by term outside the set. A flip of a ribbon graph changes the face paths in this way.
-/

namespace FockGoncharov

variable {α β : Type*} {σ : Equiv.Perm α}

/-- A function that is unchanged by a permutation takes the same value on two points of one
cycle. -/
theorem apply_eq_of_sameCycle {f : α → β} (hf : ∀ a, f (σ a) = f a) {a b : α}
    (h : σ.SameCycle a b) : f a = f b := by
  have hpow : ∀ (m : ℕ) (a : α), f ((σ ^ m) a) = f a := by
    intro m
    induction m with
    | zero => intro a; rfl
    | succ m ih => intro a; rw [pow_succ', Equiv.Perm.mul_apply, hf, ih]
  obtain ⟨i, rfl⟩ := h
  cases i with
  | ofNat m => exact (hpow m a).symm
  | negSucc m =>
    have h := hpow (m + 1) ((σ ^ Int.negSucc m) a)
    rw [zpow_negSucc] at h ⊢
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel] at h
    exact h

/-- The cycles of a permutation are counted by a function that is unchanged by the permutation,
takes each of `n` values, and takes the same value on two points only if some power of the
permutation carries the first to the second. -/
theorem card_quotient_sameCycle (σ : Equiv.Perm α) {n : ℕ} (f : α → Fin n)
    (hf : ∀ a, f (σ a) = f a) (hsurj : Function.Surjective f)
    (hinj : ∀ a b, f a = f b → ∃ m : ℕ, (σ ^ m) a = b) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) = n := by
  have hbij : Function.Bijective
      (Quotient.lift f (fun _ _ h => apply_eq_of_sameCycle hf h) :
        Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n) := by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with
      | _ a =>
        induction y using Quotient.inductionOn with
        | _ b =>
          intro h
          obtain ⟨m, hm⟩ := hinj a b h
          exact Quotient.sound ⟨m, by rw [zpow_natCast]; exact hm⟩
    · intro i
      obtain ⟨a, ha⟩ := hsurj i
      exact ⟨Quotient.mk _ a, ha⟩
  rw [Nat.card_eq_of_bijective _ hbij, Nat.card_fin]

section Return

variable {α : Type*} (σ τ : Equiv.Perm α) (K : α → Prop) [DecidablePred K]

/-- Let a permutation `σ` leave a set `K` at once, and let it have the same first return to the
complement of `K` as a second permutation `τ`. Then the first point outside `K` among `a`, `σ a`
and the first point outside `K` among `σ a`, `σ (σ a)` are in one cycle of `τ`. -/
theorem sameCycle_return (hσ : ∀ a, K a → ¬ K (σ a))
    (h : ∀ a, ¬ K a → (if K (σ a) then σ (σ a) else σ a) = if K (τ a) then τ (τ a) else τ a)
    (a : α) :
    τ.SameCycle (if K (σ a) then σ (σ a) else σ a) (if K a then σ a else a) := by
  by_cases ha : K a
  · rw [if_pos ha, if_neg (hσ a ha)]
  · rw [if_neg ha, h a ha]
    split_ifs
    · exact Equiv.Perm.sameCycle_apply_left.2
        (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl τ a))
    · exact Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl τ a)

/-- Two permutations that leave a set `K` at once and have the same first return to the
complement of `K` have the same cycles, up to the points of `K`: the cycle of a point outside
`K` for the one corresponds to its cycle for the other. -/
def cycleEquivOfReturn (hσ : ∀ a, K a → ¬ K (σ a)) (hτ : ∀ a, K a → ¬ K (τ a))
    (h : ∀ a, ¬ K a → (if K (σ a) then σ (σ a) else σ a) = if K (τ a) then τ (τ a) else τ a) :
    Quotient (Equiv.Perm.SameCycle.setoid σ) ≃ Quotient (Equiv.Perm.SameCycle.setoid τ) where
  toFun := Quotient.lift
    (fun a => Quotient.mk (Equiv.Perm.SameCycle.setoid τ) (if K a then σ a else a))
    fun _ _ hab => apply_eq_of_sameCycle (σ := σ)
      (f := fun a => Quotient.mk (Equiv.Perm.SameCycle.setoid τ) (if K a then σ a else a))
      (fun a => Quotient.sound (sameCycle_return σ τ K hσ h a)) hab
  invFun := Quotient.lift
    (fun a => Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (if K a then τ a else a))
    fun _ _ hab => apply_eq_of_sameCycle (σ := τ)
      (f := fun a => Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (if K a then τ a else a))
      (fun a => Quotient.sound (sameCycle_return τ σ K hτ (fun a ha => (h a ha).symm) a)) hab
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ a =>
      show Quotient.mk (Equiv.Perm.SameCycle.setoid σ)
        (if K (if K a then σ a else a) then τ (if K a then σ a else a)
          else if K a then σ a else a) = Quotient.mk (Equiv.Perm.SameCycle.setoid σ) a
      by_cases ha : K a
      · rw [if_pos ha, if_neg (hσ a ha)]
        exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl σ a))
      · rw [if_neg ha, if_neg ha]
  right_inv x := by
    induction x using Quotient.inductionOn with
    | _ a =>
      show Quotient.mk (Equiv.Perm.SameCycle.setoid τ)
        (if K (if K a then τ a else a) then σ (if K a then τ a else a)
          else if K a then τ a else a) = Quotient.mk (Equiv.Perm.SameCycle.setoid τ) a
      by_cases ha : K a
      · rw [if_pos ha, if_neg (hτ a ha)]
        exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl τ a))
      · rw [if_neg ha, if_neg ha]

/-- The cycle of a point outside `K` corresponds to the cycle of the same point. -/
theorem cycleEquivOfReturn_mk (hσ : ∀ a, K a → ¬ K (σ a)) (hτ : ∀ a, K a → ¬ K (τ a))
    (h : ∀ a, ¬ K a → (if K (σ a) then σ (σ a) else σ a) = if K (τ a) then τ (τ a) else τ a)
    (a : α) (ha : ¬ K a) :
    cycleEquivOfReturn σ τ K hσ hτ h (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) a) =
      Quotient.mk (Equiv.Perm.SameCycle.setoid τ) a := by
  show Quotient.mk (Equiv.Perm.SameCycle.setoid τ) (if K a then σ a else a) = _
  rw [if_neg ha]

/-- The cycle of a point of `K` corresponds to the cycle of its image. -/
theorem cycleEquivOfReturn_mk_of_mem (hσ : ∀ a, K a → ¬ K (σ a)) (hτ : ∀ a, K a → ¬ K (τ a))
    (h : ∀ a, ¬ K a → (if K (σ a) then σ (σ a) else σ a) = if K (τ a) then τ (τ a) else τ a)
    (a : α) (ha : K a) :
    cycleEquivOfReturn σ τ K hσ hτ h (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) a) =
      Quotient.mk (Equiv.Perm.SameCycle.setoid τ) (σ a) := by
  show Quotient.mk (Equiv.Perm.SameCycle.setoid τ) (if K a then σ a else a) = _
  rw [if_pos ha]

/-- A sum over a cycle of a permutation that leaves a set `K` at once is a sum over the points
of the cycle outside `K`, when the term of a point of `K` is added to the term of the point
before it. -/
theorem sum_cycle_eq_sum_return [Fintype α] {M : Type*} [AddCommMonoid M]
    [DecidableEq (Quotient (Equiv.Perm.SameCycle.setoid σ))]
    (hσ : ∀ a, K a → ¬ K (σ a)) (c : α → M) (P : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    ∑ a, (if Quotient.mk (Equiv.Perm.SameCycle.setoid σ) a = P then c a else 0) =
      ∑ a, if ¬ K a ∧ Quotient.mk (Equiv.Perm.SameCycle.setoid σ) a = P then
        c a + (if K (σ a) then c (σ a) else 0) else 0 := by
  obtain ⟨f, hf⟩ : ∃ f : α → M, ∀ a, f a =
      if Quotient.mk (Equiv.Perm.SameCycle.setoid σ) a = P then c a else 0 := ⟨_, fun _ => rfl⟩
  have h1 : ∑ a, f a = ∑ a, ((if K a then 0 else f a) + if K a then f a else 0) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · rw [zero_add]
    · rw [add_zero]
  have h2 : ∑ a, (if K a then f a else 0) = ∑ a, if K (σ a) then f (σ a) else 0 :=
    (Equiv.sum_comp σ fun a => if K a then f a else 0).symm
  have hq : ∀ a, Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (σ a) =
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) a := fun a =>
    Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl σ a))
  simp only [← hf]
  rw [h1, Finset.sum_add_distrib, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : K a
  · rw [if_pos ha, if_neg (hσ a ha), add_zero]
    exact (if_neg fun h => h.1 ha).symm
  · rw [if_neg ha, hf, hf, hq]
    by_cases hP : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) a = P
    · rw [if_pos hP, if_pos hP]
      exact (if_pos ⟨ha, hP⟩).symm
    · rw [if_neg hP, if_neg hP, ite_self, add_zero]
      exact (if_neg fun h => hP h.2).symm

/-- Two permutations that leave a set `K` at once and have the same first return to the
complement of `K`: the sums of two functions over corresponding cycles are equal, as soon as
the terms agree outside `K` after the term of a point of `K` has been added to the term of the
point before it. -/
theorem sum_cycle_eq_of_return [Fintype α] {M : Type*} [AddCommMonoid M]
    [dσ : DecidableEq (Quotient (Equiv.Perm.SameCycle.setoid σ))]
    [dτ : DecidableEq (Quotient (Equiv.Perm.SameCycle.setoid τ))]
    (hσ : ∀ a, K a → ¬ K (σ a)) (hτ : ∀ a, K a → ¬ K (τ a))
    (h : ∀ a, ¬ K a → (if K (σ a) then σ (σ a) else σ a) = if K (τ a) then τ (τ a) else τ a)
    (c c' : α → M)
    (hc : ∀ a, ¬ K a →
      c a + (if K (σ a) then c (σ a) else 0) = c' a + if K (τ a) then c' (τ a) else 0)
    (P : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    ∑ a, (if Quotient.mk (Equiv.Perm.SameCycle.setoid τ) a =
        cycleEquivOfReturn σ τ K hσ hτ h P then c' a else 0) =
      ∑ a, if Quotient.mk (Equiv.Perm.SameCycle.setoid σ) a = P then c a else 0 := by
  rw [sum_cycle_eq_sum_return τ K hτ, sum_cycle_eq_sum_return σ K hσ]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : K a
  · exact (if_neg fun h => h.1 ha).trans (if_neg fun h => h.1 ha).symm
  · have e : Quotient.mk (Equiv.Perm.SameCycle.setoid τ) a =
        cycleEquivOfReturn σ τ K hσ hτ h P ↔
        Quotient.mk (Equiv.Perm.SameCycle.setoid σ) a = P := by
      rw [← cycleEquivOfReturn_mk σ τ K hσ hτ h a ha, Equiv.apply_eq_iff_eq]
    rw [hc a ha]
    by_cases hP : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) a = P
    · exact (if_pos ⟨ha, e.2 hP⟩).trans (if_pos ⟨ha, hP⟩).symm
    · exact (if_neg fun h => hP (e.1 h.2)).trans (if_neg fun h => hP h.2).symm

end Return

end FockGoncharov
