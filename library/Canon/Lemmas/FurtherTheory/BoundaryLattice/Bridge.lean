import Canon.Lemmas.Combinatorics.CycleCount
import Canon.Lemmas.Khovanov.ArcAlgebra.PairingSaddle

/-!
# Bridges of maps in the sphere

A map is given by a rotation `ρ` of a finite set of half-edges and a pairing `f` of them into
edges, its faces being the cycles of `ρ * f`. An edge whose ends are not joined by the other edges
has one face on both sides. In a connected map with `V - E + F = 2` the converse holds.

* `FurtherTheory.sameCycle_mul_of_bridge`: a bridge has one face on both sides.
* `FurtherTheory.exists_setoid_not_rel_of_sameCycle_mul`: an edge of a map in the sphere with one
  face on both sides is a bridge.
-/

open Equiv Equiv.Perm

namespace FurtherTheory

variable {α : Type*} [Finite α] [DecidableEq α] {ρ f : Perm α}

omit [Finite α] in
/-- The pairing with the pair of `a` undone fixes `a` and its partner. -/
theorem mul_swap_pair_apply (hf : Function.Involutive f) (a : α) :
    (f * swap a (f a)) a = a ∧ (f * swap a (f a)) (f a) = f a ∧
      ∀ x, x ≠ a → x ≠ f a → (f * swap a (f a)) x = f x :=
  ⟨by simp [hf a], by simp, fun x h₁ h₂ => by simp [swap_apply_of_ne_of_ne h₁ h₂]⟩

omit [Finite α] in
/-- The pairing with one pair undone is an involution. -/
theorem involutive_mul_swap_pair (hf : Function.Involutive f) (a : α) :
    Function.Involutive (f * swap a (f a) : Perm α) := fun x => by
  obtain ⟨ha, hb, hx⟩ := mul_swap_pair_apply hf a
  by_cases h₁ : x = a
  · rw [h₁, ha, ha]
  by_cases h₂ : x = f a
  · rw [h₂, hb, hb]
  rw [hx x h₁ h₂, hx _ (fun e => h₂ (by rw [← e, hf])) (fun e => h₁ (f.injective e)), hf]

/-- A bridge, an edge whose ends are in different classes of a relation that contains the rotation
and all other edges, has one face on both sides. -/
theorem sameCycle_mul_of_bridge (hf : Function.Involutive f) {a : α} (r : Setoid α)
    (hρ : ∀ x, r x (ρ x)) (he : ∀ x, x ≠ a → x ≠ f a → r x (f x)) (hab : ¬ r a (f a)) :
    (ρ * f).SameCycle a (f a) := by
  obtain ⟨ha, hb, hx⟩ := mul_swap_pair_apply hf a
  have hstep : ∀ x, r x ((ρ * (f * swap a (f a))) x) := fun x => by
    refine r.trans ?_ (hρ _)
    by_cases h₁ : x = a
    · rw [h₁, ha]
    by_cases h₂ : x = f a
    · rw [h₂, hb]
    rw [hx x h₁ h₂]
    exact he x h₁ h₂
  have hns : ¬ (ρ * (f * swap a (f a))).SameCycle a (f a) := fun h =>
    hab (sameCycle_setoid_le hstep h)
  have key : ρ * (f * swap a (f a)) * swap a (f a) = ρ * f := by
    rw [← mul_assoc, mul_assoc _ (swap a (f a)), swap_mul_self, mul_one]
  exact key ▸ sameCycle_mul_swap hns

/-- In a connected map with `V - E + F = 2` an edge with one face on both sides is a bridge. -/
theorem exists_setoid_not_rel_of_sameCycle_mul (hf : Function.Involutive f)
    (hfix : ∀ x, f x ≠ x)
    (hconn : ∀ r : Setoid α, (∀ x, r x (ρ x)) → (∀ x, r x (f x)) → ∀ x y, r x y)
    (hplanar : Nat.card α + 4 ≤ 2 * ((ρ * f).numCycles + ρ.numCycles)) {a : α}
    (h : (ρ * f).SameCycle a (f a)) :
    ∃ r : Setoid α, (∀ x, r x (ρ x)) ∧ (∀ x, x ≠ a → x ≠ f a → r x (f x)) ∧ ¬ r a (f a) := by
  obtain ⟨ha, hb, hx⟩ := mul_swap_pair_apply hf a
  obtain ⟨r, hρ, hg, -, hcount⟩ :=
    exists_setoid_two_mul_numCycles_mul_add_le ρ (involutive_mul_swap_pair hf a)
  refine ⟨r, hρ, fun x h₁ h₂ => hx x h₁ h₂ ▸ hg x, fun hab => ?_⟩
  -- the ends joined by other edges leave one class
  have hall : ∀ x y, r x y := hconn r hρ fun x => by
    by_cases h₁ : x = a
    · rw [h₁]; exact hab
    by_cases h₂ : x = f a
    · rw [h₂, hf a]; exact r.symm hab
    exact hx x h₁ h₂ ▸ hg x
  have hone : Nat.card (Quotient r) ≤ 1 := Finite.card_le_one_iff_subsingleton.2
    ⟨fun p q => Quotient.inductionOn₂ p q fun x y => Quotient.sound (hall x y)⟩
  have hmoved : Nat.card {x // (f * swap a (f a)) x ≠ x} + 2 ≤ Nat.card α := by
    classical
    have := Fintype.ofFinite α
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsub : Finset.univ.filter (fun x => (f * swap a (f a)) x ≠ x) ∪ {a, f a} ⊆ Finset.univ :=
      Finset.subset_univ _
    have := Finset.card_le_card hsub
    rwa [Finset.card_union_of_disjoint
      (by simp only [Finset.disjoint_right, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          rintro x (rfl | rfl) <;> assumption),
      Finset.card_pair (Ne.symm (hfix a)), Finset.card_univ] at this
  -- the transposition splits the face
  have hns : ¬ (ρ * (f * swap a (f a))).SameCycle a (f a) := by
    rw [← mul_assoc]
    exact PairingSaddle.not_sameCycle_mul_swap _ (Ne.symm (hfix a)) h
  have key : ρ * (f * swap a (f a)) * swap a (f a) = ρ * f := by
    rw [← mul_assoc, mul_assoc _ (swap a (f a)), swap_mul_self, mul_one]
  have hsplit := numCycles_mul_swap_add_one_le hns
  rw [key] at hsplit
  omega

end FurtherTheory
