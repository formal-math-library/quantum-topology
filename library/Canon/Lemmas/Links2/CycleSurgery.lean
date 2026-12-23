import Canon.Lemmas.CombinatorialMap.FirstReturn
import Canon.Lemmas.Perm.SwapCycles

/-!
# Cutting and joining the cycles of a permutation

* `Equiv.Perm.takeOut σ a`: the permutation `σ` with the point `a` taken out of its cycle.
* `Equiv.Perm.arc σ a b`: the points after `a` up to `b` on a cycle of `σ`.
-/

namespace Equiv.Perm

variable {α : Type*} [DecidableEq α]

/-- The permutation `σ` with the point `a` taken out of its cycle: `a` is fixed, and the point
before `a` goes to the point after `a`. -/
def takeOut (σ : Perm α) (a : α) : Perm α := swap a (σ a) * σ

/-- The points after `a` up to `b` on the cycle of `σ` through the points `a` and `b`, and the
whole cycle if `a = b`. The cycle is cut into two by `σ * swap a b`, which maps `b` to `σ a`. -/
def arc (σ : Perm α) (a b : α) : Set α := {i | (σ * swap a b).SameCycle b i}

variable (σ : Perm α) {a b i j : α}

theorem takeOut_self : σ.takeOut a a = a := swap_apply_right a (σ a)

theorem takeOut_apply_of_ne (hi : i ≠ a) (h : σ i ≠ a) : σ.takeOut a i = σ i :=
  swap_apply_of_ne_of_ne h fun h' => hi (σ.injective h')

theorem takeOut_apply_of_eq (h : σ i = a) : σ.takeOut a i = σ a := by
  rw [takeOut, mul_apply, h, swap_apply_left]

theorem takeOut_apply_eq_self_iff : σ.takeOut a i = a ↔ i = a :=
  ⟨fun h => (σ.takeOut a).injective (h.trans σ.takeOut_self.symm), fun h => h ▸ σ.takeOut_self⟩

/-- A property with the same value at `a` and at the point after it does not see that `a` is taken
out. -/
theorem apply_takeOut {β : Sort*} (f : α → β) (h : f (σ a) = f a) :
    f (σ.takeOut a i) = f (σ i) := by
  rw [takeOut, mul_apply, swap_apply_def]
  split_ifs with h1 h2
  exacts [h.trans (congrArg f h1.symm), h.symm.trans (congrArg f h2.symm), rfl]

/-- The cycles do not become larger. -/
theorem sameCycle_of_takeOut (h : (σ.takeOut a).SameCycle i j) : σ.SameCycle i j := by
  refine SameCycle.rel_of_forall_rel_apply (SameCycle.equivalence σ) (fun i => ?_) h
  have h : σ.SameCycle i (σ i) := sameCycle_apply_right.2 (.refl _ _)
  have h' := σ.apply_takeOut (a := a) (i := i) (f := fun k => σ.SameCycle i k)
    (propext sameCycle_apply_right)
  exact h'.mpr h

/-- The other points stay on the same cycles. -/
theorem sameCycle_takeOut_iff (hi : i ≠ a) (hj : j ≠ a) :
    (σ.takeOut a).SameCycle i j ↔ σ.SameCycle i j := by
  refine ⟨σ.sameCycle_of_takeOut, fun h => ?_⟩
  have h1 := SameCycle.rel_of_forall_rel_apply
    (r := fun x y => (σ.takeOut a).SameCycle (if x = a then σ a else x) (if y = a then σ a else y))
    ⟨fun _ => .refl _ _, fun h => h.symm, fun h h' => h.trans h'⟩ (fun x => ?_) h
  · simpa [hi, hj] using h1
  · by_cases hx : x = a
    · by_cases ha : σ a = a <;> simp [hx, ha, SameCycle.refl]
    · by_cases hx' : σ x = a
      · rw [if_neg hx, if_pos hx', ← takeOut_apply_of_eq σ hx']
        exact sameCycle_apply_right.2 (.refl _ _)
      · rw [if_neg hx, if_neg hx', ← takeOut_apply_of_ne σ hx hx']
        exact sameCycle_apply_right.2 (.refl _ _)

theorem right_mem_arc : b ∈ σ.arc a b := SameCycle.refl _ _

theorem apply_left_mem_arc : σ a ∈ σ.arc a b := ⟨1, by simp⟩

/-- The arc lies on one cycle. -/
theorem sameCycle_of_mem_arc [Finite α] (h : σ.SameCycle a b) (hi : i ∈ σ.arc a b) :
    σ.SameCycle b i := by
  by_cases hab : a = b
  · simpa [arc, hab, ← one_def] using hi
  · exact SameCycle.of_mul_swap_of_sameCycle hab h hi

/-- Off the arc the cut does not separate points of one cycle. -/
theorem sameCycle_mul_swap_of_notMem_arc [Finite α] (h : σ.SameCycle a b) (hi : i ∉ σ.arc a b)
    (hj : j ∉ σ.arc a b) (hij : σ.SameCycle i j) : (σ * swap a b).SameCycle i j := by
  by_cases hab : a = b
  · simpa [hab, ← one_def] using hij
  · rcases (sameCycle_iff_mul_swap_of_sameCycle hab h i j).1 hij with h | h | h
    exacts [h, (hj h.2).elim, (hi h.1.symm).elim]

end Equiv.Perm
