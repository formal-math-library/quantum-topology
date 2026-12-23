import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Cycles of a permutation of order three
-/

namespace Published3.SameCycle

/-- The cycle of a point under a permutation whose third power is the identity. -/
theorem sameCycle_iff_of_pow_three {α : Type*} {f : Equiv.Perm α} (hf : f ^ 3 = 1) {x y : α} :
    f.SameCycle x y ↔ y = x ∨ y = f x ∨ y = f (f x) := by
  constructor
  · rintro ⟨i, rfl⟩
    have h : f ^ i = f ^ (i % 3) := by
      conv_lhs => rw [← Int.mul_ediv_add_emod i 3, zpow_add, zpow_mul]
      rw [show f ^ (3 : ℤ) = 1 from hf, one_zpow, one_mul]
    rw [h]
    obtain h | h | h : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    · exact .inl (by rw [h, zpow_zero, Equiv.Perm.one_apply])
    · exact .inr (.inl (by rw [h, zpow_one]))
    · exact .inr (.inr (by rw [h, zpow_two, Equiv.Perm.mul_apply]))
  · rintro (rfl | rfl | rfl)
    · exact .refl _ _
    · exact (Equiv.Perm.SameCycle.refl _ _).apply_right
    · exact (Equiv.Perm.SameCycle.refl _ _).apply_right.apply_right

end Published3.SameCycle
