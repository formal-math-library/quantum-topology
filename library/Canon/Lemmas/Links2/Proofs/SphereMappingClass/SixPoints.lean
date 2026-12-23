/-
The relations of the half-twists of a sphere with six punctures in two versions.
-/
import Canon.Lemmas.GroupTheory.SphereBraidRelations
import Canon.Published2.GroupTheory.SphereMappingClass

/-!
# The half-twists of a sphere with six punctures

The proofs about genus two write out the relations between the five half-twists of a sphere with six
punctures.  They are the published relations for five half-twists.

## Main result

* `Published2.Links.SphereMappingClass.isSixPoint_iff`
-/

namespace Published2.Links.SphereMappingClass

open Published2.SphereMappingClass

/-- The elements `s 1, …, s 5` satisfy the relations of six points exactly when they satisfy the
defining relations between the half-twists. -/
theorem isSixPoint_iff {G : Type*} [Group G] (s : ℕ → G) :
    SphereBraid.IsSixPoint s ↔ IsHalfTwistFamily fun i : Fin 5 => s (i + 1) := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i j hij => ?_, ?_, ?_⟩
    · rw [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at hij
      exact h.comm _ _ (by omega) (by omega) (by omega)
    · rw [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at hij
      rw [← hij]
      exact h.braid _ (by omega) (by omega)
    · rw [mul_eq_one_comm]
      simpa [List.ofFn_succ, mul_assoc] using h.sphere
    · simpa [List.ofFn_succ, mul_assoc] using h.fullTwist
  · intro h
    refine ⟨fun i j hi hij hj => ?_, fun i hi hi' => ?_, ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (hi.trans (Nat.le_of_add_right_le hij))
      exact h.commute ⟨i, by omega⟩ ⟨j, by omega⟩ (by simp [Fin.lt_def]; omega)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
      exact h.braid ⟨i, by omega⟩ ⟨i + 1, by omega⟩ rfl
    · rw [mul_eq_one_comm]
      simpa [List.ofFn_succ, mul_assoc] using h.sphere
    · simpa [List.ofFn_succ, mul_assoc] using h.full_twist

end Published2.Links.SphereMappingClass
