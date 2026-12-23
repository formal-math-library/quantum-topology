/-
The alternating group on five letters is perfect and has trivial centre.
-/
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Commutator.Basic

/-!
# The alternating group on five letters is perfect with trivial centre

A simple group that is not commutative is equal to its commutator subgroup and has trivial
centre, both being normal subgroups. The alternating group on five letters is such a group.

* `commutator_eq_top_of_isSimpleGroup`, `eq_one_of_forall_mul_comm_of_isSimpleGroup`.
* `alternatingGroup_five_exists_not_comm`, `commutator_alternatingGroup_five`,
  `eq_one_of_forall_mul_comm_alternatingGroup_five`.
-/

open scoped commutatorElement in
/-- A simple group with two elements that do not commute is perfect: its commutator subgroup
is the whole group. -/
theorem commutator_eq_top_of_isSimpleGroup {G : Type*} [Group G] [IsSimpleGroup G]
    (h : ∃ a b : G, a * b ≠ b * a) : commutator G = ⊤ := by
  rcases (inferInstance : (commutator G).Normal).eq_bot_or_eq_top with hb | ht
  · exfalso
    obtain ⟨a, b, hab⟩ := h
    have h1 : ⁅a, b⁆ ∈ commutator G := Subgroup.commutator_mem_commutator (Subgroup.mem_top a)
      (Subgroup.mem_top b)
    rw [hb, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
    exact hab h1
  · exact ht

/-- A simple group with two elements that do not commute has trivial centre. -/
theorem eq_one_of_forall_mul_comm_of_isSimpleGroup {G : Type*} [Group G] [IsSimpleGroup G]
    (h : ∃ a b : G, a * b ≠ b * a) (z : G) (hz : ∀ x : G, x * z = z * x) : z = 1 := by
  have hmem : z ∈ Subgroup.center G := Subgroup.mem_center_iff.2 hz
  rcases (inferInstance : (Subgroup.center G).Normal).eq_bot_or_eq_top with hb | ht
  · rwa [hb, Subgroup.mem_bot] at hmem
  · exfalso
    obtain ⟨a, b, hab⟩ := h
    have ha : a ∈ Subgroup.center G := ht ▸ Subgroup.mem_top a
    exact hab ((Subgroup.mem_center_iff.1 ha b).symm)

/-- Two elements of the alternating group on five letters that do not commute: the cycles
`(0 1 2)` and `(0 1 3)`. -/
theorem alternatingGroup_five_exists_not_comm :
    ∃ a b : alternatingGroup (Fin 5), a * b ≠ b * a := by
  refine ⟨⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2, ?_⟩,
    ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 3, ?_⟩, ?_⟩
  · rw [Equiv.Perm.mem_alternatingGroup]; decide
  · rw [Equiv.Perm.mem_alternatingGroup]; decide
  · intro h
    have h2 := congrArg (fun p : alternatingGroup (Fin 5) => (p : Equiv.Perm (Fin 5)) 2) h
    revert h2
    decide

/-- The alternating group on five letters is equal to its commutator subgroup. -/
theorem commutator_alternatingGroup_five : commutator (alternatingGroup (Fin 5)) = ⊤ :=
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  commutator_eq_top_of_isSimpleGroup alternatingGroup_five_exists_not_comm

/-- The centre of the alternating group on five letters is trivial. -/
theorem eq_one_of_forall_mul_comm_alternatingGroup_five (z : alternatingGroup (Fin 5))
    (hz : ∀ x : alternatingGroup (Fin 5), x * z = z * x) : z = 1 :=
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  eq_one_of_forall_mul_comm_of_isSimpleGroup alternatingGroup_five_exists_not_comm z hz
