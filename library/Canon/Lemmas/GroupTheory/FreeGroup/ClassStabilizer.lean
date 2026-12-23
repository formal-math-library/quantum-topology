import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The stabiliser of a family of conjugacy classes in the automorphisms of a free group

## Main definitions

* `FreeGroup.classStabilizer`: the automorphisms that carry each of given elements to a conjugate
  of itself.
-/

namespace FreeGroup

variable {α ι : Type*}

/-- The automorphisms that carry every `U i` to a conjugate of itself. -/
def classStabilizer (U : ι → FreeGroup α) : Subgroup (MulAut (FreeGroup α)) where
  carrier := {φ | ∀ i, IsConj (φ (U i)) (U i)}
  one_mem' _ := IsConj.refl _
  mul_mem' {φ ψ} hφ hψ i := (φ.toMonoidHom.map_isConj (hψ i)).trans (hφ i)
  inv_mem' {φ} hφ i := by
    have h := (φ⁻¹ : MulAut (FreeGroup α)).toMonoidHom.map_isConj (hφ i)
    simpa using h.symm

/-- An automorphism lies in the class stabiliser exactly when it sends every member of the family to
a conjugate of it. -/
theorem mem_classStabilizer {U : ι → FreeGroup α} {φ : MulAut (FreeGroup α)} :
    φ ∈ classStabilizer U ↔ ∀ i, IsConj (φ (U i)) (U i) :=
  Iff.rfl

/-- Every inner automorphism lies in every stabiliser of classes. -/
theorem conj_mem_classStabilizer (U : ι → FreeGroup α) (c : FreeGroup α) :
    MulAut.conj c ∈ classStabilizer U :=
  fun _ => (isConj_iff.2 ⟨c, rfl⟩).symm

end FreeGroup
