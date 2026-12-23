/-
Homomorphisms out of reduced free groups in two versions.
-/
import Canon.Lemmas.GroupTheory.ReducedFree.Deletion
import Canon.Published2.ReducedFreeGroup.Basic

/-!
# Homomorphisms out of reduced free groups

The proofs about link homotopy have their own versions of the homomorphism that extends a family of
elements, of the homomorphism of a map between sets of generators and of the deletion of a
generator.  They are the published ones.

## Main results

* `Published2.Links.ReducedFreeGroup.lift_eq`
* `Published2.Links.ReducedFreeGroup.map_eq`
* `Published2.Links.ReducedFreeGroup.delete_eq`
-/

namespace Published2.Links.ReducedFreeGroup

open FreeGroup

variable {X Y G : Type*} [Group G]

/-- The two versions extend the same families: the words in the members of a family are the
elements of the subgroup that it generates. -/
theorem forall_commute_iff (f : X → G) :
    (∀ i, ∀ g ∈ Subgroup.closure (Set.range f), Commute (f i) (g * f i * g⁻¹)) ↔
      ∀ i g, Commute (f i) (FreeGroup.lift f g * f i * (FreeGroup.lift f g)⁻¹) := by
  rw [← FreeGroup.range_lift_eq_closure]
  simp only [MonoidHom.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- The extension of a family of elements, each of which commutes with all its conjugates. -/
theorem lift_eq (f : X → G)
    (hf : ∀ i g, Commute (f i) (FreeGroup.lift f g * f i * (FreeGroup.lift f g)⁻¹)) :
    _root_.ReducedFreeGroup.lift f hf =
      Published2.ReducedFreeGroup.lift f ((forall_commute_iff f).2 hf) :=
  rfl

/-- The homomorphism of a map between sets of generators. -/
theorem map_eq (f : X → Y) : _root_.ReducedFreeGroup.map f = Published2.ReducedFreeGroup.map f :=
  rfl

/-- The deletion of a generator. -/
theorem delete_eq {n : ℕ} (k : Fin (n + 1)) :
    _root_.ReducedFreeGroup.delete k = Published2.ReducedFreeGroup.delete k :=
  rfl

end Published2.Links.ReducedFreeGroup
