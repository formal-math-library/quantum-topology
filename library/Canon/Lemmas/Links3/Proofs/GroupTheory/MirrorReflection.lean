/-
The reflections of a mirror group are conjugates of the mirrors.
-/
import Canon.Lemmas.LowDimensionalTopology.Mirror.Reflection
import Mathlib.Algebra.Group.End

/-!
# Reflections of a mirror group

The proofs name the reflections of a mirror group by a member of the family of subgroups and a
left coset of that member, and conjugate the mirror by a chosen element of the coset.  Here it is
shown that the reflection is the image of the mirror under Mathlib's inner automorphism for every
element of the coset, so that the choice does not matter.

## Main results

* `Published3.Links.MirrorGroup.reflection_eq_conj`: the reflection of a coset is the mirror
  conjugated by any element of the coset.
* `Published3.Links.MirrorGroup.range_reflection`: the reflections are all the conjugates of the
  mirrors by elements of the group.
-/

namespace Published3.Links.MirrorGroup

open LowDimensionalTopology LowDimensionalTopology.MirrorGroup

variable {G ι : Type*} [Group G] (H : ι → Subgroup G)

/-- The reflection named by a left coset is the mirror conjugated by any element of the coset. -/
theorem reflection_eq_conj (j : ι) (g : G) :
    reflection H ⟨j, (g : G ⧸ H j)⟩ = MulAut.conj (incl H g) (mirror H j) :=
  reflection_mk j g

/-- The reflections are the conjugates of the mirrors by elements of the group. -/
theorem range_reflection :
    Set.range (reflection H) = {x | ∃ j g, x = MulAut.conj (incl H g) (mirror H j)} := by
  ext x
  constructor
  · rintro ⟨⟨j, q⟩, rfl⟩
    induction q using QuotientGroup.induction_on with
    | H g => exact ⟨j, g, reflection_eq_conj H j g⟩
  · rintro ⟨j, g, rfl⟩
    exact ⟨⟨j, (g : G ⧸ H j)⟩, reflection_eq_conj H j g⟩

end Published3.Links.MirrorGroup
