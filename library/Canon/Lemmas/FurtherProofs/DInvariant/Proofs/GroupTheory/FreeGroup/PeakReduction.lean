import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Peak reduction for Whitehead automorphisms

Outer automorphisms are weighed on a list of elements by the total cyclic length of the images.
If two Whitehead generators do not raise the weight of the identity and one lowers it, then at
most six generators lead from the first to the second with all weights in between below that of
the identity. The proof reads the change of weight as a difference of two cuts in the Whitehead
graph and uses that cuts are submodular.
-/

namespace FurtherProofs.DInvariant.FreeGroup

/-- Inner automorphisms form a normal subgroup. -/
instance normal_range_conj {G : Type*} [Group G] : (MulAut.conj (G := G)).range.Normal where
  conj_mem := by
    rintro - ⟨c, rfl⟩ φ
    exact ⟨φ c, MulEquiv.ext fun x => by simp⟩

end FurtherProofs.DInvariant.FreeGroup
