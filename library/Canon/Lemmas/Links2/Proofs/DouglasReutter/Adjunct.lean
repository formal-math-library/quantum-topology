/-
Bending by the fold of a dual object is the duality correspondence.
-/
import Canon.Lemmas.DouglasReutter.Reorder.Swap.Triangle
import Canon.Published2.PivotalTwoCategory.Adjunct

/-!
# The bend by the fold of a dual object

The proofs that exchange the two lowest vertices of a triangle bend a 1-morphism `Y ⟶ A ⊠ X` by the
fold of the dual object `A#`.  This is the duality correspondence of the pivotal 2-category.

## Main results

* `Published2.Links.DouglasReutter.swapBend_eq_adjunct`: the two functors are equal.
* `Published2.Links.DouglasReutter.isEquivalence_adjunct`: they are equivalences of categories.
-/

namespace Published2.Links.DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal Published2.PivotalTwoCategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (S : Pivotal P) (A X Y : B)

/-- **The bend by the fold of `A#`** is the duality correspondence between the 1-morphisms
`Y ⟶ A ⊠ X` and the 1-morphisms `A# ⊠ Y ⟶ X`, for all objects. -/
theorem swapBend_eq_adjunct :
    DouglasReutter.Reorder.swapBend S A X Y = adjunct S A X Y :=
  rfl

/-- The duality correspondence is an equivalence of categories. -/
theorem isEquivalence_adjunct : (adjunct S A X Y).IsEquivalence :=
  DouglasReutter.Reorder.isEquivalence_swapBend S

end Published2.Links.DouglasReutter
