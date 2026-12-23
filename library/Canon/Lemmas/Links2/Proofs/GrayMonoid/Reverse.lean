/-
The reversed tensor product of a semistrict monoidal 2-category.
-/
import Canon.Lemmas.Bicategory.Semistrict.Reverse
import Canon.Published2.GrayMonoid.Reverse

/-!
# The monoidal opposite

The proofs on bending 1-morphisms reverse the tensor product of a semistrict monoidal 2-category,
`CategoryTheory.Bicategory.SemistrictMonoidal.reverse`.  This is the official monoidal opposite
`Published2.GrayMonoid.reverse`.

## Main result

* `Published2.Links.GrayMonoid.reverse_eq`: the two are equal.
-/

open CategoryTheory Bicategory

namespace Published2.Links.GrayMonoid

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- **The reversed tensor product is the official monoidal opposite**, for every semistrict monoidal
2-category, with its interchange 2-isomorphisms. -/
theorem reverse_eq (M : SemistrictMonoidal B) :
    SemistrictMonoidal.reverse M = Published2.GrayMonoid.reverse M :=
  rfl

end Published2.Links.GrayMonoid
