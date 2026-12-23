import Canon.Lemmas.TensorCat.WittGroup.SuperReverse
import Canon.Published.WittGroup.SuperBraidedClass

/-!
# The reverse of a braided fusion category over super vector spaces

`TensorCat.SuperBraidedFusionCat.reverse` and `Published.WittGroup.superReverse` both replace the
braiding of a braided fusion category over super vector spaces by the reversed one and keep the
embedding of the super vector spaces.  They give the same category over super vector spaces.

## Main statement

* `Published.Links.SuperReverse.reverse`: the two reverses are equal.
-/

universe v

namespace Published.Links.SuperReverse

/-- **The reverse over super vector spaces.**  For a braided fusion category `D` over the super
vector spaces over `k`, with the morphisms of `D` in the universe of `k`, the reverse
`TensorCat.SuperBraidedFusionCat.reverse` of `D` is equal to `Published.WittGroup.superReverse D`,
with all the structure: the linear monoidal category, the reversed braiding and the embedding of
the super vector spaces. -/
theorem reverse {k : Type v} [Field k] (D : TensorCat.SuperBraidedFusionCat.{v, v} k) :
    D.reverse = Published.WittGroup.superReverse D := rfl

end Published.Links.SuperReverse
