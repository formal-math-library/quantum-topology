/-
Pairs of arrows of multi-simplicial spaces are arrows of the product.
-/
import Canon.Lemmas.Links3.Proofs.HigherCat.MappingSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointPairMap
import Canon.Published3.SegalSpace.MappingSpaceProduct

/-!
# Mapping spaces of products of multi-simplicial spaces

The proofs on adjoint pairs of `(∞, n)`-categories take pairs of arrows as arrows of a product by
`Canon.MultiSimplicialSpace.pairHom`.  It is the official isomorphism of mapping spaces.

## Main result

* `Published3.Links.MappingSpace.pairHom_comp_homIso`
-/

namespace Published3.Links.MappingSpace

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace

variable {n : ℕ} {X K : NUpleSimplicialSpace.{0} (n + 1)}

/-- **The mapping spaces of a product.** The map that takes an arrow `x → y` and an arrow `a → b` to
the arrow `(x, a) → (y, b)` is the official one. -/
theorem pairHom_comp_homIso (x y : X.Obj) (a b : K.Obj) :
    Canon.MultiSimplicialSpace.pairHom (X := X) (K := K) x y a b ≫
        (homIso (X := X ⊗ K) (x, a) (y, b)).hom =
      ((homIso x y).hom ⊗ₘ (homIso a b).hom) ≫
        (SegalSpace.mappingSpace.prodIso X K x y a b).hom :=
  rfl

end Published3.Links.MappingSpace
