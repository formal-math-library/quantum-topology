import Canon.Lemmas.TensorCat.CategoryGroupAction
import Canon.Lemmas.TensorCat.Gauging.CrossedFunctor
import Canon.Published2.EquivariantFunctor.Basic

/-!
# The inverse of an equivariant equivalence

An equivalence between monoidal categories with actions of a group, with isomorphisms which make it
equivariant, has an equivariant inverse. The isomorphisms `inverseComparison` of the inverse are
those of the official construction `Published2.EquivariantFunctor.inverseIso` for the underlying
actions on the categories.

## Main statements

* `Published2.Links.EquivariantInverse.inverseComparison_eq`
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v v' u u'

namespace Published2.Links.EquivariantInverse

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] {T : GroupAction G C} {T' : GroupAction G D}

/-- **The isomorphisms of the inverse of an equivariant equivalence.** For every equivalence `E`
between monoidal categories with actions of a group and all isomorphisms `e g` which exchange the
functor of `E` with the translations by `g`, the isomorphisms of the inverse in the proofs are the
official ones. -/
theorem inverseComparison_eq (E : C ≌ D) (e : ∀ g : G, T.F g ⋙ E.functor ≅ E.functor ⋙ T'.F g)
    (g : G) : Equivariant.inverseComparison E e g =
      Published2.EquivariantFunctor.inverseIso (T := T.toCategoryGroupAction)
        (T' := T'.toCategoryGroupAction) E e g := by
  ext Y
  rw [Equivariant.inverseComparison_hom_app]
  simp only [Published2.EquivariantFunctor.inverseIso, NatIso.ofComponents_hom_app,
    Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rfl

end Published2.Links.EquivariantInverse
