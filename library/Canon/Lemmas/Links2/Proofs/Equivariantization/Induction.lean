import Canon.Lemmas.TensorCat.EquivariantFusion.Induced
import Canon.Lemmas.TensorCat.EquivariantObject
import Canon.Published2.Induction

/-!
# Induced equivariant objects

For an action of a finite group on an additive monoidal category the direct sum of the translates of
an object is an equivariant object. The proofs build its structure morphisms from the projections
and inclusions of the sum; they are the isomorphisms of `Published2.Induction.structureIso`, and the
induced object is that of `Published2.Induction.obj`.

## Main statements

* `Published2.Links.EquivariantInduction.indHom_eq`
* `Published2.Links.EquivariantInduction.functor_obj_ind`
-/

open CategoryTheory CategoryTheory.Limits TensorCat

universe w v u

namespace Published2.Links.EquivariantInduction

variable {G : Type w} [Group G] [Fintype G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [HasFiniteBiproducts C] (T : GroupAction G C) [∀ g, (T.F g).Additive]

/-- **The structure morphisms of an induced object.** For every action of a finite group by additive
functors on an additive monoidal category, every object `X` and every group element `h`, the
morphism of the proofs from the translate by `h` of the sum of the translates of `X` to this sum is
the official isomorphism. -/
theorem indHom_eq (X : C) (h : G) : Equivariant.indHom T X h =
    (Published2.Induction.structureIso T.toCategoryGroupAction X h).hom :=
  Equivariant.map_biproduct_hom_ext (T.F h) (Equivariant.indFamily T X) fun g =>
    (Equivariant.map_ι_indHom T X h g).trans
      (Published2.Induction.map_ι_structureIso T.toCategoryGroupAction X h g).symm

/-- **Induced equivariant objects.** For every action of a finite group by additive functors on an
additive monoidal category and every object `X`, the induced object of the proofs, seen as an
equivariant object for the underlying action on the category, is the official one. -/
theorem functor_obj_ind (X : C) :
    (EquivariantObject.equivalenceEquivariant T).functor.obj (Equivariant.ind T X) =
      Published2.Induction.obj T.toCategoryGroupAction X := by
  have key {Y : C} {u u' : ∀ g, (T.F g).obj Y ≅ Y} (h : u = u') {c c'} :
      (⟨Y, u, c⟩ : EquivariantObject T.toCategoryGroupAction) = ⟨Y, u', c'⟩ := by
    subst h
    rfl
  exact key (funext fun h => Iso.ext (indHom_eq T X h))

end Published2.Links.EquivariantInduction
