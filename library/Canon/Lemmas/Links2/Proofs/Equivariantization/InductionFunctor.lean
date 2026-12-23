/-
The induction functor to the equivariantization in the proofs and officially.
-/
import Canon.Lemmas.TensorCat.EquivariantFusion.InducedFunctor
import Canon.Lemmas.Links2.Proofs.Equivariantization.Induction

/-!
# The induction functor

A finite group acts on an additive monoidal category by additive monoidal functors. The induction
functor of the proofs sends an object to the direct sum of its translates; it is the official
induction functor of the underlying action on the category.

## Main definition

* `Published2.Links.EquivariantInduction.indFunctorIso`: the two induction functors are isomorphic,
  by the identities of the direct sums.
-/

open CategoryTheory CategoryTheory.Limits TensorCat

universe w v u

noncomputable section

namespace Published2.Links.EquivariantInduction

variable {G : Type w} [Group G] [Fintype G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [HasFiniteBiproducts C] (T : GroupAction G C) [∀ g, (T.F g).Additive]

/-- **The induction functor of the proofs is the official one**, for every action of a finite group
by additive functors on an additive monoidal category: its values, seen as equivariant objects for
the underlying action on the category, are isomorphic to the official ones by the identities of the
direct sums of the translates. -/
def indFunctorIso :
    Equivariant.indFunctor T ⋙ (EquivariantObject.equivalenceEquivariant T).functor ≅
      Published2.Induction.functor T.toCategoryGroupAction :=
  NatIso.ofComponents (fun X => EquivariantObject.isoMk (Iso.refl (⨁ Equivariant.indFamily T X))
    fun h => (Category.comp_id _).trans ((indHom_eq T X h).trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ _) ((T.F h).map_id _).symm))))
    fun _ => EquivariantObject.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The isomorphism is the identity of the direct sum of the translates. -/
theorem indFunctorIso_hom_app (X : C) :
    ((indFunctorIso T).hom.app X).hom = 𝟙 (⨁ Equivariant.indFamily T X) :=
  rfl

end Published2.Links.EquivariantInduction
