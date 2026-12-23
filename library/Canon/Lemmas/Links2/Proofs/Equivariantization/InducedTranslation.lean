import Canon.Lemmas.Links2.Proofs.Equivariantization.InducedModule
import Canon.Lemmas.TensorCat.Gauging.Recovery.InducedTranslation
import Canon.Published2.DeEquivariantization.InducedTranslation

/-!
# Induced modules and the action of the group

A finite group `G` acts on a linear monoidal category `C`.  The module induced from the translate
`T_g X` of an object `X` is the translate by `g` of the module induced from `X`.  The isomorphism of
the proofs is the official one.

## Main result

* `Published2.Links.EquivariantInduction.indTranslationIso_eq`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.Gauging

universe v u w

noncomputable section

namespace Published2.Links.EquivariantInduction

variable {k : Type w} [Field k] {G : Type w} [Group G] [Fintype G] [DecidableEq G]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {a : GroupAction G C} {T : CentralFunctor (Rep.FinDim k G) (Equivariant a)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((T.toFunctor ⋙ Center.forget (Equivariant a)).obj V).obj)}
  (he : Equivariant.IsRepEmbeddingVia (T.toFunctor ⋙ Center.forget (Equivariant a)) e)
  {P : RegularPoints T}
  (hP : ∀ x, P.point x = e (Rep.FinDim.regularAlgebraMon k G).X (Pi.single x (1 : k) : G → k))
  [HasFiniteBiproducts C] [MonoidalPreadditive C] [∀ g, (a.F g).Linear k] [∀ g, (a.F g).Additive]

/-- **Induction commutes with the action of the group.**  In the setting of
`Published2.Links.EquivariantInduction.indModuleFunctorIso`, which identifies the induced modules of
the proofs with the official ones, the isomorphism of the proofs from the module induced from
`T_g X` to the translate by `g` of the module induced from `X` is the official one, for every `g`
and naturally in `X`. -/
theorem indTranslationIso_eq (g : G) :
    P.indTranslationIso g ≪≫
        Functor.isoWhiskerRight (indModuleFunctorIso he hP) (T.translationFunctor g) =
      Functor.isoWhiskerLeft (a.F g) (indModuleFunctorIso he hP) ≪≫
        DeEquivariantization.inducedTranslation he g := by
  refine Iso.ext (NatTrans.ext (funext fun X => Mod.hom_ext _ _ (Equivariant.hom_ext ?_)))
  change RegularPoints.translationHom g X ≫ 𝟙 _ =
    𝟙 _ ≫ (DeEquivariantization.sumTranslation a.toCategoryGroupAction g X).hom
  rw [Category.comp_id, Category.id_comp]
  exact biproduct.hom_ext' _ _ fun x => (RegularPoints.ι_translationHom g X x).trans
    (DeEquivariantization.ι_sumTranslation a.toCategoryGroupAction g x X).symm

end Published2.Links.EquivariantInduction
