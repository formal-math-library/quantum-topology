import Canon.Bridge.Proofs.HigherBord.ChiralFieldTheory.GammaSpan
import Canon.Lemmas.Links3.Proofs.InfinityCat.RelativeNerve
import Canon.Lemmas.Links3.Proofs.Quasicategory.RelativeNerveProjection

/-!
# Isomorphisms of families of diagrams

An isomorphism of families of diagrams induces one of the families of relative nerves. For each
diagram of the family it is the value of the official relative nerve functor at the isomorphism of
diagrams. The official functor takes diagrams on a category in the universe of the values, so the
index category is lifted to it.

## Main definitions and results

* `Published3.Links.RelativeNerveFamily.nerveIso`: the two relative nerves of a diagram.
* `Published3.Links.RelativeNerveFamily.diagramFamilyIso_app`: the isomorphisms agree.
-/

universe u

open CategoryTheory

noncomputable section

namespace Published3.Links.RelativeNerveFamily

open Canon (MultiSimplex)
open HigherCat.Bridge (diagramFamilyIso)
open RelativeNerveProjection (lifted liftIso)
open RelativeNerves (relativeNerveIso mapNat_comp)

/-- The relative nerve of the proofs is the official one over the lifted index category. -/
def nerveIso {I : Type} [SmallCategory I] (F : I ⥤ SSet.{u}) :
    Canon.relativeNerve F ≅
      (relativeNerveFunctor _ ⋙ Over.forget _).obj (AsSmall.down.{0, 0, u} ⋙ F) :=
  liftIso F ≪≫ relativeNerveIso (lifted F)

/-- The isomorphism of relative nerves that an isomorphism of families of diagrams induces is, for
each diagram, the value of the official relative nerve functor. -/
theorem diagramFamilyIso_app {n : ℕ} {J : Type} [SmallCategory J]
    {F G : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (γ : F ≅ G) (j : J) :
    (diagramFamilyIso γ).app j = nerveIso (F.obj j) ≪≫
      (relativeNerveFunctor _ ⋙ Over.forget _).mapIso
        (Functor.isoWhiskerLeft AsSmall.down (γ.app j)) ≪≫ (nerveIso (G.obj j)).symm := by
  refine Iso.ext (((Iso.eq_comp_inv (nerveIso (G.obj j))).2 ?_).trans (Category.assoc _ _ _))
  exact congrArg ((liftIso (F.obj j)).hom ≫ ·)
    (mapNat_comp (Functor.whiskerLeft AsSmall.down (γ.hom.app j)))

end Published3.Links.RelativeNerveFamily
