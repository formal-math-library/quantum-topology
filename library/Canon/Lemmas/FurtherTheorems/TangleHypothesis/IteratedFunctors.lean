import Canon.HigherCat.FunctorCategory
import Canon.Lemmas.HigherCat.InftyNCat

/-!
# Functors out of a product of (∞,n)-categories

A functor of two variables is a functor to a category of functors: for (∞,n)-categories `A`, `B` and
`C`, a category of functors from `B` to a category of functors from `A` to `C` is a category of
functors from `B × A` to `C`.

## Main definitions

* `FurtherTheorems.TangleHypothesis.iteratedFunctorCategory`: this category of functors, with its
  evaluation.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HigherCat InftyNCat

namespace FurtherTheorems.TangleHypothesis

variable {n : ℕ} {A B C : InftyNCat.{u} n}

/-- The product with `B × A` is the product with `B`, followed by the product with `A`. -/
def prodRightAssoc (A B : InftyNCat.{u} n) :
    (A.prodRight.obj B).prodRight ≅ B.prodRight ⋙ A.prodRight :=
  NatIso.ofComponents
    (fun E => (ObjectProperty.fullyFaithfulι _).preimageIso (α_ E.obj B.obj A.obj).symm)
    fun f => by
      apply ObjectProperty.hom_ext
      refine CartesianMonoidalCategory.hom_ext _ _
        (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_ <;> simp [InftyNCat.prodRight]

/-- The same for morphisms of the homotopy category. -/
theorem hoProdRightMap_comp_prodRightAssoc {E E' : InftyNCat.{u} n}
    (H : (levelwiseWeakEquivalences.{u} n).Q.obj E ⟶ (levelwiseWeakEquivalences.{u} n).Q.obj E') :
    hoProdRightMap (A.prodRight.obj B) H ≫
        (levelwiseWeakEquivalences.{u} n).Q.map ((prodRightAssoc A B).hom.app E') =
      (levelwiseWeakEquivalences.{u} n).Q.map ((prodRightAssoc A B).hom.app E) ≫
        hoProdRightMap A (hoProdRightMap B H) := by
  let τ : (levelwiseWeakEquivalences.{u} n).Q ⋙ (A.prodRight.obj B).hoProdRight ⟶
      (levelwiseWeakEquivalences.{u} n).Q ⋙ B.hoProdRight ⋙ A.hoProdRight :=
    { app := fun E => (levelwiseWeakEquivalences.{u} n).Q.map ((prodRightAssoc A B).hom.app E)
      naturality := fun E E' f => by
        refine ((levelwiseWeakEquivalences.{u} n).Q.map_comp _ _).symm.trans
          (Eq.trans ?_ ((levelwiseWeakEquivalences.{u} n).Q.map_comp _ _))
        exact congrArg _ ((prodRightAssoc A B).hom.naturality f) }
  have h := (Localization.Construction.natTransExtension τ).naturality H
  rw [Localization.Construction.natTransExtension_app,
    Localization.Construction.natTransExtension_app,
    Localization.Construction.NatTransExtension.app_eq,
    Localization.Construction.NatTransExtension.app_eq] at h
  exact h

/-- The category of functors from `B` to the category of functors from `A` to `C`, as the category
of functors from `B × A` to `C`. -/
noncomputable def iteratedFunctorCategory (F : FunctorCategory A C) (G : FunctorCategory B F.obj) :
    FunctorCategory (A.prodRight.obj B) C where
  obj := G.obj
  ev := (levelwiseWeakEquivalences.{u} n).Q.map ((prodRightAssoc A B).hom.app G.obj) ≫
    hoProdRightMap A G.ev ≫ F.ev
  bijective E := by
    have h (H : (levelwiseWeakEquivalences.{u} n).Q.obj E ⟶
        (levelwiseWeakEquivalences.{u} n).Q.obj G.obj) : hoProdRightMap (A.prodRight.obj B) H ≫
          (levelwiseWeakEquivalences.{u} n).Q.map ((prodRightAssoc A B).hom.app G.obj) ≫
            hoProdRightMap A G.ev ≫ F.ev =
        (levelwiseWeakEquivalences.{u} n).Q.map ((prodRightAssoc A B).hom.app E) ≫
          hoProdRightMap A (hoProdRightMap B H ≫ G.ev) ≫ F.ev := by
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ hoProdRightMap A G.ev ≫ F.ev)
        (hoProdRightMap_comp_prodRightAssoc H)).trans ?_
      refine (Category.assoc _ _ _).trans (congrArg _ ?_)
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ F.ev) (hoProdRightMap_comp A (hoProdRightMap B H) G.ev).symm)
    refine (congrArg Function.Bijective (funext h)).mpr ?_
    exact ((((levelwiseWeakEquivalences.{u} n).Q.mapIso
      ((prodRightAssoc A B).app E)).symm.homFromEquiv).bijective).comp
        ((F.bijective (B.prodRight.obj E)).comp (G.bijective E))

end FurtherTheorems.TangleHypothesis
