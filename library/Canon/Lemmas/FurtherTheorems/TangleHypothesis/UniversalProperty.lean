import Canon.HigherCat.FunctorCategory
import Canon.Lemmas.Checks.FunctorSpace.Diagrams
import Canon.Lemmas.Checks.Localization.Evaluation
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.EvaluationFamily

/-!
# The levelwise functor category has the universal property

For `(∞, n)`-categories `A` and `C` the levelwise functor category from `A` to `C`, whose cells are
the coherent maps out of the products of `A` with the walking cells, carries an evaluation that
makes it a functor category in the homotopy category of `(∞, n)`-categories.

## Main definitions

* `FurtherTheorems.TangleHypothesis.levelwiseFunctorCategory A C`: the functor category.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HigherCat HigherCat.InftyNCat

namespace FurtherTheorems.TangleHypothesis

variable {n : ℕ} (A C : InftyNCat.{u} n)

/-- The product with an `(∞, n)`-category is the levelwise product. -/
def prodRightIso : A.prodRight ⋙ toSpaces n ≅
    toSpaces n ⋙ (Functor.whiskeringLeft _ _ SSet.{u}).obj (𝟭 _) ⋙ tensorLeft A.obj :=
  NatIso.ofComponents (fun E => β_ E.obj A.obj) fun f => by
    change lift (fst _ A.obj ≫ f.hom) (snd _ _) ≫ (β_ _ _).hom = (β_ _ _).hom ≫ A.obj ◁ f.hom
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

/-- The levelwise functor category of two `(∞, n)`-categories. -/
abbrev levelwiseObj : InftyNCat.{u} n :=
  ⟨coherentHom (𝟭 _) A.obj C.obj,
    Checks.FunctorSpace.isCompleteNFoldSegal_diagrams C.property A.obj⟩

/-- The levelwise functor category has an evaluation. -/
theorem exists_levelwiseEv : ∃ ev : A.hoProdRight.obj
    ((levelwiseWeakEquivalences.{u} n).Q.obj (levelwiseObj A C)) ⟶
      (levelwiseWeakEquivalences.{u} n).Q.obj C, ∀ E, Function.Bijective
        fun F : (levelwiseWeakEquivalences.{u} n).Q.obj E ⟶
          (levelwiseWeakEquivalences.{u} n).Q.obj (levelwiseObj A C) =>
            A.hoProdRight.map F ≫ ev := by
  obtain ⟨e, he⟩ := exists_equiv_coherentHom (levelwiseWeakEquivalences.{u} n).Q isReplete_toSpaces
    (levelwiseWeakEquivalences.{u} n).Q (levelwiseObj A C).property (prodRightIso A)
  exact Checks.LocalizedHom.exists_bijective_comp _ (levelwiseWeakEquivalences n) (Iso.refl _) e he

/-- **The levelwise functor category** with its evaluation is a functor category: the isomorphism
classes of functors to it are those of functors out of the product. -/
noncomputable def levelwiseFunctorCategory : FunctorCategory A C where
  obj := levelwiseObj A C
  ev := (exists_levelwiseEv A C).choose
  bijective := (exists_levelwiseEv A C).choose_spec

end FurtherTheorems.TangleHypothesis
