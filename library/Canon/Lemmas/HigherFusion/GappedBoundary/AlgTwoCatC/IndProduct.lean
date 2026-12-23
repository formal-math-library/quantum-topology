/-
Ind-completion of products of braided tensor categories in finitely cocomplete categories.
-/
import Canon.Lemmas.SharedLemmasB.IndCompletions.Products
import Canon.Lemmas.CategoryTheory.IndDiagram.MonoidalFunctor
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.IndObjects

/-!
# Ind-completion of products

* `HigherFusion.BrTensorCatC.Product.ind`: a Deligne–Kelly product of braided tensor categories in
  finitely cocomplete categories becomes one in the presentable setting.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat IndDiagram

open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace HigherFusion

variable {k : Type u} [Field k]

/-- A monoidal functor isomorphic to one that is braided for pairs is so. -/
theorem isProdBraided_transport {C D E : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [Category* D] [MonoidalCategory D] [BraidedCategory D] [Category* E]
    [MonoidalCategory E] [BraidedCategory E] {F G : C × D ⥤ E} [F.Monoidal] (i : F ≅ G)
    (h : IsProdBraided F) :
    letI : G.Monoidal := .transport i
    IsProdBraided G := by
  intro X X' Y Y'
  rw [Functor.Monoidal.transport_μ, Functor.Monoidal.transport_μ, Category.assoc, Category.assoc,
    ← i.hom.naturality, reassoc_of% h X X' Y Y', BraidedCategory.braiding_naturality_assoc]
  rfl

/-- A Deligne–Kelly product of finitely cocomplete categories becomes, on ind-completions, one of
locally presentable categories. -/
theorem isDeligneKellyProduct_map₂ {A B P : Type (u + 1)} [Category.{u} A] [Preadditive A]
    [Linear k A] [HasFiniteColimits A] [EssentiallySmall.{u} A] [Category.{u} B] [Preadditive B]
    [Linear k B] [HasFiniteColimits B] [EssentiallySmall.{u} B] [Category.{u} P] [Preadditive P]
    [Linear k P] [HasFiniteColimits P] [EssentiallySmall.{u} P] {T : A ⥤ B ⥤ P}
    (hT : TensorCat.IsDeligneKellyProduct k T) : PrTensor.IsDeligneKellyProduct k (map₂ T) :=
  SharedLemmasB.IndCompletions.isDeligneKellyProduct_of_restriction isIndCompletion_embed
    (isRightExactLinear_embed k A) isIndCompletion_embed (isRightExactLinear_embed k B)
    isIndCompletion_embed (isRightExactLinear_embed k P) hT
    (isCocontinuousBilinear_map₂ hT.rexBifunctor) (compEmbedIso T).symm

/-- The ind-completion of a Deligne–Kelly product of braided tensor categories. -/
noncomputable def BrTensorCatC.Product.ind {A B P : BrTensorCatC k}
    (T : BrTensorCatC.Product A B P) : BrTensCat.Product A.ind B.ind P.ind :=
  let i : T.functor ≅ Functor.uncurry.obj (Functor.curry.obj T.functor) :=
    (Functor.currying.counitIso.app T.functor).symm
  letI : (Functor.uncurry.obj (Functor.curry.obj T.functor)).Monoidal := .transport i
  { functor := Functor.uncurry.obj (map₂ (Functor.curry.obj T.functor))
    monoidal := monoidalUncurry (Functor.curry.obj T.functor)
    isProdBraided := fun (X X' : IndDiagram A.carrier) (Y Y' : IndDiagram B.carrier) =>
      hom_ext fun j => congrArg Point.mk
      (isProdBraided_transport i T.isProdBraided (X.F.obj j.1.1) (X'.F.obj j.2.1) (Y.F.obj j.1.2)
        (Y'.F.obj j.2.2))
    isDeligneKellyProduct := (isDeligneKellyProduct_map₂ T.isDeligneKellyProduct).of_iso
      (Functor.currying.unitIso.app _) }

end HigherFusion
