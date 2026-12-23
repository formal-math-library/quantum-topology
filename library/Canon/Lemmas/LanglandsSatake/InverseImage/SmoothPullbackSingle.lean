import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjection

/-!
# Inverse images of modules along smooth morphisms

For a smooth morphism `f : X ⟶ Y` of smooth schemes the bimodule `D_{X→Y}` is flat on stalks, so
the derived inverse image of a D-module in degree `n` is its inverse image `D_{X→Y} ⊗ f⁻¹M` in
degree `n`, naturally in the module, and this inverse image is exact.

## Main results

* `LanglandsSatake.derivedInverseImageSingleIso`
* `LanglandsSatake.preservesFiniteLimits_transferPullback`
* `LanglandsSatake.isZero_homology_derivedInverseImage_single`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands

namespace LanglandsSatake

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  [Smooth X.hom] [Smooth Y.hom] [Smooth f.left]

omit [Smooth X.hom] in
/-- Inverse image of D-modules along a smooth morphism is left exact. -/
theorem preservesFiniteLimits_transferPullback :
    PreservesFiniteLimits (transferBimodule f).sheafTensorOnSheaves :=
  (isStalkFlat_transferBimodule f).preservesFiniteLimits_sheafTensorOnSheaves

omit [Smooth X.hom] in
/-- Inverse image of D-modules along a smooth morphism is right exact. -/
theorem preservesFiniteColimits_transferPullback :
    PreservesFiniteColimits (transferBimodule f).sheafTensorOnSheaves :=
  (isStalkFlat_transferBimodule f).preservesFiniteColimits_sheafTensorOnSheaves

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] [Smooth f.left]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- A module placed in one degree is bounded above. -/
theorem mem_minus_singleFunctor (n : ℤ) (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    (DerivedCategory.TStructure.t (C := SheafOfModules.{u} (differentialOperatorSheaf Y))).minus
      ((DerivedCategory.singleFunctor _ n).obj M) :=
  ⟨n, inferInstanceAs (((DerivedCategory.singleFunctor _ n).obj M).IsLE n)⟩

/-- The derived inverse image along a smooth morphism of a module in degree `n` is its inverse
image in degree `n`, naturally. -/
def derivedInverseImageSingleIso (n : ℤ) :
    DerivedCategory.singleFunctor _ n ⋙ derivedInverseImage f ≅
      (transferBimodule f).sheafTensorOnSheaves ⋙
        DerivedCategory.singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) n :=
  haveI := preservesFiniteLimits_transferPullback f
  haveI := preservesFiniteColimits_transferPullback f
  let L := ObjectProperty.lift _ (DerivedCategory.singleFunctor _ n) (mem_minus_singleFunctor n)
  Functor.isoWhiskerRight (ObjectProperty.liftCompιIso _ _ (mem_minus_singleFunctor n)).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft L
      ((isStalkFlat_transferBimodule f).derivedTensorIsoOfFlat (constantsHom Y)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (ObjectProperty.liftCompιIso _ _ (mem_minus_singleFunctor n)) _ ≪≫
    (transferBimodule f).sheafTensorOnSheaves.mapDerivedCategorySingleFunctor n

omit [Smooth X.hom] in
/-- The derived inverse image along a smooth morphism of a module in degree `n` has cohomology in
degree `n` alone. -/
theorem isZero_homology_derivedInverseImage_single
    (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) {n i : ℤ} (h : i ≠ n) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj
      ((derivedInverseImage f).obj ((DerivedCategory.singleFunctor _ n).obj M))) := by
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ i).mapIso
    ((derivedInverseImageSingleIso f n).app M))
  let Q := (transferBimodule f).sheafTensorOnSheaves.obj M
  rcases h.lt_or_gt with h | h
  · exact DerivedCategory.isZero_of_isGE ((DerivedCategory.singleFunctor _ n).obj Q) n i h
  · exact DerivedCategory.isZero_of_isLE ((DerivedCategory.singleFunctor _ n).obj Q) n i h

end LanglandsSatake
