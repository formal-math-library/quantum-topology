import Canon.Lemmas.Algebra.Homology.TotalisationTermwiseShift
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.ExactTensor
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageTriangulated
import Canon.Lemmas.LanglandsSatake.Pinning.InverseImageDegreeZero

/-!
# Derived inverse images along maps with exact inverse images

If the inverse image of D-modules along `f` is exact, the derived inverse image is this functor
applied termwise. The comparison commutes with shifts and extends the one of modules in degree zero.

## Main definitions

* `LanglandsSatake.derivedInverseImageIsoOfExact`

## Main results

* `LanglandsSatake.derivedInverseImageIsoOfExact_hom_app_single`
-/

noncomputable section

universe w w' u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  DerivedCategory TopologicalSpace

namespace HomologicalComplex₂

open ComplexShape

variable {A : Type*} [Category A] [Abelian A] {B : Type*} [Category B] [Abelian B]
  [∀ L : HomologicalComplex₂ B (up ℤ) (up ℤ), L.HasTotal (up ℤ)] [HasDerivedCategory.{w} A]
  [HasDerivedCategory.{w'} B] {Φ : A ⥤ CochainComplex B ℤ} [Φ.Additive] (G : A ⥤ B) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (τ : Φ ⟶ G ⋙ HomologicalComplex.single B (up ℤ) 0) (hτ : IsQuasiIsoTotalised τ)
  (h : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy (totalisation Φ ⋙ Q))

/-- The comparison of a totalisation with the functor it resolves commutes with shifts. -/
theorem commShift_derivedTotalisationIsoOfIsQuasiIso :
    NatTrans.CommShift (derivedTotalisationIsoOfIsQuasiIso G τ hτ h).hom ℤ :=
  commShift_derivedTotalisationIsoMap G τ hτ h

/-- On an object in degree zero it is the augmentation. -/
theorem derivedTotalisationIsoOfIsQuasiIso_hom_app_single (M : A) :
    (derivedTotalisationIsoOfIsQuasiIso G τ hτ h).hom.app ((singleFunctor A 0).obj M) ≫
        (G.mapDerivedCategorySingleFunctor 0).hom.app M =
      (derivedTotalisationSingleIso h).hom.app M ≫ Q.map (τ.app M) :=
  derivedTotalisationIsoMap_hom_app_single G τ hτ h M

end HomologicalComplex₂

namespace ClassicalLanglands.RelativeBimodule

variable {X Y : TopCat.{u}} {k : Type u} [Field k] {f : X ⟶ Y}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (α : constRing Y k ⟶ R.obj)
  (T : RelativeBimodule f S.obj R.obj) [PreservesFiniteLimits T.sheafTensorOnSheaves]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} R)] [HasDerivedCategory.{w} (SheafOfModules.{u} S)]

/-- The comparison of the derived tensor product with an exact tensor product commutes with
shifts. -/
instance commShift_derivedTensorIsoOfExact :
    NatTrans.CommShift (derivedTensorIsoOfExact α T).hom ℤ :=
  HomologicalComplex₂.commShift_derivedTotalisationIsoOfIsQuasiIso T.sheafTensorOnSheaves
    (tensorResolutionAugmentation α T) (isQuasiIsoTotalised_of_exact α T) _

omit [PreservesFiniteLimits T.sheafTensorOnSheaves] in
private theorem derivedTotalisationSingleIso_eq :
    HomologicalComplex₂.derivedTotalisationSingleIso (A := SheafOfModules.{u} R)
      (B := SheafOfModules.{u} S) (tensorComplex_inverts α T) = derivedTensorSingleIso α T :=
  rfl

/-- On a module in degree zero it is the augmentation. -/
theorem derivedTensorIsoOfExact_hom_app_single (M : SheafOfModules.{u} R) :
    (derivedTensorIsoOfExact α T).hom.app ((singleFunctor _ 0).obj M) ≫
        (T.sheafTensorOnSheaves.mapDerivedCategorySingleFunctor 0).hom.app M =
      (derivedTensorSingleIso α T).hom.app M ≫
        Q.map ((tensorResolutionAugmentation α T).app M) :=
  (HomologicalComplex₂.derivedTotalisationIsoOfIsQuasiIso_hom_app_single T.sheafTensorOnSheaves
    (tensorResolutionAugmentation α T) (isQuasiIsoTotalised_of_exact α T)
      (tensorComplex_inverts α T) M).trans
        (congrArg (fun e => e.hom.app M ≫ Q.map ((tensorResolutionAugmentation α T).app M))
          (derivedTotalisationSingleIso_eq α T))

end ClassicalLanglands.RelativeBimodule

namespace LanglandsSatake

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  [PreservesFiniteLimits (transferBimodule f).sheafTensorOnSheaves]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The derived inverse image along a map with exact inverse images is the inverse image applied
termwise. -/
def derivedInverseImageIsoOfExact :
    derivedInverseImage f ≅ (transferBimodule f).sheafTensorOnSheaves.mapDerivedCategory :=
  RelativeBimodule.derivedTensorIsoOfExact (constantsHom Y) (transferBimodule f)

instance commShift_derivedInverseImageIsoOfExact :
    NatTrans.CommShift (derivedInverseImageIsoOfExact f).hom ℤ :=
  RelativeBimodule.commShift_derivedTensorIsoOfExact (constantsHom Y) (transferBimodule f)

/-- On modules in degree zero the comparison is that with the inverse image in degree zero. -/
theorem derivedInverseImageIsoOfExact_hom_app_single
    (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    (derivedInverseImageIsoOfExact f).hom.app ((singleFunctor _ 0).obj M) ≫
      ((transferBimodule f).sheafTensorOnSheaves.mapDerivedCategorySingleFunctor 0).hom.app M =
    (inverseImageToDegreeZero f).app M :=
  (RelativeBimodule.derivedTensorIsoOfExact_hom_app_single (constantsHom Y)
    (transferBimodule f) M).trans
      (congrArg ((RelativeBimodule.derivedTensorSingleIso (constantsHom Y)
        (transferBimodule f)).hom.app M ≫ ·) (Category.comp_id _).symm)

end LanglandsSatake

end
