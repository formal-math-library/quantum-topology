import Canon.Lemmas.GeometricCanonicalBasis.PullbackExact
import Canon.Lemmas.GeometricCanonicalBasis.PushforwardComp
import Canon.Lemmas.MicrolocalSheaf.Derived.Plus
import Canon.FurtherNotions.GeometricCanonicalBasis.InverseImage
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# The inverse image of complexes of `ℓ`-adic sheaves

The inverse image of sheaves of `ℚ̄_ℓ`-modules is exact. So the inverse image of complexes is left
adjoint to the derived direct image, it commutes with cohomology, and it is functorial in the
morphism of schemes. The inverse image of the constant sheaf is the constant sheaf.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X)

section Sheaf

/-- The direct image of an injective sheaf is injective. -/
instance : (AdicSheaf.pushforward ℓ f).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (AdicSheaf.pullbackPushforwardAdjunction ℓ f)

instance : (proEtBaseChange f).Final := final_of_representablyFlat _

instance : (SheafOfModules.pushforward.{u + 1} (coefficientMap ℓ f)).IsRightAdjoint :=
  (AdicSheaf.pullbackPushforwardAdjunction ℓ f).isRightAdjoint

/-- The inverse image of the constant sheaf is the constant sheaf. -/
noncomputable def AdicSheaf.pullbackUnitIso :
    (AdicSheaf.pullback ℓ f).obj (SheafOfModules.unit _) ≅ SheafOfModules.unit _ :=
  (asIso (SheafOfModules.pullbackObjUnitToUnit (F := proEtBaseChange f) (coefficientMap ℓ f)) :)

end Sheaf

section Complex

/-- The inverse image of complexes is the derived functor of the inverse image of sheaves. -/
noncomputable def AdicComplex.pullbackIso :
    AdicComplex.pullback ℓ f ≅ (AdicSheaf.pullback ℓ f).rightDerivedFunctorPlus :=
  Functor.fullyFaithfulCancelRight DerivedCategory.Plus.ι
    (rightDerivedFunctorPlusCompιIso (AdicSheaf.pullback ℓ f)).symm

/-- The inverse image of complexes is left adjoint to the derived direct image. -/
noncomputable def AdicComplex.pullbackPushforwardAdjunction :
    AdicComplex.pullback ℓ f ⊣ AdicComplex.pushforward ℓ f :=
  (AdicSheaf.pullbackPushforwardAdjunction ℓ f).derivedPlus

/-- The inverse image of complexes commutes with shifts. -/
noncomputable instance : (AdicComplex.pullback ℓ f).CommShift ℤ :=
  (AdicComplex.pullbackPushforwardAdjunction ℓ f).leftAdjointCommShift ℤ

instance : (AdicComplex.pullbackPushforwardAdjunction ℓ f).CommShift ℤ :=
  Adjunction.commShift_of_rightAdjoint _ ℤ

/-- The inverse image of complexes is triangulated. -/
instance : (AdicComplex.pullback ℓ f).IsTriangulated :=
  (AdicComplex.pullbackPushforwardAdjunction ℓ f).isTriangulated_leftAdjoint

/-- The inverse image of complexes commutes with cohomology. -/
noncomputable def AdicComplex.pullbackHomologyIso (n : ℤ) :
    AdicComplex.pullback ℓ f ⋙ DerivedCategory.Plus.homologyFunctor _ n ≅
      DerivedCategory.Plus.homologyFunctor _ n ⋙ AdicSheaf.pullback ℓ f :=
  DerivedCategory.Plus.ι.isoWhiskerLeft
    (mapDerivedCategoryHomologyIso (AdicSheaf.pullback ℓ f) n)

/-- The inverse image of a sheaf, as a complex in one degree. -/
noncomputable def AdicComplex.pullbackSingleIso (n : ℤ) :
    DerivedCategory.Plus.singleFunctor _ n ⋙ AdicComplex.pullback ℓ f ≅
      AdicSheaf.pullback ℓ f ⋙ DerivedCategory.Plus.singleFunctor _ n :=
  mapDerivedPlusSingleIso (AdicSheaf.pullback ℓ f) n

/-- The inverse image of the constant sheaf, as a complex, is the constant sheaf. -/
noncomputable def AdicComplex.pullbackConstantIso :
    (AdicComplex.pullback ℓ f).obj (AdicComplex.constant ℓ X) ≅ AdicComplex.constant ℓ Y :=
  (AdicComplex.pullbackSingleIso ℓ f 0).app _ ≪≫
    (DerivedCategory.Plus.singleFunctor _ 0).mapIso (AdicSheaf.pullbackUnitIso ℓ f)

/-- The inverse image of complexes along the identity is the identity. -/
noncomputable def AdicComplex.pullbackId : AdicComplex.pullback ℓ (𝟙 X) ≅ 𝟭 (AdicComplex ℓ X) :=
  ((AdicComplex.pullbackPushforwardAdjunction ℓ (𝟙 X)).ofNatIsoRight
    (AdicComplex.pushforwardId ℓ)).leftAdjointUniq Adjunction.id

/-- The inverse image of complexes along a composition is the composition of the inverse images. -/
noncomputable def AdicComplex.pullbackComp :
    AdicComplex.pullback ℓ f ⋙ AdicComplex.pullback ℓ g ≅ AdicComplex.pullback ℓ (g ≫ f) :=
  (((AdicComplex.pullbackPushforwardAdjunction ℓ f).comp
    (AdicComplex.pullbackPushforwardAdjunction ℓ g)).ofNatIsoRight
      (AdicComplex.pushforwardComp ℓ g f)).leftAdjointUniq
        (AdicComplex.pullbackPushforwardAdjunction ℓ (g ≫ f))

end Complex

end ComparisonTheorems.GeometricCanonicalBasis
