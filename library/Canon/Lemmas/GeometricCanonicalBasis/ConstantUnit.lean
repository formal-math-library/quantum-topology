import Canon.Lemmas.GeometricCanonicalBasis.BaseChange
import Canon.Lemmas.GeometricCanonicalBasis.ConstantUnitSheaf
import Canon.Lemmas.GeometricCanonicalBasis.RightDerivedSingle

/-!
# The constant sheaf and derived direct images

The constant sheaf on `X` maps to the derived direct image of the constant sheaf on `Y` along every
`f : Y ⟶ X`. This is compatible with identities and with compositions.

## Main definitions

* `AdicComplex.constantUnit`: the morphism from the constant sheaf to the derived direct image.

## Main results

* `AdicComplex.constantUnit_eq`: the morphism comes from the map of sheaves.
* `AdicComplex.constantUnit_comp`, `AdicComplex.constantUnit_id`: compositions and identities.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y Z : Scheme.{u}}

namespace AdicComplex

/-- The morphism from the constant sheaf to the derived direct image of the constant sheaf. -/
noncomputable def constantUnit (f : Y ⟶ X) :
    constant ℓ X ⟶ (pushforward ℓ f).obj (constant ℓ Y) :=
  (pullbackPushforwardAdjunction ℓ f).homEquiv _ _ (pullbackConstantIso ℓ f).hom

/-- The morphism `constantUnit` is the map of sheaves, followed by the map from the direct image to
the derived direct image. -/
theorem constantUnit_eq (f : Y ⟶ X) :
    constantUnit ℓ f = (DerivedCategory.Plus.singleFunctor _ 0).map (AdicSheaf.constantUnit ℓ f) ≫
      (AdicSheaf.pushforward ℓ f).toRightDerivedPlusSingle.app _ := by
  let t : constant ℓ X ⟶ (pushforward ℓ f).obj (constant ℓ Y) :=
    (DerivedCategory.Plus.singleFunctor _ 0).map (AdicSheaf.constantUnit ℓ f) ≫
      (AdicSheaf.pushforward ℓ f).toRightDerivedPlusSingle.app _
  have h₁ := derivedPlus_homEquiv_symm_toRightDerivedPlusSingle
    (AdicSheaf.pullbackPushforwardAdjunction ℓ f) (AdicSheaf.constantUnit ℓ f)
  have h₂ := mapDerivedPlusSingleIso_hom_app (AdicSheaf.pullback ℓ f)
    (SheafOfModules.unit (coefficientSheaf ℓ X))
  have h₃ : (pullbackConstantIso ℓ f).hom =
      ((pullbackPushforwardAdjunction ℓ f).homEquiv (constant ℓ X) (constant ℓ Y)).symm t :=
    (congrArg (· ≫ _) h₂).trans ((Category.assoc _ _ _).trans h₁.symm)
  exact (Equiv.eq_symm_apply _).1 h₃

/-- `constantUnit` along a composition. -/
theorem constantUnit_comp (g : Z ⟶ Y) (f : Y ⟶ X) :
    constantUnit ℓ f ≫ (pushforward ℓ f).map (constantUnit ℓ g) ≫
      (pushforwardComp ℓ g f).hom.app (constant ℓ Z) = constantUnit ℓ (g ≫ f) := by
  let S (X : Scheme.{u}) := DerivedCategory.Plus.singleFunctor (AdicSheaf ℓ X) 0
  have h₁ : constantUnit ℓ (g ≫ f) = (S X).map (AdicSheaf.constantUnit ℓ f) ≫
      (S X).map ((AdicSheaf.pushforward ℓ f).map (AdicSheaf.constantUnit ℓ g)) ≫
        (S X).map ((AdicSheaf.pushforwardComp ℓ g f).hom.app _) ≫
          (AdicSheaf.pushforward ℓ (g ≫ f)).toRightDerivedPlusSingle.app _ := by
    rw [constantUnit_eq, ← AdicSheaf.constantUnit_comp, Functor.map_comp, Functor.map_comp,
      Category.assoc, Category.assoc]
  have h₂ := (AdicSheaf.pushforward ℓ f).toRightDerivedPlusSingle.naturality
    (AdicSheaf.constantUnit ℓ g)
  have h₃ := toRightDerivedPlusSingle_app_comp (AdicSheaf.pushforwardComp ℓ g f)
    (SheafOfModules.unit (coefficientSheaf ℓ Z))
  rw [h₁, ← h₃, constantUnit_eq, constantUnit_eq]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (congrArg (_ ≫ ·) ((congrArg (· ≫ (pushforwardComp ℓ g f).hom.app (constant ℓ Z))
    ((pushforward ℓ f).map_comp _ _)).trans (Category.assoc _ _ _))).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂.symm).trans (Category.assoc _ _ _))

/-- `constantUnit` along the identity. -/
theorem constantUnit_id :
    constantUnit ℓ (𝟙 X) ≫ (pushforwardId ℓ).hom.app (constant ℓ X) = 𝟙 _ := by
  let S := DerivedCategory.Plus.singleFunctor (AdicSheaf ℓ X) 0
  have h₁ := toRightDerivedPlusSingle_app_congr (AdicSheaf.pushforwardId ℓ)
    (SheafOfModules.unit (coefficientSheaf ℓ X))
  have h₂ := toRightDerivedPlusSingle_app_id (SheafOfModules.unit (coefficientSheaf ℓ X))
  have h₃ := (S.map_comp _ _).symm.trans
    ((congrArg S.map (AdicSheaf.constantUnit_id ℓ)).trans (S.map_id _))
  rw [constantUnit_eq]
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) h₃)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.comp_id _))

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
