import Canon.Lemmas.GeometricCanonicalBasis.PushforwardComp
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-!
# The constant sheaf and direct images

The constants on `X` map to the direct image of the constants on `Y` along every `f : Y ⟶ X`. This
is compatible with identities and with compositions.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis.AdicSheaf

variable (ℓ : ℕ) [Fact ℓ.Prime] {X Y Z : Scheme.{u}}

/-- The map from the constants to the direct image of the constants. -/
noncomputable def constantUnit (f : Y ⟶ X) : SheafOfModules.unit (coefficientSheaf ℓ X) ⟶
    (AdicSheaf.pushforward ℓ f).obj (SheafOfModules.unit (coefficientSheaf ℓ Y)) :=
  SheafOfModules.unitToPushforwardObjUnit (coefficientMap ℓ f)

/-- `constantUnit` along a composition. -/
theorem constantUnit_comp (g : Z ⟶ Y) (f : Y ⟶ X) :
    constantUnit ℓ f ≫ (AdicSheaf.pushforward ℓ f).map (constantUnit ℓ g) ≫
      (AdicSheaf.pushforwardComp ℓ g f).hom.app _ = constantUnit ℓ (g ≫ f) := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_))
  refine ULift.down_injective (Subtype.ext (ContinuousMap.ext fun x ↦ ?_))
  exact congrArg s.down.1 (congrArg (fun h ↦ h.base.hom x)
    (proEtBaseChangeComp_hom_app_left_fst_fst g f U.unop))

/-- `constantUnit` along the identity. -/
theorem constantUnit_id :
    constantUnit ℓ (𝟙 X) ≫ (AdicSheaf.pushforwardId ℓ).hom.app _ = 𝟙 _ := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_))
  refine ULift.down_injective (Subtype.ext (ContinuousMap.ext fun x ↦ ?_))
  exact congrArg s.down.1 (congrArg (fun h ↦ h.left.base.hom x)
    (proEtBaseChangeId.inv_hom_id_app U.unop))

end ComparisonTheorems.GeometricCanonicalBasis.AdicSheaf
