import Canon.Lemmas.GeometricCanonicalBasis.BaseChange
import Canon.Lemmas.GeometricCanonicalBasis.ConstantUnit

/-!
# The base change map of the constant sheaf

The base change map of a commutative square takes the morphism from the constant sheaf to its direct
image to the morphism of the same kind for the other side of the square.

## Main results

* `AdicComplex.constantUnit_comp'`: the constant sheaf and compositions.
* `AdicComplex.map_constantUnit_comp_baseChange`: the base change map.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

namespace AdicComplex

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z X' Y' : Scheme.{u}}

/-- `constantUnit` along a composition `k` of `g` and `f`. -/
theorem constantUnit_comp' {g : Z ⟶ Y} {f : Y ⟶ X} {k : Z ⟶ X} (w : g ≫ f = k) :
    constantUnit ℓ f ≫ (pushforward ℓ f).map (constantUnit ℓ g) ≫
      (pushforwardComp' w).hom.app (constant ℓ Z) = constantUnit ℓ k := by
  subst w
  rw [← constantUnit_comp]
  exact congrArg (_ ≫ _ ≫ ·) (Category.comp_id _)

/-- The base change map of the constant sheaf. -/
theorem map_constantUnit_comp_baseChange {g' : Y' ⟶ Y} {f : Y ⟶ X} {f' : Y' ⟶ X'} {g : X' ⟶ X}
    (w : g' ≫ f = f' ≫ g) :
    (pullback ℓ g).map (constantUnit ℓ f) ≫ (baseChange w).app (constant ℓ Y) ≫
        (pushforward ℓ f').map (pullbackConstantIso ℓ g').hom =
      (pullbackConstantIso ℓ g).hom ≫ constantUnit ℓ f' := by
  apply ((pullbackPushforwardAdjunction ℓ g).homEquiv _ _).injective
  have h₁ := unit_app_comp_map_mate_app (pullbackPushforwardAdjunction ℓ g')
    (pullbackPushforwardAdjunction ℓ g) (pushforwardSquareIso w).hom (constant ℓ Y)
  have h₂ := (pushforwardSquareIso (ℓ := ℓ) w).hom.naturality (pullbackConstantIso ℓ g').hom
  have h₃ : constantUnit ℓ g' = (pullbackPushforwardAdjunction ℓ g').unit.app _ ≫
    (pushforward ℓ g').map (pullbackConstantIso ℓ g').hom := Adjunction.homEquiv_unit _ _ _ _
  have h₄ : (pushforwardSquareIso w).hom.app (constant ℓ Y') ≫
      (pushforwardComp' (rfl : f' ≫ g = _)).hom.app (constant ℓ Y') =
        (pushforwardComp' w).hom.app (constant ℓ Y') := by
    simp [pushforwardSquareIso]
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit, baseChange_eq,
    ← cancel_mono ((pushforwardComp' (rfl : f' ≫ g = _)).hom.app (constant ℓ Y')), Category.assoc]
  refine Eq.trans ?_ ((constantUnit_comp' w).trans ((constantUnit_comp' rfl).symm.trans
    (Category.assoc _ _ _).symm))
  refine congrArg (constantUnit ℓ f ≫ ·) ?_
  rw [h₃, Functor.map_comp]
  simp only [Functor.comp_map] at h₂
  simp only [Category.assoc]
  rw [reassoc_of% h₁, ← reassoc_of% h₂, h₄]

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
