import Canon.Lemmas.GeometricCanonicalBasis.BaseChange
import Canon.Lemmas.GeometricCanonicalBasis.Line.MateHoms

/-!
# Base change of morphisms to inverse images

Let `η : K ⟶ g^* N` be a morphism of complexes such that no nonzero morphism `h : N ⟶ f_* M`
satisfies `η ≫ g^* h = 0`. We show that the base change of `η` along `f` has the same property for
morphisms to `M`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

namespace AdicComplex

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y X' Y' : Scheme.{u}} {g' : Y' ⟶ Y} {f : Y ⟶ X} {f' : Y' ⟶ X'}
  {g : X' ⟶ X} (w : g' ≫ f = f' ≫ g)

/-- The inverse images along the two sides of a commutative square. -/
noncomputable def pullbackSwapIso :
    pullback ℓ g ⋙ pullback ℓ f' ≅ pullback ℓ f ⋙ pullback ℓ g' :=
  (conjugateIsoEquiv
    ((pullbackPushforwardAdjunction ℓ f).comp (pullbackPushforwardAdjunction ℓ g'))
    ((pullbackPushforwardAdjunction ℓ g).comp (pullbackPushforwardAdjunction ℓ f'))).symm
      (pushforwardSquareIso w)

/-- The isomorphism of inverse images corresponds to that of the direct images. -/
theorem pullbackSwapIso_hom : (pullbackSwapIso (ℓ := ℓ) w).hom = (conjugateEquiv
    ((pullbackPushforwardAdjunction ℓ f).comp (pullbackPushforwardAdjunction ℓ g'))
    ((pullbackPushforwardAdjunction ℓ g).comp (pullbackPushforwardAdjunction ℓ f'))).symm
      (pushforwardSquareIso w).hom :=
  rfl

/-- The base change of `η` kills no morphism to `M`, if `η` kills none to the direct image of
`M`. -/
theorem eq_zero_of_baseChange {K : AdicComplex ℓ X'} {N : AdicComplex ℓ X} {M : AdicComplex ℓ Y}
    (hM : Mono ((baseChange w).app M)) {η : K ⟶ (pullback ℓ g).obj N}
    (hη : ∀ h : N ⟶ (pushforward ℓ f).obj M, η ≫ (pullback ℓ g).map h = 0 → h = 0)
    {h : (pullback ℓ f).obj N ⟶ M} (hh : ((pullback ℓ f').map η ≫ (pullbackSwapIso w).hom.app N) ≫
      (pullback ℓ g').map h = 0) : h = 0 := by
  rw [baseChange_eq] at hM
  rw [pullbackSwapIso_hom, Category.assoc] at hh
  exact eq_zero_of_conjugate_comp_map (pullbackPushforwardAdjunction ℓ f)
    (pullbackPushforwardAdjunction ℓ g') (pullbackPushforwardAdjunction ℓ g)
    (pullbackPushforwardAdjunction ℓ f') (pushforwardSquareIso w).hom hη hh

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
