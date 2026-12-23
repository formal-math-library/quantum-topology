import Canon.Lemmas.GeometricCanonicalBasis.Generation.Constructible

/-!
# Direct images along integral morphisms commute with base change

For constructible complexes on noetherian schemes over an algebraically closed field in which `ℓ` is
invertible, and for their inverse images on arbitrary schemes, the derived direct images along
integral morphisms commute with every base change.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis.AdicComplex

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {k : Type u} [Field k] [IsAlgClosed k]
  [NeZero (ℓ : k)]

/-- Direct images of the constant sheaf along integral morphisms commute with base change. -/
theorem commutesWithIntegral_constant (X : Scheme.{u}) :
    CommutesWithIntegral (Spec (.of k)) (constant ℓ X) where
  commutesWithBaseChange c a z _ := ObjectProperty.prop_of_iso (CommutesWithBaseChange a)
    (pullbackConstantIso ℓ c).symm ⟨fun sq ↦ isIso_baseChange_constant_of_isIntegralHom z sq⟩

/-- The derived direct images of the inverse images of constructible complexes along integral
morphisms commute with every base change. -/
theorem IsConstructible.commutesWithIntegral [IsNoetherian X] (x : X ⟶ Spec (.of k))
    {K : AdicComplex ℓ X} (hK : K.IsConstructible) : CommutesWithIntegral (Spec (.of k)) K :=
  hK.prop x isClosedUnderApproximation_commutesWithIntegral fun _ ⟨T, h, _, ⟨e⟩⟩ ↦
    ObjectProperty.prop_of_iso (CommutesWithIntegral (Spec (.of k))) e.symm
      ((commutesWithIntegral_constant T).pushforward h x)

end ComparisonTheorems.GeometricCanonicalBasis.AdicComplex
