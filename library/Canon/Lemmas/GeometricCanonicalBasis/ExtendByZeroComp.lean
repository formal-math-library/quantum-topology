import Canon.Lemmas.GeometricCanonicalBasis.BaseChange
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Complex

/-!
# Compositions of extensions by zero
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis.AdicComplex

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z : Scheme.{u}}

variable (ℓ X) in
/-- The extension by zero along the identity. -/
noncomputable def extendByZeroId : extendByZero ℓ (𝟙 X) ≅ 𝟭 (AdicComplex ℓ X) :=
  (extendByZeroAdjunction ℓ (𝟙 X)).leftAdjointUniq
    (Adjunction.id.ofNatIsoRight (pullbackId ℓ).symm)

/-- The extension by zero along a composition is the composition of the extensions by zero. -/
noncomputable def extendByZeroComp' {i : X ⟶ Y} {j : Y ⟶ Z} {k : X ⟶ Z} [IsOpenImmersion i]
    [QuasiCompact i] [IsOpenImmersion j] [QuasiCompact j] [IsOpenImmersion k] [QuasiCompact k]
    (w : i ≫ j = k) : extendByZero ℓ i ⋙ extendByZero ℓ j ≅ extendByZero ℓ k :=
  ((extendByZeroAdjunction ℓ i).comp (extendByZeroAdjunction ℓ j)).leftAdjointUniq
    ((extendByZeroAdjunction ℓ k).ofNatIsoRight (pullbackComp' w))

end ComparisonTheorems.GeometricCanonicalBasis.AdicComplex
