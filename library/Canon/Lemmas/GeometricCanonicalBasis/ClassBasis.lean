import Canon.Lemmas.GeometricCanonicalBasis.ConstantUnit
import Canon.Lemmas.GeometricCanonicalBasis.ShiftedBasis

/-!
# Bases of the cohomology of a scheme over another one

Let `q : X ⟶ S` be a morphism of schemes and `x` a cohomology class of `X`. We say that `1` and `x`
are a basis of the cohomology of `X` over `S` if they make the direct image of the constant sheaf of
`X` the sum of two shifted copies of the constant sheaf of `S`.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

/-- The classes `1` and `x` are a basis of the cohomology of `X` over `S`. -/
def AdicComplex.IsClassBasis {ℓ : ℕ} [Fact ℓ.Prime] {X S : Scheme.{u}} (q : X ⟶ S) {n : ℤ}
    (x : ShiftedHom (constant ℓ X) (constant ℓ X) n) : Prop :=
  IsShiftedBasis (constantUnit ℓ q) (constantUnit ℓ q ≫ x.map (pushforward ℓ q))

end ComparisonTheorems.GeometricCanonicalBasis
