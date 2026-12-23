import Canon.FurtherNotions.GeometricCanonicalBasis.AdicSheaf

/-!
# The abelian category of `ℓ`-adic sheaves

We record that the sheaves of `ℚ̄_ℓ`-modules on a scheme form an abelian category. This is a
shortcut for the search of instances.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

noncomputable instance (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) : Abelian (AdicSheaf ℓ X) :=
  inferInstance

end ComparisonTheorems.GeometricCanonicalBasis
