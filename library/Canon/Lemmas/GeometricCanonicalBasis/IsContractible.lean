import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# Contractible morphisms of schemes
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A morphism `a : E ⟶ X` is contractible if it has a section `s` such that the identity of `E` is
homotopic over `X` to the composition of `a` and `s`. -/
def AdicComplex.IsContractible {E X : Scheme.{u}} (a : E ⟶ X) : Prop :=
  ∃ (s : X ⟶ E) (H : 𝔸(PUnit.{u + 1}; E) ⟶ E), s ≫ a = 𝟙 X ∧
    H ≫ a = (𝔸(PUnit.{u + 1}; E) ↘ E) ≫ a ∧
    AffineSpace.homOfVector (𝟙 E) 1 ≫ H = 𝟙 E ∧ AffineSpace.homOfVector (𝟙 E) 0 ≫ H = a ≫ s

end ComparisonTheorems.GeometricCanonicalBasis
