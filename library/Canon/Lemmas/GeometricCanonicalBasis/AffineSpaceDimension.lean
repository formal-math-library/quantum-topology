import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# The dimension of affine space

Affine space of dimension `n` over a field has Krull dimension `n` as a topological space.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- The dimension of the affine space with the coordinates `n` over a field. -/
theorem topologicalKrullDim_affineSpace (n : Type u) [Finite n] (k : Type u) [Field k] :
    topologicalKrullDim 𝔸(n; Spec (.of k)) = Nat.card n := by
  have e := (AffineSpace.SpecIso n (.of k)).hom.homeomorph
  refine (IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph).trans ?_
  refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := MvPolynomial n k)).trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

end ComparisonTheorems.GeometricCanonicalBasis
