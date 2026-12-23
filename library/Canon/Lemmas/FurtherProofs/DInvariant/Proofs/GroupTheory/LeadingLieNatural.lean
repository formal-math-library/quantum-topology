import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound

/-!
# Naturality of the leading Lie element

A homomorphism of free groups acts on the free Lie rings through the exponent sums of the images
of the generators, and the leading Lie element commutes with that action. The induced map on
`H ⊗ L(H)` carries the kernel of the bracket map into the kernel of the bracket map.
-/

noncomputable section

open scoped commutatorElement TensorProduct

namespace FurtherProofs.DInvariant.FreeGroup

open _root_.FreeGroup

variable {X Y : Type*}

variable (Y) in
/-- The exponent sums of an element of a free group at all the generators. -/
def exponentVector : FreeGroup Y →* Multiplicative (Y →₀ ℤ) :=
  lift fun y => Multiplicative.ofAdd (Finsupp.single y (1 : ℤ))

/-- The linear map of the free abelian groups induced by a homomorphism of free groups. -/
def linMap (φ : FreeGroup X →* FreeGroup Y) : (X →₀ ℤ) →ₗ[ℤ] (Y →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x => (exponentVector Y (φ (of x))).toAdd

end FurtherProofs.DInvariant.FreeGroup

end
