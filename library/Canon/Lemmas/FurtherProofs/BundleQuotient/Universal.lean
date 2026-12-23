/-
Affine quotients are universal for invariant maps to arbitrary schemes.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.Coequalizer
import Canon.Lemmas.FurtherProofs.BundleQuotient.InvariantMap
import Canon.Lemmas.FurtherProofs.BundleQuotient.Quotient

/-!
# The universal property of affine quotients

Let `B` be a comodule algebra over a commutative bialgebra with a normalised integral.  Over every
open part of the spectrum of the invariants, an invariant map to any scheme factors through the
quotient in exactly one way.

## Main results

* `RightComodule.IsAlgebraCoaction.existsUnique_factor`: the universal property.
-/

universe u

open AlgebraicGeometry CategoryTheory

namespace RightComodule.IsAlgebraCoaction

variable {k H B : Type u} [CommRing k] [CommRing H] [Bialgebra k H] [CommRing B] [Algebra k B]
  {P : RightComodule k H B} (hP : P.IsAlgebraCoaction) {μ : H →ₗ[k] k}

/-- **The quotient is universal**: over every open part of the quotient an invariant map to a
scheme factors uniquely. -/
theorem existsUnique_factor (hμ : IsNormalizedIntegral μ)
    (U : (Spec (.of hP.invariantSubalgebra)).Opens) {Z : Scheme.{u}}
    (f : (hP.toQuotient ⁻¹ᵁ U).toScheme ⟶ Z) (hf : hP.IsInvariantMap _ f) :
    ∃! g : U.toScheme ⟶ Z, (hP.toQuotient ∣_ U) ≫ g = f :=
  (hP.isAveraging hμ).existsUnique_desc (isPullback_morphismRestrict hP.toQuotient U) f
    fun _ a b e ha hb _ ↦ hf a b e ha hb

end RightComodule.IsAlgebraCoaction
