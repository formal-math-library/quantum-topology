/-
The signature weights of the circle pseudomonoid are no choice.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.SignatureFunctional
import Canon.Lemmas.FurtherTheory.SignatureCircle.Normalisation

/-!
# The signature weights of the circle

Closed oriented 4-manifolds of signature zero bound, so the signature weights in the definition of
the circle pseudomonoid of a componentwise-signature bordism bicategory are no choice: once the
bounding surface is a disc and the bounding 3-manifolds are balls, the laws force them, up to an
automorphism of the unit.

## Main results

* `FurtherTheory.SignatureCircle.exists_isCirclePseudomonoid_changeUnit`
-/

open CategoryTheory Bicategory Bordism BordismB BordismPresentation.Signature
open Bordism.ComponentwiseSignatureBordismBicategory.IsCirclePseudomonoid

namespace FurtherTheory.SignatureCircle

variable {B : ComponentwiseSignatureBordismBicategory} {P : BalancedPseudomonoid B.toSymMonBicat}

/-- **The weights of the circle are forced.**  Let the balanced pseudomonoid `P` be the circle after
the bounding manifolds are forgotten, with a disc as bounding surface and balls as bounding
3-manifolds.  Then its associator, its braiding and its twist have signature weight zero, and an
automorphism of its unit over the class of the identity makes it the circle pseudomonoid. -/
theorem exists_isCirclePseudomonoid_changeUnit (hP : B.cells.IsCirclePseudomonoid P)
    (hd : IsDiscBounded (B.obj P.carrier)) (hm : IsBallBounded (B.hom P.mul))
    (hu : IsBallBounded (B.hom P.one)) :
    ((B.hom₂ P.assoc.hom).HasZeroSignature ∧ (B.hom₂ P.braid.hom).HasZeroSignature ∧
      (B.hom₂ P.twist.hom).HasZeroSignature) ∧
    ∃ s : P.one ≅ P.one, (B.hom₂ s.hom).bordismClass = (B.hom₂ (𝟙 P.one)).bordismClass ∧
      B.IsCirclePseudomonoid (changeUnit P s) := by
  obtain ⟨ha, hb, ht, -⟩ := hasZeroSignature_of_isBallBounded hd hm hu
  exact ⟨⟨ha, hb, ht⟩, exists_changeUnit_isCirclePseudomonoid
    ((injective_iff_map_eq_zero _).2 fun _ => signatureHom_eq_zero_iff.1) hP hd hm hu⟩

end FurtherTheory.SignatureCircle
