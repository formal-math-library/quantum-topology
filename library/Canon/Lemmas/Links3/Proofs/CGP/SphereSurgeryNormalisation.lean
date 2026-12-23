/-
The normalisation of a surgery of the three-sphere is the official normalisation factor.
-/
import Canon.Bridge.Proofs.CGP.Colours
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Comparison
import Canon.Published3.CGP.SurgeryNormalisation

/-!
# The normalisation of a surgery of the sphere

Some proofs use the scalar `Canon.SphereSurgery.normalisation` of a surgery on a framed link of
space that gives back the three-sphere. It is the official normalisation factor `Δ₊^p Δ₋^s` of the
linking matrix of the framed link.

## Main results

* `Published3.Links.SphereSurgeryNormalisation.normalisation_eq`: the factor of the linking matrix.
-/

namespace Published3.Links.SphereSurgeryNormalisation

variable {n : ℕ} (P : Canon.SphereSurgery) (r : ℕ) [r.AtLeastTwo]

/-- **The normalisation of a surgery.**  The normalisation of a surgery of the sphere is the
official factor `Δ₊^p Δ₋^s` with the official constants, for the official linking matrix of the
framed link in the sphere that has the framing numbers as framings. -/
theorem normalisation_eq (e : Fin n ≃ Fin P.link.numComponents) :
    P.normalisation r = surgeryNormalisation (CGP.deltaPlus r) (CGP.deltaMinus r)
      ((Knot.IntFramedLink.ofPeriodOne P.link e).toSphere.toLink.linkingMatrix
        (Knot.IntFramedLink.ofPeriodOne P.link e).toSphere.framing) := by
  have : NeZero r := ⟨(two_pos.trans_le (Nat.AtLeastTwo.prop (n := r))).ne'⟩
  rw [surgeryNormalisation, Knot.IntFramedLink.posInertia_linkingMatrix_ofPeriodOne,
    Knot.IntFramedLink.negInertia_linkingMatrix_ofPeriodOne, Canon.SphereSurgery.normalisation,
    CGP.Bridge.deltaPlus_eq, CGP.Bridge.deltaMinus_eq]

end Published3.Links.SphereSurgeryNormalisation
