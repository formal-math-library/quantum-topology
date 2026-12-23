import Canon.Lemmas.Knot.UnknotGroup
import Canon.Published3.Knot.UnknotGroup

/-!
# The group of the unknot

Some proofs identify with the integers the fundamental group of the complement of the knot
`Knot.unknot.toSphere`, officially this is done for the complement of the great circle
`Knot.sphereUnknot`. The two circles are equal, and the two isomorphisms agree.

## Main result

* `Published3.Links.UnknotGroup.unknotGroupEquiv_eq`: the isomorphisms agree.
-/

namespace Published3.Links.UnknotGroup

/-- The complements of the two circles are equal. -/
def complHomeomorph : ↥(Knot.unknot.toSphere.carrierᶜ) ≃ₜ ↥(Knot.sphereUnknotᶜ) :=
  .setCongr (congrArg compl Knot.carrier_unknot_toSphere_eq_greatCircle)

/-- **The group of the unknot.** The isomorphism of the group of the unknot with the integers is the
official one, at every base point. -/
theorem unknotGroupEquiv_eq (x : ↥(Knot.unknot.toSphere.carrierᶜ))
    (γ : FundamentalGroup ↥(Knot.unknot.toSphere.carrierᶜ) x) :
    Knot.unknotGroupEquiv x γ = Published3.unknotGroupEquiv (complHomeomorph x)
      (FundamentalGroup.map ⟨complHomeomorph, complHomeomorph.continuous⟩ x γ) :=
  (windingNumber_unknotAngle _ _).symm

end Published3.Links.UnknotGroup
