/-
The group of a knot of Euclidean 3-space has unique products.
-/
import Canon.KnotContact.Conormal
import Canon.Lemmas.Knot.SpaceComplementGroup
import Canon.Lemmas.FurtherProofs.KnotContact.Group.Proofs.KnotGroup

/-!
# Groups of knots of `ℝ³` have unique products

The inverse stereographic projection does not change the group of a knot, and the group of a knot
in the three-sphere has unique products.

## Main results

* `KnotContact.uniqueProds_fundamentalGroup`
-/

open Set
open scoped Manifold

namespace KnotContact

/-- The group of a knot of `ℝ³` has unique products. -/
theorem uniqueProds_fundamentalGroup (K : SpaceKnot) (x : {q : Space // q ∉ K.carrier}) :
    UniqueProds (FundamentalGroup {q : Space // q ∉ K.carrier} x) := by
  have h : ({q | q ∉ K.carrier} : Set Space) = (range (K 0))ᶜ := by
    ext q
    simp [Knot.Link.carrier]
  let e : {q : Space // q ∉ K.carrier} ≃ₜ ↥(range (K 0))ᶜ := Homeomorph.setCongr h
  obtain ⟨y⟩ : Nonempty K.toSphere.complement :=
    (Knot.Link.pathConnectedSpace_complement_knot K.toSphere).nonempty
  obtain ⟨f⟩ := Knot.nonempty_mulEquiv_fundamentalGroup_complement_toSphere K (e x) y
  exact (((MulEquiv.ofBijective (FundamentalGroup.map e x)
    (FundamentalGroup.map_homeomorph_bijective e x)).trans f.symm).uniqueProds_iff).2
      (K.toSphere.uniqueProds_fundamentalGroup y)

end KnotContact
