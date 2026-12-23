/-
Enhanced knot contact homology is a complete invariant.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Group.Proofs.PeripheralDiffeomorph
import Canon.Lemmas.FurtherProofs.KnotContact.Group.Proofs.PeripheralHomeomorph
import Canon.Lemmas.FurtherProofs.KnotContact.Top.Proofs.EnhancedGroup

/-!
# Enhanced knot contact homology is complete

An isomorphism of the triples of two knots gives one of their groups with the peripheral pairs.  It
comes from a diffeomorphism of the sphere that carries the one knot to the other.

## Main results

* `KnotContact.isotopicB_of_hasCordTriple`
-/

noncomputable section

open scoped Manifold

namespace KnotContact

/-- **Enhanced knot contact homology is complete**, if each knot has choices with the triple of
cords. -/
theorem isotopicB_of_hasCordTriple
    (hcord : ∀ K : SpaceKnot, ∃ K₁ : SpaceKnot, K₁.IsotopicB K ∧
      ∃ C : LinkChoices K₁, C.HasCordTriple) {K K' K₁ K₁' : SpaceKnot} {C : LinkChoices K₁}
    {C' : LinkChoices K₁'} (h : K₁.IsotopicB K) (h' : K₁'.IsotopicB K')
    (hCC' : C.IsomorphicFixingTorus C') : K.IsotopicB K' := by
  obtain ⟨K₀, hK₀, -, x, t, ht, -⟩ := hcord K
  obtain ⟨K₀', hK₀', -, x', t', ht', -⟩ := hcord K'
  obtain ⟨φ, hm, hl, -⟩ := exists_mulEquiv_of_hasCordTriple hcord (h.trans hK₀.symm)
    (h'.trans hK₀'.symm) hCC' ht ht'
  obtain ⟨T, -, hT, γ, h3, h4⟩ := ht
  obtain ⟨T', -, hT', γ', h3', h4'⟩ := ht'
  rw [← h3, ← h3'] at hm
  rw [← h4, ← h4'] at hl
  obtain ⟨F, hF⟩ := T.exists_homeomorph_of_mulEquiv T' γ γ' φ hm hl
  obtain ⟨Φ, hΦ⟩ := T.exists_diffeomorph_of_homeomorph T' F hF
  have h5 := T.isotopicB_of_diffeomorph T' hT hT' Φ hΦ
  rw [Lasagna.associatedSphereLink_eq, Lasagna.associatedSphereLink_eq] at h5
  exact hK₀.symm.trans ((Knot.Link.isotopic_toSphere_iff.1 h5).trans hK₀')

end KnotContact

end
