/-
Knots of Euclidean 3-space with matching groups near the knots.
-/
import Canon.KnotContact.Conormal
import Canon.Lemmas.Knot.ConormalR3.Proofs.CommensurableTori
import Canon.Lemmas.Knot.ConormalR3.TubeLoops
import Canon.Lemmas.Knot.SpaceComplementGroup

/-!
# Knots whose groups match near the knots

If an isomorphism of the groups of two knots of `ℝ³` matches the loops near the knots, then it
makes the groups of the boundary tori of tubes commensurable, so the knots are isotopic or mirror
images.

## Main results

* `KnotContact.ambientIsotopic_of_matchesLoopsNear`
-/

open FundamentalGroup Set
open scoped Manifold

namespace KnotContact

/-- The complement of a knot of `ℝ³` is path-connected. -/
theorem pathConnectedSpace_compl_carrier (K : SpaceKnot) : PathConnectedSpace ↥K.carrierᶜ := by
  have h : K.carrier = range (K 0) := by
    ext q
    simp [Knot.Link.carrier]
  rw [h]
  exact Knot.pathConnectedSpace_compl_range K

/-- **Knots of `ℝ³` whose groups match near the knots** are isotopic or mirror images. -/
theorem ambientIsotopic_of_matchesLoopsNear {K K' : SpaceKnot} {m : ↥K.carrierᶜ}
    {m' : ↥K'.carrierᶜ} {θ : FundamentalGroup ↥K.carrierᶜ m ≃* FundamentalGroup ↥K'.carrierᶜ m'}
    (h : MatchesLoopsNear θ) :
    Skein.AmbientIsotopic 𝓘(ℝ, Space) K.carrier K'.carrier ∨
      Skein.AmbientIsotopic 𝓘(ℝ, Space) K.mirror.carrier K'.carrier := by
  obtain ⟨T⟩ := Knot.Tube.nonempty K
  obtain ⟨T'⟩ := Knot.Tube.nonempty K'
  have hK := pathConnectedSpace_compl_carrier K
  have hK' := pathConnectedSpace_compl_carrier K'
  obtain ⟨φ, g, n, hn, hg⟩ := h.exists_mulEquiv T.isGroupNear T'.isGroupNear
    (hK.somePath _ _) (hK'.somePath _ _)
  exact Knot.ambientIsotopic_or_mirror_of_commensurable T T' φ hn hg

end KnotContact
