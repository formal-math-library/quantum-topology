import Canon.Lemmas.Links2.Proofs.TwoDim.Pieces

/-!
# The planar domain of the pair of pants

The proofs take as pair of pants the band `e⁻¹ ≤ ‖z² - 1‖ ≤ e` of the plane with collars of its
three boundary curves; the official one is a disc with two round holes and radial collars.  They are
diffeomorphic, by a map that carries the collars to the collars near the boundary: those of the
two inner curves of the band to those of the two holes, and that of the outer curve to that of the
unit circle.

## Main results

* `Published2.Links.PantsDomain.exists_diffeomorph_pants`: the diffeomorphism.
-/

open scoped Manifold ContDiff

namespace Published2.Links.PantsDomain

open Canon.Manifold.PantsDomain (domain)

/-- **The planar domain of the proofs with its three collars is the official pair of pants.** -/
theorem exists_diffeomorph_pants :
    ∃ ψ : domain.Surface ≃ₘ^∞⟮(𝓡 1).prod (𝓡∂ 1), 𝓡∂ 2⟯ BordismB.pants.carrier,
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : EuclideanHalfSpace 1, t.1 0 < ε →
        (∀ u, ψ (domain.collar (.inl u, t)) = BordismB.pants.inCollar (t, u)) ∧
          ∀ u, ψ (domain.collar (.inr u, t)) = BordismB.pants.outCollar (t, u) := by
  obtain ⟨ψ, -, ⟨ε, hε, hin⟩, δ, hδ, hout⟩ := TwoDim.official_pantsMul_equiv
  refine ⟨(Manifold.EuclideanProdOverHalfSpace.diffeomorph _ _ _ ∞).trans ψ, min ε δ,
    lt_min hε hδ, fun t ht => ⟨fun u => ?_, fun u => ?_⟩⟩
  · exact hin (t, u) (ht.trans_le (min_le_left _ _))
  · exact hout (t, u) (ht.trans_le (min_le_right _ _))

end Published2.Links.PantsDomain
