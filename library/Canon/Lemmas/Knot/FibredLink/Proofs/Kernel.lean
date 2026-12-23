/-
A link is fibred exactly when its total linking number has finitely generated kernel.
-/
import Canon.Knot.CrowellMurasugi.Proofs.InducedBundle
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.Irreducible
import Canon.Lemmas.Knot.FibredLink.TotalLinking
import Canon.Manifold3.Stallings.Proofs

/-!
# Stallings' criterion for fibred links

The total linking number sends a loop of the complement of an oriented link to the sum of its
linking numbers with the components.  The link is fibred exactly when the kernel of this
homomorphism of the group of the link is finitely generated.

## Main results

* `Knot.Link.exists_isBindingFunction_of_fg_ker`: the smooth fibration.
* `Knot.Link.isFibred_toSphere_iff_fg_ker`: the criterion.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot.Link

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hn : 0 < n) (u : L.complement)

include hn

/-- **A finitely generated kernel gives a smooth fibration.** -/
theorem exists_isBindingFunction_of_fg_ker
    (h : (∏ i, L.componentLinkingHom i u :
      FundamentalGroup L.complement u →* Multiplicative ℤ).ker.FG) :
    ∃ Φ, L.toSphere.IsBindingFunction Φ := by
  obtain ⟨T, hT⟩ := Tube.exists_forall_coreFrameDet_pos L
  obtain ⟨hirr, x, φ, hsurj, hfg, h2, hmer⟩ := T.exists_exteriorHom hn u h
  have := CrowellMurasugi.pathConnectedSpace_exterior_toSphere T
  have : CompactSpace ↥T.toSphere.exterior :=
    isCompact_iff_compactSpace.1 T.toSphere.isCompact_exterior
  obtain ⟨_, _, hval, hret⟩ := T.toSphere.exists_linkExteriorAtlas
  obtain ⟨p, hp, -, ⟨e, he⟩, -⟩ :=
    Manifold3.exists_smoothSurfaceBundle_fiber_fundamentalGroup_proved hirr x φ hsurj hfg h2
  refine CrowellMurasugi.exists_isBindingFunction_of_bundle_inducing hn T hT hval hret p hp x φ e he
    fun i y γ hγ δ => ?_
  have h1 := hmer i y γ hγ δ
  rw [Real.sign_of_pos (hT i)] at h1
  apply Multiplicative.toAdd.injective
  rw [toAdd_ofAdd]
  exact_mod_cast h1

/-- **Stallings' criterion.**  An oriented link of space with at least one component is fibred in
the 3-sphere exactly when the kernel of its total linking number is finitely generated. -/
theorem isFibred_toSphere_iff_fg_ker :
    L.toSphere.IsFibred ↔ (∏ i, L.componentLinkingHom i u :
      FundamentalGroup L.complement u →* Multiplicative ℤ).ker.FG := by
  refine ⟨fun h => fg_ker_of_isFibred_toSphere h u, fun h => ?_⟩
  obtain ⟨Φ, hΦ⟩ := exists_isBindingFunction_of_fg_ker hn u h
  obtain ⟨p, -, hp⟩ := hΦ.exists_fibration hn
  exact ⟨p, hp⟩

end Knot.Link

end
