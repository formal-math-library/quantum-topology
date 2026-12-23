import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Links2.OrientableCover
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.SurfaceGroups
import Canon.Published2.SurfaceSubgroup

/-!
# Groups without surface subgroups

The proofs on twisted interval bundles use groups into which no infinite group of a closed connected
surface embeds. These are the groups without a surface subgroup.

## Main results

* `Published2.Links.SurfaceSubgroup.hasNoSurfaceSubgroup_iff`: the two notions for all groups.
-/

namespace Published2.Links.SurfaceSubgroup

/-- **No infinite group of a closed connected surface embeds in a group if and only if the group has
no surface subgroup**, for all groups. -/
theorem hasNoSurfaceSubgroup_iff {G : Type*} [Group G] :
    Canon.HasNoSurfaceSubgroup G ↔ ¬ HasSurfaceSubgroup G := by
  constructor
  · rintro h ⟨S, _, x, g, f, hg, hS, hf⟩
    have := hS.connectedSpace
    have := Surface.infinite_fundamentalGroup_of_one_le hS hg x
    exact h S (Surface.isClosedManifold_of_isOfType hS).toOther x f hf
  · intro h A _ _ hA a _ φ hφ
    obtain ⟨F, _, y, g, f, hg, hF, hf⟩ := Surface.exists_isOfType_injective (.ofOther hA) a
    exact h ⟨F, _, y, g, φ.comp f, hg, hF, hφ.comp hf⟩

end Published2.Links.SurfaceSubgroup
