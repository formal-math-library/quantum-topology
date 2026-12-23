/-
Motions of the plane with compact support.
-/
import Canon.Lemmas.Links2.LevelIsotopy.CompactSupport
import Canon.Other.Proofs.Lemmas.Topology.Plane.Smoothing.Small
import Canon.Published2.SupportedIsotopy

/-!
# Motions of the plane

The proofs smooth maps of the plane by motions: continuous families of bijections that start at the
identity and move only points of a compact set.  These are the official isotopies with compact
support, because the inverses depend continuously on the time and the point by themselves.

## Main results

* `Published2.Links.PlaneMotion.isPlaneMotion_iff`
-/

namespace Published2.Links.PlaneMotion

/-- **The motions of the plane with compact support** in a subset `V` are the isotopies of the plane
with compact support in `V`, for every subset `V` of the plane. -/
theorem isPlaneMotion_iff {V : Set ℂ} {τ : unitInterval → ℂ → ℂ} :
    Canon.IsPlaneMotion V τ ↔ SupportedIsotopy.IsCompactlySupportedIn τ V := by
  constructor
  · rintro ⟨hc, hb, h0, K, hK, hKV, hfix⟩
    exact ⟨isLevelIsotopy_of_isCompact hc hb hK hfix, funext h0, K, hKV, hK, hfix⟩
  · rintro ⟨hτ, h0, K, hKV, hK, hfix⟩
    refine ⟨continuous_snd.comp hτ.continuous, fun t => ⟨fun x y h => ?_, fun y => ?_⟩,
      fun z => congrFun h0 z, K, hK, hKV, hfix⟩
    · exact (Prod.mk.inj (hτ.injective (Prod.ext rfl h : (t, τ t x) = (t, τ t y)))).2
    · obtain ⟨⟨s, x⟩, h⟩ := hτ.surjective (t, y)
      obtain rfl : s = t := congrArg Prod.fst h
      exact ⟨x, congrArg Prod.snd h⟩

end Published2.Links.PlaneMotion
