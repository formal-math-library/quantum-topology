import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Insert
import Canon.Published3.Braid.SmoothIsotopy

/-!
# Tracks of moving points are smooth pure braids

The proofs describe the motion of the points of `S` in a set `C` of the plane by tracks
`Canon.PlaneMotion.IsTracks`, defined for all times: before the time `0` and after the time `1` the
points rest at their places. Such tracks are the official smooth pure braids in the region `C` whose
points rest at the other times.

## Main result

* `Published3.Links.SmoothTracks.isTracks_iff_isSmoothBraid`
-/

open Set

namespace Published3.Links.SmoothTracks

/-- **Tracks.** Functions of the time are tracks in `C` of the points of `S` exactly when they rest
outside the unit interval and form a smooth braid in `C` in which every point of `S` comes back to
its place. -/
theorem isTracks_iff_isSmoothBraid {C S : Set ℂ} {γ : ℂ → ℝ → ℂ} :
    Canon.PlaneMotion.IsTracks C S γ ↔ (∀ q ∈ S, ∀ t ∉ Ioo (0 : ℝ) 1, γ q t = q) ∧
      IsSmoothBraid C (fun q : S => (q : ℂ)) (fun q : S => (q : ℂ)) fun q : S => γ q := by
  constructor
  · exact fun h => ⟨h.ends, fun q => h.contDiff q q.2, fun q => h.ends q q.2 0 (by simp),
      fun q => h.ends q q.2 1 (by simp),
      fun t _ p q e => Subtype.ext (h.injective p p.2 q q.2 t e), fun t _ q => h.mem q q.2 t⟩
  · rintro ⟨h, hb⟩
    refine ⟨fun q hq => hb.contDiff ⟨q, hq⟩, h, fun q hq t => ?_, fun q hq q' hq' t e => ?_⟩
    · by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · exact hb.mem t (Ioo_subset_Icc_self ht) ⟨q, hq⟩
      · rw [h q hq t ht, ← h q hq 0 (by simp)]
        exact hb.mem 0 (by simp) ⟨q, hq⟩
    · by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · exact congrArg Subtype.val
          (hb.injective t (Ioo_subset_Icc_self ht) (a₁ := ⟨q, hq⟩) (a₂ := ⟨q', hq'⟩) e)
      · rwa [h q hq t ht, h q' hq' t ht] at e

end Published3.Links.SmoothTracks
