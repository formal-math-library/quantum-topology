import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Homotopy
import Canon.Published3.Braid.SurfaceBraid

/-!
# Tracks in a plane set are pure braids of the set

The proofs describe the motion of the points of `S` in a set `C` of the plane by tracks
`Canon.PlaneMotion.IsTracks`, defined for all times: before the time `0` and after the time `1` the
points rest at their places. Such tracks are the smooth braids of the space `C` based at `S`, in the
sense of `Published3.SurfaceBraid`, in which every strand returns to its point.

## Main definitions

* `Published3.Links.SurfaceTracks.toBraid`: the braid of tracks.

## Main results

* `Published3.Links.SurfaceTracks.isTracks_iff`: tracks are the smooth pure braids of `C` based at
  `S`, continued by constant functions.
* `Published3.Links.SurfaceTracks.toBraid_reverse`: tracks run backwards.
-/

open Set unitInterval
open scoped ContDiff
open Canon.PlaneMotion (IsTracks)

namespace Published3.Links.SurfaceTracks

variable {C S : Set ℂ} {γ : ℂ → ℝ → ℂ} (hS : S ⊆ C)

/-- The braid of the space `C` based at the points of `S` whose strands are tracks in `C`. -/
def toBraid (h : IsTracks C S γ) : SurfaceBraid (embeddingOfSubset S C hS) where
  perm := 1
  strand q :=
    { toFun := fun t => ⟨γ q t, h.mem q q.2 t⟩
      continuous_toFun :=
        ((h.contDiff q q.2).continuous.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext (h.ends q q.2 0 (by simp))
      target' := Subtype.ext (h.ends q q.2 1 (by simp)) }
  injective t p q e := Subtype.ext (h.injective p p.2 q q.2 t (congrArg Subtype.val e))

/-- **Tracks.** Functions of the time are tracks in `C` of the points of `S` exactly when they are
smooth, rest outside the unit interval and trace there a braid of `C` based at `S` whose strands
return to their points. -/
theorem isTracks_iff : IsTracks C S γ ↔
    (∀ q ∈ S, ContDiff ℝ ∞ (γ q)) ∧ (∀ q ∈ S, ∀ z ∉ Ioo (0 : ℝ) 1, γ q z = q) ∧
      ∃ β : SurfaceBraid (embeddingOfSubset S C hS),
        β.perm = 1 ∧ ∀ (q : S) (t : I), (β.strand q t : ℂ) = γ q t := by
  refine ⟨fun h => ⟨h.contDiff, h.ends, toBraid hS h, rfl, fun _ _ => rfl⟩, ?_⟩
  rintro ⟨h1, h2, β, -, hβ⟩
  refine ⟨h1, h2, fun q hq z => ?_, fun q hq q' hq' z e => ?_⟩
  · by_cases hz : z ∈ Ioo (0 : ℝ) 1
    · rw [← hβ ⟨q, hq⟩ ⟨z, Ioo_subset_Icc_self hz⟩]
      exact Subtype.prop _
    · rw [h2 q hq z hz]
      exact hS hq
  · by_cases hz : z ∈ Ioo (0 : ℝ) 1
    · have := β.injective ⟨z, Ioo_subset_Icc_self hz⟩ (a₁ := ⟨q, hq⟩) (a₂ := ⟨q', hq'⟩)
        (Subtype.ext (by rw [hβ, hβ]; exact e))
      exact congrArg Subtype.val this
    · rwa [h2 q hq z hz, h2 q' hq' z hz] at e

/-- **Reversal.** Tracks run backwards trace the braid run backwards. -/
theorem toBraid_reverse (h : IsTracks C S γ) :
    toBraid hS h.reverse = (toBraid hS h).reverse :=
  SurfaceBraid.ext fun _ _ => rfl

end Published3.Links.SurfaceTracks
