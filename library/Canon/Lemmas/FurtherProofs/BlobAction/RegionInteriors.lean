import Canon.Lemmas.FurtherProofs.BlobAction.BlobRegions

/-!
# The interior of a region

The interior of a region consists of the interior points of its balls.  It contains the points that
are moved by homeomorphisms supported in the region.

## Main definitions

* `PLBlob.Region.interior v`: the interior of the region `v`.
* `PLBlob.Region.interiorHom`: the interiors of the regions; the largest element stands for the
  whole manifold.
-/

open Set

namespace PLBlob.Region

variable {n k : ℕ} {S : SystemOfFields n} {X : Manifold (k + 1)} {v w : Region S X}

/-- The **interior** of a region: the interior points of its balls. -/
def interior (v : Region S X) : Set X := ⋃ b ∈ v.blobs, b.map '' b.ball.rimᶜ

theorem image_subset_interior {b : Blob X} (hb : b ∈ v.blobs) : b.map '' b.ball.rimᶜ ⊆ v.interior :=
  subset_biUnion_of_mem (u := fun b : Blob X => b.map '' b.ball.rimᶜ) hb

theorem interior_mono (h : v ≤ w) : v.interior ⊆ w.interior := iUnion₂_subset fun b hb => by
  obtain ⟨c, hc, s, hs, hsb⟩ := h.1 b hb
  rintro _ ⟨x, hx, rfl⟩
  exact image_subset_interior hc ⟨s x, fun h => hx (hs.mem_rim h), congrFun hsb x⟩

variable (S X) in
/-- The interiors of the regions; the largest element stands for the whole manifold. -/
def interiorHom : WithTop (Region S X) →o Set X where
  toFun v := v.recTopCoe univ interior
  monotone' p q h := by
    induction q using WithTop.recTopCoe with
    | top => exact subset_univ _
    | coe w =>
      induction p using WithTop.recTopCoe with
      | top => exact absurd h (WithTop.not_top_le_coe w)
      | coe v => exact interior_mono (WithTop.coe_le_coe.1 h)

end PLBlob.Region
