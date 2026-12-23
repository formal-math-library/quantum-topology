import Canon.Lemmas.FurtherProofs.BlobAction.BlobRegions
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-!
# Small regions

Outer measures on a manifold tell which regions are small.

## Main definitions

* `PLBlob.Region.space v`: the points of the blobs of the region `v`.
* `FurtherProofs.BlobAction.smallRegions μ`: the regions with blobs of small measure.
-/

open Set MeasureTheory

namespace PLBlob.Region

variable {n k : ℕ} {S : SystemOfFields n} {X : Manifold (k + 1)} {v w : Region S X}

/-- The points of the blobs of a region. -/
def space (v : Region S X) : Set X := ⋃ b ∈ v.blobs, range b.map

theorem range_subset_space {b : Blob X} (hb : b ∈ v.blobs) : range b.map ⊆ v.space :=
  subset_biUnion_of_mem (u := fun b : Blob X => range b.map) hb

theorem isClosed_space (v : Region S X) : IsClosed v.space :=
  isClosed_biUnion_finset fun b _ => (isCompact_range b.isPart_map.isPL.continuous).isClosed

theorem space_mono (h : v ≤ w) : v.space ⊆ w.space := iUnion₂_subset fun b hb => by
  obtain ⟨c, hc, s, -, hs⟩ := h.1 b hb
  exact hs ▸ (range_comp_subset_range s c.map).trans (range_subset_space hc)

end PLBlob.Region

namespace FurtherProofs.BlobAction

open PLBlob

variable {n k : ℕ} {S : SystemOfFields n} {X : Manifold (k + 1)}

/-- The regions with blobs of small measure. -/
def smallRegions (μ : OuterMeasure X) : Set (Region S X) := {v | μ v.space < 1}

end FurtherProofs.BlobAction
