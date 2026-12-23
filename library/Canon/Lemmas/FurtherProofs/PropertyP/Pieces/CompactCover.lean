/-
Coverings of compact spaces by square roots.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Cover

/-!
# Coverings of compact spaces

## Main results

* `FurtherProofs.PropertyP.RootData.compactSpace_cover`
-/

open Set

namespace FurtherProofs.PropertyP

/-- The covering of a compact space is compact. -/
instance RootData.compactSpace_cover {ι W : Type*} [TopologicalSpace W] [CompactSpace W]
    (a : RootData ι W) : CompactSpace a.Cover :=
  ⟨isCompact_preimage_proj isCompact_univ⟩

end FurtherProofs.PropertyP
