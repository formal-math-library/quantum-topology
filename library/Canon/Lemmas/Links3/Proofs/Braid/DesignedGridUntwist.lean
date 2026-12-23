import Canon.Khovanov.Detection.Proofs.DesignedMirror
import Canon.Lemmas.Links3.Proofs.Braid.DesignedGridTwist

/-!
# The half twist on the right of a designed grid

The closing arcs on the right of the designed grid of a braid word undo the half twist that the arcs
on the left make.  They come down in the word `Grid.BraidGrid.untwist m`, which is a word for the
inverse of the fundamental braid.

## Main results

* `Published3.Links.DesignedGridTwist.mk_untwist`: the braid of the word is the inverse of the
  fundamental braid.
-/

open Braid Grid Grid.BraidGrid

namespace Published3.Links.DesignedGridTwist

/-- **The half twist on the right of the designed grid** is a word for the inverse of the
fundamental braid. -/
theorem mk_untwist (m : ℕ) :
    BraidGroup.mk m (FreeGroup.mk (finWord m (untwist m))) = (fundamentalBraid m)⁻¹ := by
  rw [FurtherProofs.TrefoilDetection.finWord_untwist, ← FreeGroup.inv_mk, map_inv, mk_twist]

end Published3.Links.DesignedGridTwist
