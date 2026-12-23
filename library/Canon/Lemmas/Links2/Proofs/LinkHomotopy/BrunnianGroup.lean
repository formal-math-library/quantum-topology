/-
The group of Brunnian classes of configurations of strands and the official group of Brunnian
braids.
-/
import Canon.Lemmas.LinkHomotopy.Decide.Layers
import Canon.Lemmas.Links2.Proofs.LinkHomotopy.Brunnian

/-!
# The group of Brunnian classes

The group of Brunnian classes of the proofs is the image of the official group of Brunnian braids
under the homomorphism that sends a braid to its class up to link homotopy.
-/

open MulOpposite
open DiscStringLink (openDisc)
open LinkHomotopy

namespace Published2.Links.BraidClass

open _root_.Published2.Links.StringLinkMap

/-- For any points of the open disc, the subgroup of Brunnian classes of configurations of strands
is the image of the official group of Brunnian braids. -/
theorem map_brunnian {n : ℕ} (p : Fin (n + 1) ↪ openDisc) :
    (Published2.PureBraid.brunnian (points p)).op.map (braidClass p) = brunnian p := by
  ext x
  rw [mem_brunnian, isBrunnian_iff]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨unop β, hβ, rfl⟩
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨op β, hβ, rfl⟩

end Published2.Links.BraidClass
