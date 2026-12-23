/-
A Morse link is presented by a link picture.
-/
import Canon.Lemmas.Kontsevich.Link.Blocks
import Canon.Lemmas.Kontsevich.Invariance.PictureOfKnot

/-!
# The link picture of a Morse link

Each component of a Morse link is a Morse knot, and a Morse knot is presented by a picture
(`Kontsevich.Invariance.exists_picture_presents`).  The link picture made of pictures that
present the components presents the link
(`Kontsevich.LinkInvariance.exists_linkPicture_presents`).
-/

namespace Kontsevich.LinkInvariance

open Invariance

/-- A Morse link is presented by a link picture. -/
theorem exists_linkPicture_presents {k : ℕ} {L : Link3 k} (hL : L.IsMorse) :
    ∃ M : LinkPicture k, M.Presents L := by
  have h : ∀ i, ∃ P : Picture, P.Presents (L.component i) := fun i =>
    (exists_picture_presents (L.isMorse_iff_component.1 hL i)).imp fun _ hP => hP.1
  choose P hP using h
  exact ⟨LinkPicture.ofBlocks P, P, finSigmaFinEquiv, LinkPicture.ofBlocks_isAssembly P, hP⟩

end Kontsevich.LinkInvariance
