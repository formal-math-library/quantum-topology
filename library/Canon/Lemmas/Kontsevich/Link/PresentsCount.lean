/-
A link picture that presents a link has, on each component, as many edges as the component has
critical points.
-/
import Canon.Lemmas.Kontsevich.Link.Blocks
import Canon.Lemmas.Kontsevich.Invariance.PresentsCount

/-!
# The number of edges of a link picture that presents a link

A link picture that presents a link is made of pictures that present the components.  A picture
that presents a knot has as many edges as the height has critical points on the knot
(`Kontsevich.Invariance.Picture.Presents.numCritical_eq`), so the list of the edges of a
component of the link picture has as many members as the height has critical points on the
component (`Kontsevich.LinkInvariance.LinkPicture.Presents.numCritical_eq`).
-/

namespace Kontsevich.LinkInvariance

open Invariance

/-- A link picture that presents a link has, on each component, as many edges as the height has
critical points on the component. -/
theorem LinkPicture.Presents.numCritical_eq {k : ℕ} {L : Link3 k} {M : LinkPicture k}
    (h : M.Presents L) (i : Fin k) : numCritical L i = (M.order i).length := by
  obtain ⟨P, φ, hA, hP⟩ := h
  rw [hA.length_order]
  exact (hP i).numCritical_eq

end Kontsevich.LinkInvariance
