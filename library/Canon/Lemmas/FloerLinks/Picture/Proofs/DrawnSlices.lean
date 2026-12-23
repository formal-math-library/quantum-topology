/-
Links in general position can be drawn.
-/
import Canon.Lemmas.FloerLinks.MovieExist.Proofs.Assembly
import Canon.Lemmas.FloerLinks.Picture.Existence

/-!
# Drawn slices

The drawn link of a link with a regular projection lies on that very link, so it is a slice of the
cylinder over the link.

## Main results

* `FloerLinks.Picture.hasDrawnSlices`: the input `HasDrawnSlices` of the existence of movie
  maps.
-/

noncomputable section

namespace FloerLinks.Picture

/-- Every link with a regular projection is the link of a drawn link. -/
theorem hasDrawnSlices : MovieExist.HasDrawnSlices := fun n L P hP => by
  obtain ⟨D, h, hD, hA, hdraw⟩ := exists_drawnLink_of_isProjectionOf hP
  exact ⟨⟨D, hD, hA, n, L, h, hdraw⟩, (Knot.LinkCobordism.cylinder L).toSlab.slice_zero⟩

end FloerLinks.Picture
