/-
A Seifert matrix of size two of the unknot, read off the torus with one hole.
-/
import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Knot.HandcuffGenus
import Canon.Lemmas.Knot.SeifertMatrixHandle

/-!
# The Seifert matrix of the unknot from the torus with one hole

The torus with one hole `Knot.handleSurface` is a Seifert surface of genus one of the standard
unknot.  In the basis of its longitude and its meridian, the Seifert form for the normal field
`Knot.handleNormal` has the matrix with rows `0, 0` and `-1, 0`, which is therefore a Seifert
matrix of the unknot (`Knot.isSeifertMatrix_unknot_handleSurface`).
-/

open scoped Manifold

namespace Knot

/-- The matrix with rows `0, 0` and `-1, 0` is a Seifert matrix of the standard unknot: the
matrix of the Seifert form of the torus with one hole in the basis of its longitude and its
meridian. -/
theorem isSeifertMatrix_unknot_handleSurface : IsSeifertMatrix unknot !![0, 0; -1, 0] := by
  obtain ⟨x₀, b, hsm, hrep, hev⟩ := exists_seifertForm_handleSurface
  obtain ⟨h1, h2, h3⟩ := Handcuff.isSeifertSurface_unknot_handleSurface
  exact ⟨handleSurface, handleNormal,
    ⟨h1, h2, h3, contDiff_handleNormal, fun _ hp => norm_handleNormal hp.1,
      fun _ _ hγ hw => handleSurface_velocity hγ hw⟩, x₀, handleBasisLoop, b, hsm, hrep, hev⟩

end Knot
