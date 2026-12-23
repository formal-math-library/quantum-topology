/-
The unknot of the three-sphere is fibred by the pages of its open book.
-/
import Canon.Lemmas.Knot.OpenBookSeifert
import Canon.Knot.Fibred

/-!
# The open book as a fibration of the complement of the unknot

The angular coordinate of the open book of the great circle, read on the complement of the unknot
of the three-sphere, is a locally trivial fibre bundle over the circle, and the closure of its
fibre over `θ` is the page at `θ`, a Seifert surface of the unknot
(`Canon/Lemmas/Knot/OpenBookSeifert.lean`).  This file contains lemmas only: the unknot of the
three-sphere is fibred, and every page is a fibre surface.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot.OpenBook

/-- The angular coordinate of the open book is a fibration of the complement of the unknot of the
three-sphere by Seifert surfaces. -/
theorem isFibration_unknotProj : IsFibration Knot.unknot.toSphere unknotProj := by
  refine ⟨exists_trivialization_unknotProj, fun z => ?_⟩
  rw [closure_image_unknotProj_fibre]
  exact isSeifertSurface_page z

/-- The unknot of the three-sphere is fibred. -/
theorem isFibred_unknot_toSphere : IsFibred Knot.unknot.toSphere :=
  ⟨unknotProj, isFibration_unknotProj⟩

/-- Every page of the open book is a fibre surface of the unknot of the three-sphere. -/
theorem isFibreSurface_page (θ : Circle) : IsFibreSurface Knot.unknot.toSphere (page θ) := by
  refine ⟨?_, unknotProj, isFibration_unknotProj, θ, ?_⟩
  · rw [carrier_unknot_toSphere]
    exact axis_subset_page θ
  · rw [image_unknotProj_fibre, carrier_unknot_toSphere]

end Knot.OpenBook
