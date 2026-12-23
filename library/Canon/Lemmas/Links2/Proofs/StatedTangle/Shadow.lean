/-
The projection of a tangle to the surface.
-/
import Canon.Export.Skein.VerticalLift
import Canon.Lemmas.Links2.Proofs.StatedTangle.EmbeddedDiagram
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.FaceArcs

/-!
# Shadows of tangles

The shadow of a tangle is the set of points of the surface over which it lies.  For a tangle of
framed curves it is the union of the projected curves, and for a tangle of bands it is the
projection of the bands.  The two agree when the bands stand vertically over the curves.

## Main results

* `Published2.Links.StatedTangle.surfaceShadow_eq`
-/

open Set Canon Canon.Skein
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

/-- **Shadows.**  The shadow of a tangle of framed curves over a marked surface is the shadow of the
vertical bands over the curves. -/
theorem surfaceShadow_eq {S : MarkedSurface} {α : Canon.Skein.StatedTangle S.punctured}
    {T : Skein.StatedSurfaceTangle (𝓡∂ 2) S.punctured} (h : IsVerticalBandsOf α T) :
    α.surfaceShadow = Subtype.val '' Export.tangleShadow T := by
  obtain ⟨r, hr, -, hT⟩ := h
  have hs : ∀ y : ℝ, |y - y| ≤ r := fun y => by simpa using hr.le
  rw [Export.tangleShadow, hT]
  ext x
  constructor
  · rintro ⟨_, ⟨_, hy | hy, rfl⟩, rfl⟩
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
      exact ⟨_, ⟨(α.loop i t).proj, (mem_bandSystemSet_uprightBand hr).2
        ⟨.inl (i, t), rfl, hs _⟩, rfl⟩, rfl⟩
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hy
      exact ⟨_, ⟨(α.arc j t).proj, (mem_bandSystemSet_uprightBand hr).2
        ⟨.inr (j, ⟨t, ht⟩), rfl, hs _⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨⟨i, t⟩ | ⟨j, t⟩, h, -⟩ := (mem_bandSystemSet_uprightBand hr).1 hy
    · exact ⟨_, mem_image_of_mem _ (.inl (mem_iUnion.2 ⟨i, t, rfl⟩)), congrArg Subtype.val h⟩
    · exact ⟨_, mem_image_of_mem _ (.inr (mem_iUnion.2 ⟨j, t, t.2, rfl⟩)), congrArg Subtype.val h⟩

end Published2.Links.StatedTangle
