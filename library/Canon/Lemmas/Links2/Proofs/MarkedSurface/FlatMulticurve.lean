/-
Multicurves of a marked surface: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.FlatTangle
import Canon.Lemmas.Links2.Proofs.MarkedSurface.Link
import Canon.Lemmas.Links2.Proofs.StatedTangle.VerticalBands

/-!
# Multicurves of a marked surface

In the proofs a multicurve of a marked surface is given by a link of framed curves which lies flat.
Framed curves with vertical framing are a multicurve of the proofs exactly when the vertical bands
over them are a flat link, which is then represented by an official multicurve.

## Main results

* `Published2.Links.MarkedSurface.flatMulticurve_iff`
-/

open Skein Published2.Links.StatedTangle
open scoped Manifold

namespace Published2.Links.MarkedSurface

/-- **Multicurves.**  Framed curves form a multicurve of the proofs exactly when their framing
points vertically upwards and an official multicurve represents the vertical bands over them. -/
theorem flatMulticurve_iff {S : Canon.MarkedSurface} (α : Canon.Skein.StatedTangle S.punctured) :
    (∃ C : S.FlatMulticurve, C.link = α) ↔
      α.IsVertical ∧ ∃ (Y : FlatMulticurve (puncturedOrientation S))
        (T : StatedSurfaceTangle (𝓡∂ 2) S.punctured), Y.Represents T ∧ IsVerticalBandsOf α T := by
  constructor
  · rintro ⟨⟨α, hl, hf⟩, rfl⟩
    obtain ⟨-, hv, T, hT, hT'⟩ := isFlat_iff.1 hf
    have hl' := (isLink_iff_isMarkedSurfaceLink (hT.isBandsOf hv)).1 hl
    exact ⟨hv, ⟨_, T, hl', hT', rfl⟩, T, ⟨hl', hT', rfl⟩, hT⟩
  · rintro ⟨hv, -, T, ⟨hl', hT', -⟩, hT⟩
    have hl := (isLink_iff_isMarkedSurfaceLink (hT.isBandsOf hv)).2 hl'
    exact ⟨⟨α, hl, isFlat_iff.2 ⟨hl.2, hv, _, hT, hT'⟩⟩, rfl⟩

end Published2.Links.MarkedSurface
