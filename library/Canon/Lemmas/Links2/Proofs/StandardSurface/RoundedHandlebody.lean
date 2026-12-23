import Canon.Bridge.Proofs.Surface.StandardModel

/-!
# The boundary of the rounded handlebody

The closed surface of genus `g` in the proofs is the boundary of a rounded standard handlebody,
`Canon.HandlebodyProfile.Surface g`. The official one is `Surface.standard g`. They are the same
oriented smooth surface.

## Main results

* `Published2.Links.StandardSurface.exists_diffeomorph_standard`
-/

open Canon HandlebodyProfile
open scoped Manifold ContDiff

namespace Published2.Links.StandardSurface

/-- **The boundary of the rounded handlebody of genus `g` is the standard surface of genus `g`**: a
diffeomorphism takes one to the other and keeps the orientations. -/
theorem exists_diffeomorph_standard (g : ℕ) :
    ∃ e : HandlebodyProfile.Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ _root_.Surface.standard g,
      IsOrientationPreserving (StandardCollar.orientation g)
        (_root_.Surface.standardOrientation g).toOther e := by
  have : CompactSpace (_root_.Surface.standard g) :=
    isCompact_iff_compactSpace.1 (_root_.Surface.isCompact_standard g)
  obtain ⟨e, hed, heb, heo⟩ := exists_bijective_standardSurface
    (_root_.Surface.standardOrientation g).toOther (_root_.Surface.isSurfaceOfType_standard g)
    (Homeomorph.refl (_root_.Surface.standard g))
  exact ⟨(hed.diffeomorphOfBijective heb).symm,
    IsOrientationPreserving.symm_diffeomorph (φ := hed.diffeomorphOfBijective heb) heo⟩

end Published2.Links.StandardSurface
