import Canon.Lemmas.Links2.Proofs.ThreeManifold.Carving
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Minimal
import Canon.Published2.BoundaryCompression

/-!
# Essential half discs

A half disc of a carving has one arc in the two sides of the band.  The half disc is essential,
`Canon.Carving.HalfDisc.IsEssential`, when this arc is an essential arc of the surface that the two
sides form, `Published2.BoundaryCompression.IsEssentialArc`.
-/

open Canon

namespace Published2.Links.ThreeManifold

variable {W : Type} [TopologicalSpace W] {K : Carving W}

/-- The arc of a half disc in the two sides of the band, as a path of this surface. -/
def bandPath (H : K.HalfDisc) :
    Path (⟨H.source, H.bandArc.source ▸ (H.bandArc_mem 0).2⟩ : K.bandSides)
      ⟨H.target, H.bandArc.target ▸ (H.bandArc_mem 1).2⟩ where
  toFun t := ⟨H.bandArc t, (H.bandArc_mem t).2⟩
  continuous_toFun := H.bandArc.continuous.subtype_mk _
  source' := Subtype.ext H.bandArc.source
  target' := Subtype.ext H.bandArc.target

/-- **A half disc of a carving is essential just when its arc in the two sides of the band is an
essential arc of this surface.** -/
theorem halfDisc_isEssential_iff [T2Space W] (H : K.HalfDisc) :
    H.IsEssential ↔
      BoundaryCompression.IsEssentialArc (TopManifold.boundary 2 K.bandSides) (bandPath H) := by
  simp only [BoundaryCompression.IsEssentialArc, mem_boundary_bandSides_iff, H.source_mem,
    H.target_mem, true_and]
  exact not_congr (exists_congr fun η => and_congr_right fun _ =>
    ⟨fun h => h.symm, fun h => h.symm⟩)

end Published2.Links.ThreeManifold
