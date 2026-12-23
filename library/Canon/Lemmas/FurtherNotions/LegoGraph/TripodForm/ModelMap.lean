/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BordismPresentation.GenusZero.Planar.PantsEmbedding
import Canon.Surface.PieceChart

/-!
# Maps of the standard pair of pants to discs with holes

A homeomorphism of the standard pair of pants onto a disc with holes, which preserves orientation,
the boundary circles and their lowest points, turns charts of a piece into charts of the same piece.

## Main definition

* `FurtherNotions.LegoGraph.IsModelMap`: these homeomorphisms.

## Main result

* `FurtherNotions.LegoGraph.IsModelMap.isPieceChart`: the change of charts.
-/

open scoped Manifold ContDiff
open Set Surface Surface.Planar BordismPresentation BordismPresentation.GenusZero

noncomputable section

namespace FurtherNotions.LegoGraph

/-- The map `ρ` is a homeomorphism of the standard pair of pants onto the disc with holes given by
`R` and `a`.  It preserves orientation, maps boundary circles to boundary circles, and lowest points
to lowest points. -/
structure IsModelMap (ρ : ℂ → ℂ) (R : ℝ) (a : Finset ℂ) : Prop where
  continuousOn : ContinuousOn ρ (holedDisc 2 pantsHoles)
  bijOn : BijOn ρ (holedDisc 2 pantsHoles) (holedDisc R a)
  bijOn_open : BijOn ρ (openHoledDisc 2 pantsHoles) (openHoledDisc R a)
  orientation : ∀ z ∈ openHoledDisc 2 pantsHoles, IsOrientationPreservingAt ρ z
  image_mem_circles : ∀ C ∈ circles 2 pantsHoles, ρ '' C ∈ circles R a
  mapsTo_vertices : MapsTo ρ (vertices 2 pantsHoles) (vertices R a)

variable {ρ σ : ℂ → ℂ} {R : ℝ} {a : Finset ℂ}

/-- A symmetry of the pair of pants may be applied first. -/
theorem IsModelMap.comp (h : IsModelMap ρ R a) (h' : IsModelMap σ 2 pantsHoles) :
    IsModelMap (ρ ∘ σ) R a where
  continuousOn := h.continuousOn.comp h'.continuousOn h'.bijOn.mapsTo
  bijOn := h.bijOn.comp h'.bijOn
  bijOn_open := h.bijOn_open.comp h'.bijOn_open
  orientation z hz := (h.orientation _ (h'.bijOn_open.mapsTo hz)).comp (h'.orientation z hz)
  image_mem_circles C hC := by
    rw [image_comp]
    exact h.image_mem_circles _ (h'.image_mem_circles C hC)
  mapsTo_vertices := h.mapsTo_vertices.comp h'.mapsTo_vertices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {D : Set (Set S)} {V : Set S} {φ : ℂ → S}

/-- A chart of a piece by a disc with holes gives one by the standard pair of pants. -/
theorem IsModelMap.isPieceChart (h : IsModelMap ρ R a) (hφ : IsPieceChart X D V R a φ) :
    IsPieceChart X D V 2 pantsHoles (φ ∘ ρ) ∧
      (φ ∘ ρ) '' openHoledDisc 2 pantsHoles = φ '' openHoledDisc R a := by
  obtain ⟨hφc, hφi, hφU, hφo, hφC, hφv⟩ := hφ
  have he : (φ ∘ ρ) '' openHoledDisc 2 pantsHoles = φ '' openHoledDisc R a := by
    rw [image_comp, h.bijOn_open.image_eq]
  refine ⟨⟨hφc.comp h.continuousOn h.bijOn.mapsTo, hφi.comp h.bijOn_open.injOn h.bijOn_open.mapsTo,
    he.symm ▸ hφU, fun z hz => (hφo _ (h.bijOn_open.mapsTo hz)).comp_right (h.orientation z hz),
    fun C hC => ⟨?_, ?_⟩, hφv.comp h.mapsTo_vertices⟩, he⟩
  · exact (hφC _ (h.image_mem_circles C hC)).1.comp
      (h.bijOn.injOn.mono fun z hz => mem_pants_iff.2 (Or.inr ⟨C, hC, hz⟩)) (mapsTo_image ρ C)
  · rw [image_comp]
    exact (hφC _ (h.image_mem_circles C hC)).2

end FurtherNotions.LegoGraph
