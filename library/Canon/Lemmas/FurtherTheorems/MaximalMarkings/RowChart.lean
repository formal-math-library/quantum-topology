/-
Charts of the pieces of a marking after a change of the row of holes.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ChartModels
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnCut

/-!
# Charts and maps of rows of holes

A row map between two discs with a row of holes turns the charts of a marking which draw its edges
below into such charts, and the drawn cuts into drawn cuts.

## Main results

* `FurtherTheorems.MaximalMarkings.IsRowMap.isLowerChart`: charts.
* `FurtherTheorems.MaximalMarkings.IsRowMap.isDrawnCut`: drawn cuts.
* `FurtherTheorems.MaximalMarkings.IsRowMap.isRoot`: edges from the outer circle.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {M N : Marking X} {R R' b b' r r' : ℝ} {a a' : Finset ℂ} {φ : ℂ → S} {ρ : ℂ → ℂ} {s : Set ℂ}

/-- A connected set in the image of a compact set under an injective continuous map is the image of
a connected set. -/
theorem exists_isPreconnected_image_eq {K K' : Set ℂ} (hK : IsCompact K) (hρ : ContinuousOn ρ K)
    (hb : BijOn ρ K K') (hs : s ⊆ K') (hc : IsPreconnected s) :
    ∃ t ⊆ K, IsPreconnected t ∧ ρ '' t = s := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  refine ⟨Subtype.val '' (K.domRestrict ρ ⁻¹' s), Subtype.coe_image_subset _ _, ?_, ?_⟩
  · refine (hc.preimage_of_isClosedMap hb.injOn.injective hρ.domRestrict.isClosedMap ?_).image _
      continuous_subtype_val.continuousOn
    rwa [range_domRestrict, hb.image_eq]
  · ext z
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact hw
    · intro hz
      obtain ⟨w, hw, rfl⟩ := hb.surjOn (hs hz)
      exact ⟨w, ⟨⟨w, hw⟩, hz, rfl⟩, rfl⟩

namespace IsRowMap

/-- A connected set in the lower half is the image of one. -/
theorem exists_image_eq (hρ : IsRowMap R' a' R a ρ) (hs : s ⊆ lowerHalf R a)
    (hc : IsPreconnected s) : ∃ t ⊆ lowerHalf R' a', IsPreconnected t ∧ ρ '' t = s := by
  obtain ⟨t, ht, htc, rfl⟩ := exists_isPreconnected_image_eq
    (BordismPresentation.isCompact_holedDisc R' a') hρ.continuousOn hρ.bijOn
    (hs.trans inter_subset_left) hc
  exact ⟨t, fun z hz => ⟨ht hz, (hρ.im_nonpos_iff z (ht hz)).1 (hs (mem_image_of_mem ρ hz)).2⟩, htc,
    rfl⟩

omit [TopologicalSpace S] in
/-- The image of a piece. -/
theorem image_openHoledDisc (hρ : IsRowMap R' a' R a ρ) (φ : ℂ → S) :
    (φ ∘ ρ) '' openHoledDisc R' a' = φ '' openHoledDisc R a := by
  rw [image_comp, hρ.bijOn_open.image_eq]

omit [TopologicalSpace S] in
/-- Edges drawn below remain so. -/
theorem exists_edge (hρ : IsRowMap R' a' R a ρ) {A : Set S}
    (hA : ∃ s ⊆ lowerHalf R a, IsPreconnected s ∧ φ '' s = A) :
    ∃ s ⊆ lowerHalf R' a', IsPreconnected s ∧ (φ ∘ ρ) '' s = A := by
  obtain ⟨s, hs, hc, rfl⟩ := hA
  obtain ⟨t, ht, htc, rfl⟩ := hρ.exists_image_eq hs hc
  exact ⟨t, ht, htc, image_comp φ ρ t⟩

/-- Row maps turn charts of pieces into such charts. -/
theorem isPieceChart (hρ : IsRowMap R' a' R a ρ) (h' : IsRowDisc R' a') {C : Set (Set S)}
    {V : Set S} (h : IsPieceChart X C V R a φ) : IsPieceChart X C V R' a' (φ ∘ ρ) :=
  (isPieceChart_changeModel h hρ.continuousOn hρ.bijOn.mapsTo hρ.bijOn_open
    hρ.isOrientationPreservingAt (fun K hK => ⟨hρ.bijOn.injOn.mono fun _ hz => (circle_spec
      (by linarith [h'.half_lt]) (fun w hw => (h'.mem w hw).2) h'.pairwise hK hz).1,
      hρ.image_mem_circles K hK⟩) hρ.mapsTo_vertices).1

/-- **Row maps and charts** which draw the edges of a marking below. -/
theorem isLowerChart (hρ : IsRowMap R' a' R a ρ) (h' : IsRowDisc R' a') (h : IsLowerChart M R a φ) :
    IsLowerChart M R' a' (φ ∘ ρ) where
  isRowDisc := h'
  isPieceChart := hρ.isPieceChart h' h.isPieceChart
  edges A hA := hρ.exists_edge (h.edges A (hρ.image_openHoledDisc φ ▸ hA))

/-- **Row maps and drawn cuts.** -/
theorem isDrawnCut (hρ : IsRowMap R' a' R a ρ) (h' : IsRowDisc R' a') (hb : IsRoundCut R' a' b' r')
    (hc : ρ '' sphere (b' : ℂ) r' = sphere (b : ℂ) r)
    (hp : ρ (b' - r' * Complex.I) = b - r * Complex.I) (h : IsDrawnCut R a φ b r N M) :
    IsDrawnCut R' a' (φ ∘ ρ) b' r' N M where
  isLowerChart := hρ.isLowerChart h' h.isLowerChart
  isRoundCut := hb
  curves := by rw [image_comp, hc, h.curves]
  points := by rw [Function.comp_apply, hp, h.points]
  edges_sdiff := by rw [hρ.image_openHoledDisc, h.edges_sdiff]
  edges A hA := hρ.exists_edge (h.edges A (hρ.image_openHoledDisc φ ▸ hA))

omit [TopologicalSpace S] in
/-- An edge from any circle is drawn from the outer one if this goes to that circle. -/
theorem isRoot_image (hρ : IsRowMap R' a' R a ρ) (h' : IsRowDisc R' a') (hs : s ⊆ lowerHalf R a)
    (hc : IsPreconnected s) (hR : ρ (-R' * Complex.I) ∈ s) : IsRoot R' a' (φ ∘ ρ) (φ '' s) := by
  have h0 : 0 < R' := by linarith [h'.half_lt]
  have hR' : -R' * Complex.I ∈ holedDisc R' a' := (circle_spec h0 (fun w hw => (h'.mem w hw).2)
    h'.pairwise (mem_insert _ _) (by simp [abs_of_pos h0])).1
  obtain ⟨t, ht, htc, rfl⟩ := hρ.exists_image_eq hs hc
  refine ⟨t, ht, htc, ?_, image_comp φ ρ t⟩
  obtain ⟨z, hz, hzR⟩ := hR
  rwa [← hρ.bijOn.injOn (ht hz).1 hR' hzR]

omit [TopologicalSpace S] in
/-- **Row maps and edges from the outer circle.** -/
theorem isRoot (hρ : IsRowMap R' a' R a ρ) (h' : IsRowDisc R' a')
    (hR : ρ (-R' * Complex.I) = -R * Complex.I) {A : Set S} (h : IsRoot R a φ A) :
    IsRoot R' a' (φ ∘ ρ) A := by
  obtain ⟨s, hs, hc, hRs, rfl⟩ := h
  exact hρ.isRoot_image h' hs hc (hR ▸ hRs)

end IsRowMap

end FurtherTheorems.MaximalMarkings
