/-
The star of a piece in a chart which draws its edges below.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ChartChange
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.CirclePoints
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.StarsBelow
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Legs

/-!
# Stars in lower charts

A marking draws a standard star in some chart of each piece.  If another chart has the edges in the
lower half, then they form a star there, too.  So one of them is drawn from the outer circle.

## Main results

* `FurtherTheorems.MaximalMarkings.IsPieceStar.exists_isLowerStar`: the star in the other chart.
* `FurtherTheorems.MaximalMarkings.IsLowerChart.exists_isRoot`: an edge from the outer circle.
-/

open scoped Manifold ContDiff
open Metric Set Jordan Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {C : Set (Set S)} {P : Set S} {G D : Set (Set S)} {M : Marking X} {R : ℝ} {a : Finset ℂ}
  {φ : ℂ → S}

/-- A piece with a chart from a disc with a row of holes is not compact. -/
theorem IsRowDisc.not_isCompact (h : IsRowDisc R a) (hφ : IsPieceChart X C P R a φ) :
    ¬ IsCompact (φ '' openHoledDisc R a) := fun hU => by
  have := X.t2Space
  have hv : -R * Complex.I ∈ vertices R a := mem_insert _ _
  have hR := h.half_lt
  have hG : IsStandardGraph R a (segment ℝ (⟨0, -(R + 1 / 2) / 2⟩ : ℂ) '' vertices R a)
      {segment ℝ (⟨0, -(R + 1 / 2) / 2⟩ : ℂ) (-R * Complex.I)} := by
    refine ⟨h.mem, h.pairwise, _, ?_, show -(R + 1 / 2) / 2 < -1 / 2 by linarith, rfl, rfl⟩
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [abs_zero, zero_add, abs_lt]
    constructor <;> linarith
  refine (vertex_bounds h.mem hR hv).2.2 (mem_open_of_apply_mem hφ
    (vertices_subset_holedDisc h.mem hR hv) (hU.isClosed.closure_eq.subset
      (image_subset_closure hG hφ (mem_image_of_mem _ hv) (mem_image_of_mem φ
        (right_mem_segment ℝ _ _)))))

/-- **A star drawn below.**  If a chart of a piece has the edges of a star in the lower half, then
they form a star there. -/
theorem IsPieceStar.exists_isLowerStar (hG : IsPieceStar X C P (φ '' openHoledDisc R a) G D)
    (hC : IsCutSystem I C P) (h : IsRowDisc R a)
    (hφ : IsPieceChart X C (P ∪ X.markedPoints) R a φ) (hs : ∀ A ∈ G, A ⊆ φ '' lowerHalf R a) :
    ∃ A p, IsLowerStar R a A p ∧ G = (fun v => φ '' A v) '' vertices R a := by
  have hR : 0 < R := by linarith [h.half_lt]
  rcases hG with ⟨R₀, a₀, _, _, φ₀, ⟨ha₀, hd₀, v, hv, hv', rfl, -⟩, hφ₀, himg, rfl, -⟩ | ⟨hT, -, -⟩
  swap
  · exact absurd (isCompact_iff_compactSpace.2 (IsOfType.compactSpace hT)) (h.not_isCompact hφ)
  have hR₀ := half_lt_of_vertex hv hv'
  have hrow : IsRowDisc R₀ a₀ := ⟨hR₀, ha₀, hd₀⟩
  obtain ⟨ρ, hc, hb, hbo, he⟩ := exists_chartChange h hrow hφ hφ₀ himg.symm
  have hseg : ∀ z ∈ vertices R₀ a₀, segment ℝ v z ⊆ holedDisc R₀ a₀ := fun z hz =>
    segment_subset_holedDisc ha₀ hv hv' hz
  have hopen : ∀ z ∈ holedDisc R₀ a₀, ρ z ∈ openHoledDisc R a → z ∈ openHoledDisc R₀ a₀ :=
    fun z hz hzo => by
      obtain ⟨w, hw, hwz⟩ := hbo.surjOn hzo
      exact hb.injOn (BordismPresentation.openHoledDisc_subset R₀ a₀ hw) hz hwz ▸ hw
  have hver : ∀ z ∈ vertices R₀ a₀, ρ z ∈ vertices R a := fun z hz => by
    have hzD := hseg z hz (right_mem_segment ℝ v z)
    refine hC.mem_vertices hR.le hφ (hb.mapsTo hzD)
      (fun h' => (vertex_bounds ha₀ hR₀ hz).2.2 (hopen z hzD h')) ?_
    rw [show φ (ρ z) = φ₀ z from he hzD]
    exact hφ₀.2.2.2.2.2 hz
  have hsurj : ∀ w ∈ vertices R a, ∃ z ∈ vertices R₀ a₀, ρ z = w := fun w hw => by
    have hR' := vertices_subset_holedDisc h.mem h.half_lt hw
    obtain ⟨z, hz, rfl⟩ := hb.surjOn hR'
    refine ⟨z, hC.mem_vertices (by linarith) hφ₀ hz (fun h' =>
      (vertex_bounds h.mem h.half_lt hw).2.2 (hbo.mapsTo h')) ?_, rfl⟩
    rw [← show φ (ρ z) = φ₀ z from he hz]
    exact hφ.2.2.2.2.2 hw
  choose! τ hτ hτρ using hsurj
  have hτ' : ∀ z ∈ vertices R₀ a₀, τ (ρ z) = z := fun z hz =>
    hb.injOn (hseg _ (hτ _ (hver z hz)) (right_mem_segment ℝ v _))
      (hseg z hz (right_mem_segment ℝ v z)) (hτρ _ (hver z hz))
  have himg' : ∀ z ∈ vertices R₀ a₀, φ '' (ρ '' segment ℝ v z) = φ₀ '' segment ℝ v z :=
    fun z hz => (image_comp φ ρ _).symm.trans (he.mono (hseg z hz)).image_eq
  refine ⟨fun w => ρ '' segment ℝ v (τ w), ρ v, ⟨fun w hw => ?_, fun w hw => ?_,
    fun w hw w' hw' hne => ?_⟩, ?_⟩
  · have hvw : v ≠ τ w := fun e =>
      (vertex_bounds ha₀ hR₀ (hτ w hw)).2.2 (e ▸ vertex_mem ha₀ hv hv')
    have hs' := hseg _ (hτ w hw)
    have := (isArc_segment hvw).image (hc.mono hs') (hb.injOn.mono hs')
    rwa [hτρ w hw] at this
  · rintro _ ⟨⟨z, hz, rfl⟩, hne⟩
    have hzo := segment_sdiff_subset ha₀ hv hv' (hτ w hw)
      ⟨hz, fun e => hne (by rw [mem_singleton_iff.1 e, hτρ w hw]; rfl)⟩
    obtain ⟨y, hy, hyz⟩ := hs _ (mem_image_of_mem _ (mem_image_of_mem _ (hτ w hw)))
      (mem_image_of_mem φ₀ hz)
    rw [← show φ (ρ z) = φ₀ z from he (BordismPresentation.openHoledDisc_subset R₀ a₀ hzo)] at hyz
    have hyo := mem_open_of_apply_mem hφ hy.1 (hyz ▸ mem_image_of_mem φ (hbo.mapsTo hzo))
    exact ⟨hbo.mapsTo hzo, hφ.2.1 hyo (hbo.mapsTo hzo) hyz ▸ hy.2⟩
  · have hne' : τ w ≠ τ w' := fun e => hne (by rw [← hτρ w hw, e, hτρ w' hw'])
    rw [← hb.injOn.image_inter (hseg _ (hτ w hw)) (hseg _ (hτ w' hw')),
      FurtherNotions.LegoGraph.segment_inter_segment ha₀ hv hv' (hτ w hw) (hτ w' hw') hne',
      image_singleton]
  · ext A
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨ρ z, hver z hz, ?_⟩
      simp only [hτ' z hz, himg' z hz]
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, mem_image_of_mem _ (hτ w hw), (himg' _ (hτ w hw)).symm⟩

/-- **The star of a marking in a lower chart.** -/
theorem IsLowerChart.exists_isLowerStar (h : IsLowerChart M R a φ) :
    ∃ A p, IsLowerStar R a A p ∧
      seamsIn M.edges (φ '' openHoledDisc R a) = (fun v => φ '' A v) '' vertices R a :=
  (isPieceStar M h.isPieceChart.2.2.1).exists_isLowerStar (isCutSystem M) h.isRowDisc h.isPieceChart
    fun A hA => by
      obtain ⟨s, hs, -, rfl⟩ := h.edges A hA
      exact image_mono hs

/-- The arcs of a lower star lie in the closed lower half. -/
theorem IsLowerStar.subset_lowerHalf {A : ℂ → Set ℂ} {p v : ℂ} (hA : IsLowerStar R a A p)
    (h : IsRowDisc R a) (hv : v ∈ vertices R a) : A v ⊆ lowerHalf R a := fun z hz => by
  by_cases hzv : z = v
  · exact hzv ▸ ⟨vertices_subset_holedDisc h.mem h.half_lt hv, show v.im ≤ 0 by
      linarith [(vertex_bounds h.mem h.half_lt hv).1]⟩
  · have := hA.subset v hv ⟨hz, hzv⟩
    exact ⟨BordismPresentation.openHoledDisc_subset R a this.1, this.2⟩

/-- **An edge is drawn from the outer circle** in each lower chart. -/
theorem IsLowerChart.exists_isRoot (h : IsLowerChart M R a φ) : ∃ A ∈ M.edges, IsRoot R a φ A := by
  obtain ⟨A, p, hA, he⟩ := h.exists_isLowerStar
  have hv : -R * Complex.I ∈ vertices R a := mem_insert _ _
  exact ⟨_, (he.symm.subset (mem_image_of_mem _ hv)).1, _, hA.subset_lowerHalf h.isRowDisc hv,
    (hA.isArc _ hv).isConnected.isPreconnected, (hA.isArc _ hv).right_mem, rfl⟩

end FurtherTheorems.MaximalMarkings
