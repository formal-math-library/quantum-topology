/-
The outer circles of two associativity moves which follow each other.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Glue
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.OuterCircle
import Canon.Lemmas.FurtherNotions.SeamMoves

/-!
# The outer circle of a second associativity move

After an associativity move of a sphere with four holes the cut surrounds the last two of three
holes in a row, before one the first two.  So a second move has another outer circle.

## Main result

* `FurtherNotions.SeamMoves.exists_outer_ne`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory FurtherTheorems.MaximalMarkings
open Surface hiding Marking MarkingClass
open BordismPresentation.Markings (mem_open_of_apply_mem mem_region)

noncomputable section

namespace FurtherNotions.SeamMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M M' : Marking X} {φ φ' : ℂ → S}

/-- The only cut of a sphere with four holes is a drawn cut. -/
theorem exists_isDrawnCut_of_hasCutAt (hS : IsOfType S 0 4 0) (hM : M.curves.ncard = 1) {b : ℝ}
    (hb : b = -1 ∨ b = 1) (h : HasCutAt M φ b) : ∃ L, IsDrawnCut 4 {-2, 0, 2} φ b 2 M L := by
  have := X.t2Space
  have hb' : (b : ℂ) = -1 ∨ (b : ℂ) = 1 := by rcases hb with rfl | rfl <;> simp
  have hr := (isRoundCut_four hb).1
  have hc : M.curves = {φ '' sphere (b : ℂ) 2} := by
    obtain ⟨c, hc⟩ := ncard_eq_one.1 hM
    rw [hc, show φ '' sphere (b : ℂ) 2 = c from hc.subset h.2.1]
  have hp : M.points \ φ '' sphere (b : ℂ) 2 = ∅ :=
    sdiff_eq_empty.2 (M.points_subset.trans (by simp [hc]))
  have hφ := h.isPieceChart hb'
  have hC := (FurtherNotions.isCutSystem M).sdiff_singleton h.2.1
  rw [hc, hp, Set.sdiff_self] at hφ hC
  -- the chart covers the surface, so each edge is drawn by a connected set
  have hbij := bijOn_fourHoles hS ⟨by norm_num, hr.hole, hr.disjoint⟩ (empty_union _ ▸ hφ)
  have : CompactSpace (holedDisc 4 {-2, 0, 2}) :=
    isCompact_iff_compactSpace.1 (BordismPresentation.isCompact_holedDisc 4 {-2, 0, 2})
  have hd : IsDrawnBelow M 4 {-2, 0, 2} {sphere (b : ℂ) 2} {s | φ '' s ∈ M.distinguished} φ := by
    refine hr.isDrawnBelow (by norm_num) hC hφ (by simp [hc]) (empty_subset _) fun A hA => ?_
    have hA' := (isPreconnected_edge M hA.1).preimage_of_isClosedMap hbij.injOn.injective
      hφ.1.domRestrict.isClosedMap (by
        rw [range_domRestrict, hbij.image_eq]
        exact subset_univ A)
    have e : φ '' (Subtype.val '' ((holedDisc 4 {-2, 0, 2}).domRestrict φ ⁻¹' A)) = A := by
      rw [← image_comp]
      exact image_preimage_eq_of_subset fun x _ => by
        obtain ⟨z, hz, rfl⟩ := hbij.surjOn (mem_univ x)
        exact ⟨⟨z, hz⟩, rfl⟩
    refine ⟨_, ?_, hA'.image _ continuous_subtype_val.continuousOn, e, by rw [mem_ofPred_eq, e]⟩
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨z.2, ?_⟩
    by_cases hzo : (z : ℂ) ∈ openHoledDisc 4 {-2, 0, 2}
    · exact not_lt.1 fun hi : 0 < (z : ℂ).im =>
        disjoint_left.1 (h.2.2.2.1 A hA.1) hz ⟨z, ⟨hzo, hi⟩, rfl⟩
    -- on a circle the edge has its end, the lowest point
    have hzb : φ z ∈ I.boundary S := by
      rw [← compl_compl (I.boundary S), ModelWithCorners.compl_boundary,
        ← (isCutComponent_empty_iff X hS).1 hφ.2.2.1]
      exact fun h => hzo (mem_open_of_apply_mem hφ z.2 h)
    have hzv := hC.mem_vertices (by norm_num) hφ z.2 hzo (.inr (((isCompact_edge M hA.1).2
      hz).resolve_left (fun hr => (mem_region.1 hr).1 hzb) |>.resolve_left fun hp => ?_))
    · exact (vertex_bounds hr.hole (by norm_num) hzv).1.trans (by norm_num)
    · obtain ⟨c, hc, hzc⟩ := M.points_subset hp
      exact disjoint_left.1 (M.disjoint_boundary c hc) hzc hzb
  obtain ⟨L, hML, hL⟩ := hd.exists_without
  exact ⟨L, hd.isDrawnCut hML hL (by simpa using h.2.2.1)⟩

/-- In a sphere with four holes the cut around the last two holes of one chart is drawn around the
first two holes of another chart only if their outer circles are different. -/
theorem outer_ne_of_hasCutAt [FiniteDimensional ℝ E] (hS : IsOfType S 0 4 0)
    (hM : M.curves.ncard = 1) (h : HasCutAt M φ 1) (h' : HasCutAt M φ' (-1)) :
    φ (-4 * Complex.I) ≠ φ' (-4 * Complex.I) := by
  obtain ⟨L, hL⟩ := exists_isDrawnCut_of_hasCutAt hS hM (.inr rfl) (by simpa using h)
  obtain ⟨L', hL'⟩ := exists_isDrawnCut_of_hasCutAt hS hM (.inl rfl) (by simpa using h')
  simpa using hL.outer_ne hS hM hL'

/-- An associativity move keeps the number of cuts, if there is only one. -/
theorem ncard_curves_eq_one (hM : M.curves.ncard = 1) (h : HasCutAt M φ (-1)) (h' : HasCutAt M' φ 1)
    (ho : Marking.AgreeOutside (φ '' openHoledDisc 4 {-2, 0, 2}) M M') : M'.curves.ncard = 1 := by
  obtain ⟨c, hc⟩ := ncard_eq_one.1 hM
  have he := ho.2.2.1
  rw [(h.curves_points (.inl rfl)).1, (h'.curves_points (.inr rfl)).1, hc,
    ← show φ '' sphere (-1) 2 = c from hc.subset h.2.1, Set.sdiff_self] at he
  exact ncard_eq_one.2 ⟨_, (sdiff_eq_empty.1 he.symm).antisymm (singleton_subset_iff.2 h'.2.1)⟩

/-- **A second associativity move has another outer circle.**  So no edge could be distinguished at
the outer circle before and after each move. -/
theorem exists_outer_ne [FiniteDimensional ℝ E] (hS : IsOfType S 0 4 0) (hM : M.curves.ncard = 1)
    (h : IsAssociativityMove M M') : ∃ φ, HasCutAt M φ (-1) ∧ HasCutAt M' φ 1 ∧
      ∀ φ', HasCutAt M' φ' (-1) → φ' (-4 * Complex.I) ≠ φ (-4 * Complex.I) := by
  obtain ⟨φ, hφ, hφ', ho⟩ := h
  exact ⟨φ, hφ, hφ', fun φ' h' =>
    (outer_ne_of_hasCutAt hS (ncard_curves_eq_one hM hφ hφ' ho) hφ' h').symm⟩

end FurtherNotions.SeamMoves
