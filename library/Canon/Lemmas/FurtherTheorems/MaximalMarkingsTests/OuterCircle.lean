/-
The outer circles of two A-moves which follow each other.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.CyclicOrder
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.MarkedSides

/-!
# The outer circle of a second A-move

An A-move leads to a marking of a sphere with four holes whose cut surrounds the last two of three
holes in a row.  When another chart draws this cut around the first two holes, as before an A-move,
its outer circle is another boundary circle.  So an edge to the outer circle does not stay one.

## Main result

* `FurtherTheorems.MaximalMarkings.IsDrawnCut.outer_ne`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M L L' : Marking X} {φ φ' : ℂ → S}

/-- **The outer circle of a second A-move.**  In a sphere with four holes let a chart draw the only
cut around the last two holes, and another chart around the first two.  Then their outer circles are
different. -/
theorem IsDrawnCut.outer_ne [FiniteDimensional ℝ E] (hS : IsOfType S 0 4 0)
    (hM : M.curves.ncard = 1) (h : IsDrawnCut 4 {-2, 0, 2} φ 1 2 M L)
    (h' : IsDrawnCut 4 {-2, 0, 2} φ' (-1) 2 M L') :
    φ (-(4 : ℝ) * Complex.I) ≠ φ' (-(4 : ℝ) * Complex.I) := by
  intro e
  have hR := h.isLowerChart.isRowDisc
  have hD := vertices_subset_holedDisc hR.mem hR.half_lt
  -- the markings without the cut
  have key : ∀ {φ : ℂ → S} {b : ℝ} {L : Marking X}, IsDrawnCut 4 {-2, 0, 2} φ b 2 M L →
      ∃ K, IsDrawnCut 4 {-2, 0, 2} φ b 2 M K ∧
        IsDrawnBelow K 4 {-2, 0, 2} ∅ {s | -(4 : ℝ) * Complex.I ∈ s} φ := fun h => by
    obtain ⟨K, hc, hp, he, hK⟩ := h.isLowerChart.exists_isDrawnBelow
    exact ⟨K, h.congr hc hp he, hK⟩
  obtain ⟨K, h, hKd⟩ := key h
  obtain ⟨K', h', hKd'⟩ := key h'
  obtain ⟨hc, hK, hKp, hφ, hint, hb⟩ := h.covers hS hM
  obtain ⟨hc', hK', hKp', hφ', hint', hb'⟩ := h'.covers hS hM
  have hB : IsSides 1 2 (closedBall ((1 : ℝ) : ℂ) 2) (ball ((1 : ℝ) : ℂ) 2)ᶜ := .inl ⟨rfl, rfl⟩
  have hC : IsSides (-1) 2 (closedBall ((-1 : ℝ) : ℂ) 2) (ball ((-1 : ℝ) : ℂ) 2)ᶜ :=
    .inl ⟨rfl, rfl⟩
  have hRB := h.isRoundCut.notMem_closedBall
  have hRC := h'.isRoundCut.notMem_closedBall
  have hv₀ : -(4 : ℝ) * Complex.I ∈ vertices 4 {-2, 0, 2} := mem_insert _ _
  -- the sides of the cut are the same in both charts
  have hin := hB.closure_inter_markedPoints h.isRoundCut hR hφ hb
  have hin' := hC.closure_inter_markedPoints h'.isRoundCut hR hφ' hb'
  have hout := hB.symm.closure_inter_markedPoints h.isRoundCut hR hφ hb
  have hout' := hC.symm.closure_inter_markedPoints h'.isRoundCut hR hφ' hb'
  have hm : ∀ {φ : ℂ → S}, BijOn φ (holedDisc 4 {-2, 0, 2}) univ → ∀ {v T},
      v ∈ vertices 4 {-2, 0, 2} → φ v ∈ φ '' (vertices 4 {-2, 0, 2} ∩ T) → v ∈ T := by
    rintro φ hb v T hv ⟨w, hw, e⟩
    exact hb.injOn (hD hw.1) (hD hv) e ▸ hw.2
  have hU := hint.trans hint'.symm
  have hV' := ((h.eq_side_or hB (h'.isCutComponent hC.symm)
    (hU ▸ image_mono sdiff_subset)).resolve_left fun e' => hRB (hm hb hv₀ (by
      rw [← hin, ← e', hout', e]
      exact mem_image_of_mem φ' ⟨hv₀, fun h => hRC (ball_subset_closedBall h)⟩))).symm
  have hV := ((h.eq_side_or hB (h'.isCutComponent hC)
    (hU ▸ image_mono sdiff_subset)).resolve_right fun e' => hRC (hm hb' hv₀ (by
      rw [← hin', e', hout, ← e]
      exact mem_image_of_mem φ ⟨hv₀, fun h => hRB (ball_subset_closedBall h)⟩))).symm
  have hps : ∀ b : ℝ, (b - (2 : ℝ) * Complex.I : ℂ) ∈ sphere (b : ℂ) 2 := fun b => by simp
  have hp := (M.existsUnique_point _ (hc.superset rfl)).unique
    ⟨h.points ▸ mem_insert _ _, mem_image_of_mem φ (hps 1)⟩
    ⟨h'.points ▸ mem_insert _ _, hc'.subset (hc.superset rfl) ▸ mem_image_of_mem φ' (hps (-1))⟩
  -- the edge at the outer circle
  obtain ⟨A, hA, hAq⟩ := exists_edge_of_markedPoint M (hφ.2.2.2.2.2 hv₀)
  have hqA := (hAq.superset rfl).1
  obtain ⟨V, hVM, hAV⟩ := exists_piece_of_mem_edges M hA
  have hVU : V ⊆ φ '' openHoledDisc 4 {-2, 0, 2} := fun x hx => by
    rw [hint, ← ModelWithCorners.compl_boundary]
    exact (mem_region.1 (subset_region hVM hx)).1
  have hAU := hAV.2.mono (inter_subset_inter_right _ hVU)
  obtain ⟨s, hs, hsc, hsA⟩ := h.edges A ⟨hA, hAU⟩
  obtain ⟨s', hs', hsc', hsA'⟩ := h'.edges A ⟨hA, hU ▸ hAU⟩
  have hs₀ : -(4 : ℝ) * Complex.I ∈ s := by
    obtain ⟨z, hz, ez⟩ := hsA.superset hqA
    exact hb.injOn (hs hz).1 (hD hv₀) ez ▸ hz
  have hs₀' : -(4 : ℝ) * Complex.I ∈ s' := by
    obtain ⟨z, hz, ez⟩ := hsA'.superset hqA
    exact hb'.injOn (hs' hz).1 (hD hv₀) (ez.trans e) ▸ hz
  have := X.t2Space
  obtain rfl := (h.eq_side_or hB hVM hVU).resolve_left fun eV =>
    hRB (h.subset_side hB Subset.rfl (fun z hz => (hs hz).1) hsc (hsA ▸ eV ▸ hAV) hs₀)
  -- the markings without the cut are isotopic
  have ho : Marking.AgreeOutside (φ '' openHoledDisc 4 {-2, 0, 2}) K K' := by
    have hE : ∀ (K : Marking X) {T}, T ⊆ K.edges → T \ seamsIn T (I.interior S) = ∅ :=
      fun K T hT => by rw [seamsIn_interior K hT, Set.sdiff_self]
    refine ⟨⟨∅, empty_subset _, hφ.2.2.1⟩, ⟨∅, empty_subset _, hφ.2.2.1⟩, by rw [hK, hK'],
      by rw [hKp, hKp'], ?_⟩
    rw [hint]
    exact ⟨(hE K Subset.rfl).trans (hE K' Subset.rfl).symm,
      (hE K K.distinguished_subset).trans (hE K' K'.distinguished_subset).symm⟩
  obtain ⟨k, hk, -, -, hke, -⟩ := h.equiv_of_sides h' hKd hKd' hU ho hB hC hV hV' hp hRB hRC
    ⟨s, fun z hz => (hs hz).1, s', fun z hz => (hs' hz).1, hsc, hsc', hsA.trans hsA'.symm,
      hsA ▸ hAV, hs₀, hs₀'⟩
  let g : homeoGroup X.orientation (∅ : Set S) :=
    ⟨k, mem_homeoGroup_of_isotopic (Homeomorph.mem_isotopicToOne.1 hk)⟩
  have hg : ∀ v ∈ vertices 4 {-2, 0, 2}, (g : S ≃ₜ S) (φ v) = φ v := fun v hv =>
    homeoGroup_le_fixing g.2 _ (X.markedPoints_subset (hφ.2.2.2.2.2 hv))
  have hlow : ∀ {φ : ℂ → S} {K : Marking X}, IsLowerChart K 4 {-2, 0, 2} φ →
      φ '' openHoledDisc 4 {-2, 0, 2} = I.interior S →
        ∀ A ∈ K.edges, A ⊆ φ '' lowerHalf 4 {-2, 0, 2} := fun {φ K} h hint A hA => by
    obtain ⟨s, hs, -, rfl⟩ := h.edges A (hint ▸ (seamsIn_interior K Subset.rfl).superset hA)
    exact image_mono hs
  -- so both charts have the same last hole, which lies inside the cut in one of them only
  have hv : (2 - Complex.I / 2 : ℂ) ∈ vertices 4 {-2, 0, 2} := by simp [vertices]
  obtain ⟨hψ, hψi⟩ := isPieceChart_homeo_comp g hφ hint
  have hφv := eq_of_edges hR hK' hφ' hint' hb'.injOn (hlow h'.isLowerChart hint') hψ hψi
    (fun A hA => by
      obtain ⟨B, hB, rfl⟩ := hke.subset hA
      exact (image_comp (g : S ≃ₜ S) φ _).symm ▸ image_mono (hlow h.isLowerChart hint B hB))
    hv₀ ((hg _ hv₀).trans e) hv
  have hvC : (2 - Complex.I / 2 : ℂ) ∈ closedBall ((-1 : ℝ) : ℂ) 2 := hm hb' hv (by
    rw [← hin', ← hV, hin, ← hφv, Function.comp_apply, hg _ hv]
    refine mem_image_of_mem φ ⟨hv, mem_closedBall_iff_norm.2 ?_⟩
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    norm_num)
  have := (Complex.abs_re_le_norm _).trans (mem_closedBall_iff_norm.1 hvC)
  norm_num at this

end FurtherTheorems.MaximalMarkings
