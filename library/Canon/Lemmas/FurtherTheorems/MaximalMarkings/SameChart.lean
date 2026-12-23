/-
Markings with the same circle in the same chart as one more cut.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.CommonCuts
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.LowerStar
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Same
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ZMoves

/-!
# One circle in one chart

Two markings which draw their edges in the lower half of the same chart have isotopic edges there.
So a round circle in a chart determines the marking with this circle as one more cut, up to isotopy
and the distinguished edges.

## Main results

* `FurtherTheorems.MaximalMarkings.IsLowerChart.exists_equiv`: the edges in one piece.
* `FurtherTheorems.MaximalMarkings.IsDrawnCut.isSame_of_chart`: one circle in one chart.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N N' : Marking X} {R b r : ℝ} {a : Finset ℂ} {φ : ℂ → S} {B B' : Set ℂ}

/-- A lower chart of a marking is one of each marking with the same edges in its piece. -/
theorem IsLowerChart.congr (h : IsLowerChart M R a φ) (hc : N.curves = M.curves)
    (hp : N.points = M.points) (he : seamsIn N.edges (φ '' openHoledDisc R a) =
      seamsIn M.edges (φ '' openHoledDisc R a)) : IsLowerChart N R a φ :=
  ⟨h.isRowDisc, hc ▸ hp ▸ h.isPieceChart, fun A hA => h.edges A (he ▸ hA)⟩

variable [FiniteDimensional ℝ E]

/-- **The edges in one piece.**  If two markings have the same lower chart, then the first one is
isotopic to a marking with the edges of the second one in this piece. -/
theorem IsLowerChart.exists_equiv (h : IsLowerChart M R a φ) (h' : IsLowerChart N R a φ) :
    ∃ L : Marking X, M ≈ L ∧ L.curves = M.curves ∧ L.points = M.points ∧
      ∀ U, IsCutComponent I M.curves U → seamsIn L.edges U =
        seamsIn (if U = φ '' openHoledDisc R a then N else M).edges U := by
  have := X.t2Space
  have hφ := h.isPieceChart
  obtain ⟨A, p, hA, heA⟩ := h.exists_isLowerStar
  obtain ⟨B, q, hB, heB⟩ := h'.exists_isLowerStar
  obtain ⟨u, hu, huAB⟩ := hA.exists_isotopicThrough h.isRowDisc hB
  obtain ⟨k, hk, hk0, hk1⟩ := exists_pushHomeo_of_isOpen
    ((isCutSystem M).isOpen_piece Subset.rfl hφ.2.2.1) hφ hu
  have hkU : ∀ C : Set S, Disjoint C (φ '' openHoledDisc R a) → (k : S ≃ₜ S) '' C = C :=
    fun C hC => (image_congr fun x hx => hk0 x (disjoint_left.1 hC hx)).trans (image_id' C)
  have hkO : (k : S ≃ₜ S) '' (φ '' openHoledDisc R a) = φ '' openHoledDisc R a := by
    rw [← compl_inj_iff, ← image_compl_eq (k : S ≃ₜ S).bijective]
    exact hkU _ disjoint_compl_left
  have hcurve : ∀ c ∈ M.curves, Disjoint c (φ '' openHoledDisc R a) := fun c hc =>
    disjoint_left.2 fun x hx hx' => (mem_region.1 (subset_region hφ.2.2.1 hx')).2 c hc hx
  refine ⟨image k M, ⟨⟨k, homeoGroup_le_fixing k.2⟩, Homeomorph.mem_isotopicToOne.2 hk,
    isImage_image k M⟩, ?_, ?_, fun U hU => ?_⟩
  · exact (curves_image k M).trans
      ((image_congr fun c hc => hkU c (hcurve c hc)).trans (image_id _))
  · refine (points_image k M).trans (hkU _ (disjoint_left.2 fun x hx hx' => ?_))
    obtain ⟨c, hc, hxc⟩ := M.points_subset hx
    exact disjoint_left.1 (hcurve c hc) hxc hx'
  · rw [edges_image]
    split_ifs with hUO
    · rw [hUO, ← hkO, seamsIn_image, hkO, heA, heB, image_image]
      refine image_congr fun v hv => ?_
      rw [← huAB v hv, image_image, image_image]
      exact image_congr fun z hz => hk1 z (hA.subset_lowerHalf h.isRowDisc hv hz).1
    · have hd := (eq_or_disjoint hφ.2.2.1 hU).resolve_left hUO
      rw [← hkU U hd, seamsIn_image, hkU U hd]
      refine (image_congr fun C hC => hkU C ?_).trans (image_id _)
      exact disjoint_of_mem_seamsIn_of_subset Subset.rfl hU
        ((isCutSystem M).isOpen_piece Subset.rfl hφ.2.2.1) hd hC

/-- **One circle in one chart** determines the marking with this circle as one more cut, up to its
distinguished edges. -/
theorem IsDrawnCut.isSame_of_chart (h : IsDrawnCut R a φ b r N M) (h' : IsDrawnCut R a φ b r N' M) :
    IsSame N N' := by
  have := X.t2Space
  have hφ := h.isLowerChart.isPieceChart
  have hB : IsSides b r (closedBall (b : ℂ) r) (ball (b : ℂ) r)ᶜ := Or.inl ⟨rfl, rfl⟩
  obtain ⟨R₁, a₁, T₁, hT₁⟩ := hB.exists_isSideMap h.isRoundCut
  obtain ⟨R₂, a₂, T₂, hT₂⟩ := hB.symm.exists_isSideMap h.isRoundCut
  obtain ⟨e₁, h₁⟩ := h.isLowerChart_comp hB hT₁
  obtain ⟨e₂, h₂⟩ := h.isLowerChart_comp hB.symm hT₂
  have hne : φ ∘ T₂ '' openHoledDisc R₂ a₂ ≠ φ ∘ T₁ '' openHoledDisc R₁ a₁ := fun e => by
    rw [e₁, e₂] at e
    obtain ⟨_, z, hz, rfl⟩ := (isConnected_of_isCutComponent (h.isCutComponent hB)).nonempty
    obtain ⟨w, hw, hwz⟩ := e.symm.subset (mem_image_of_mem φ hz)
    exact hz.2 fun hz' => hw.2 (hφ.2.1 hw.1 hz.1 hwz ▸ ball_subset_closedBall hz')
  obtain ⟨L, hL, hLc, hLp, hLe⟩ := h₁.exists_equiv (h'.isLowerChart_comp hB hT₁).2
  obtain ⟨K, hK, hKc, hKp, hKe⟩ := (h₂.congr hLc hLp ((hLe _ h₂.isPieceChart.2.2.1).trans
    (by rw [if_neg hne]))).exists_equiv (h'.isLowerChart_comp hB.symm hT₂).2
  refine ⟨K, Setoid.trans hL hK, by rw [hKc, hLc, h.curves, h'.curves],
    by rw [hKp, hLp, h.points, h'.points], edges_eq_of_stars (by rw [hKc, hLc, h.curves, h'.curves])
      fun U hU => ?_⟩
  rw [hKc] at hU
  rw [hKe U hU]
  split_ifs with hU₂
  · rfl
  rw [hLc] at hU
  rw [hLe U hU]
  split_ifs with hU₁
  · rfl
  -- the other pieces are disjoint from the old piece
  have hU' : IsCutComponent I M.curves U ∧ U ≠ φ '' openHoledDisc R a := by
    rw [h.curves] at hU
    refine ((h.isRoundCut.isCutComponent_iff hφ).1 hU).resolve_right fun hU => hU.elim (fun e =>
      hU₁ ?_) fun e => hU₂ ?_
    exacts [by rw [e, e₁, sdiff_compl], by rw [e, e₂]]
  have hd := (eq_or_disjoint hφ.2.2.1 hU'.1).resolve_left hU'.2
  have hO := (isCutSystem M).isOpen_piece Subset.rfl hφ.2.2.1
  have he := h.edges_sdiff.trans h'.edges_sdiff.symm
  exact Subset.antisymm
    (fun A hA => ⟨(he.subset ⟨hA.1, fun hA' => hA'.2.ne_empty (disjoint_of_mem_seamsIn_of_subset
      (h.curves ▸ subset_insert _ _) hU'.1 hO hd hA).inter_eq⟩).1, hA.2⟩)
    fun A hA => ⟨(he.superset ⟨hA.1, fun hA' => hA'.2.ne_empty (disjoint_of_mem_seamsIn_of_subset
      (h'.curves ▸ subset_insert _ _) hU'.1 hO hd hA).inter_eq⟩).1, hA.2⟩

end FurtherTheorems.MaximalMarkings
