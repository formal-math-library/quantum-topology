/-
The corners of functions extended to a closed surface.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.CrossingSums
import Canon.Lemmas.FurtherProofs.BorderedRigid.Closing

/-!
# Corners of extended functions

Let a function on the regions of a bordered diagram be extended by zero to a closed surface.  At
the crossings of the diagram it keeps its corners, at the end of an arc its values are those of
the two sectors beside the end and zero, and at the other crossings it vanishes.  So sums over the
crossings reduce to the diagram and the ends.

## Main results

* `FurtherProofs.BorderedRigid.IsClosing.defect_piece`: the corners in the diagram.
* `FurtherProofs.BorderedRigid.IsClosing.defect_end`: the corners at the ends.
* `FurtherProofs.BorderedRigid.IsClosing.dartValue_eq_zero`: there are no others.
* `FurtherProofs.BorderedRigid.IsClosing.finsum_crossings`: sums over the crossings.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Cells
open BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedPairing

noncomputable section

namespace FurtherProofs.BorderedRigid.IsClosing

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace ℂ Y] {d : ℕ}
  {s e : OpenPartialHomeomorph H.Surface Y} {P : CurvePair Y d} {c : Fin (4 * k) → Y}
  (h : IsClosing H s e P c) {n : H.Surface → ℤ}
include h

/-- The point at an end is a crossing. -/
theorem end_mem_crossings (q : Fin (4 * k)) : c q ∈ P.crossings := by
  obtain ⟨Ψ, hΨ, hax, -⟩ := h.exists_chart q
  obtain ⟨h1, h2⟩ := hax _ hΨ.mem_source
  rw [hΨ.map_self] at h1 h2
  exact ⟨h1.2 rfl, h2.2 rfl⟩

/-- A crossing of the diagram is on the side. -/
theorem piece_mem_target {a : H.Surface} (ha : a ∈ H.alphaSet ∩ H.betaSet) :
    e a ∈ s.target := by
  have hd := notMem_disc H (notMem_source_of_crossing ha) (ball_subset_ball
    (by norm_num : (1 / 2 : ℝ) ≤ 1))
  rw [← h.eq_piece a hd]
  refine s.map_source ?_
  rw [h.source_eq]
  exact fun he => hd (he ▸ puncture_mem H (by norm_num))

/-- **Sums over the crossings.**  A function of the crossings that vanishes away from the side is
summed over the crossings of the diagram and the ends. -/
theorem finsum_crossings {g : Y → ℚ} (hg : ∀ p ∈ P.crossings, p ∉ closure s.target → g p = 0) :
    ∑ᶠ p ∈ P.crossings, g p =
      (∑ᶠ a ∈ H.alphaSet ∩ H.betaSet, g (e a)) + ∑ q, g (c q) := by
  have hfin := BorderedFloer.finite_crossings (H := H)
  have hinj : InjOn e (H.alphaSet ∩ H.betaSet) := e.injOn.mono fun a ha => h.piece.mem_source a
    (notMem_disc H (notMem_source_of_crossing ha) (ball_subset_ball (by norm_num)))
  have hdis : Disjoint (e '' (H.alphaSet ∩ H.betaSet)) (range c) := by
    rw [disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨q, hq⟩
    exact h.notMem_target q (hq ▸ h.piece_mem_target ha)
  have hsub : e '' (H.alphaSet ∩ H.betaSet) ∪ range c ⊆ P.crossings := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨q, rfl⟩)
    exacts [h.piece.mem_crossing ha, h.end_mem_crossings q]
  rw [← finsum_mem_image hinj, ← finsum_eq_sum_of_fintype, ← finsum_mem_range h.injective,
    ← finsum_mem_union hdis (hfin.image _) (finite_range c)]
  refine finsum_mem_inter_support_eq _ _ _ ?_
  ext p
  refine ⟨fun ⟨hp, hp0⟩ => ⟨?_, hp0⟩, fun ⟨hp, hp0⟩ => ⟨hsub hp, hp0⟩⟩
  rcases h.crossing_cases p hp with ⟨a, ha, rfl⟩ | hq | hcl
  exacts [.inl ⟨a, ha, rfl⟩, .inr hq, absurd (hg p hp hcl) hp0]

variable (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
  ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
include hn

/-- The quarters at the point of an end read the sectors beside it. -/
theorem exists_chart_values (q : Fin (4 * k)) :
    ∃ Ψ : OpenPartialHomeomorph Y ℂ, IsStraightening 1 (c q) Ψ ∧
      (∀ z ∈ Ψ.source, (z ∈ P.union false ↔ (Ψ z).im = 0) ∧ (z ∈ P.union true ↔ (Ψ z).re = 0)) ∧
      extend s n (quadrantPoint (CornerChart.onUniv Ψ) 0) = n (H.sectorPoint q.castSucc) ∧
      extend s n (quadrantPoint (CornerChart.onUniv Ψ) 1) = 0 ∧
      extend s n (quadrantPoint (CornerChart.onUniv Ψ) 2) = 0 ∧
      extend s n (quadrantPoint (CornerChart.onUniv Ψ) 3) = n (H.sectorPoint q.succ) := by
  obtain ⟨Ψ, hΨ, hax, ⟨r, hr, θ, hθ, h0⟩, ⟨y₁, hs₁, h1⟩, ⟨y₂, hs₂, h2⟩, r', hr', θ', hθ', h3⟩ :=
    h.exists_chart q
  have hc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  have hq : ∀ j, ∀ y ∈ cornerSet (CornerChart.onUniv Ψ) j,
      extend s n (quadrantPoint (CornerChart.onUniv Ψ) j) = extend s n y := fun j y hy => by
    have hoff := hc.cornerSet_subset j hy
    have hsub := (hc.cornerSet_subset_iff j y).2 ⟨y, hy, mem_connectedComponentIn hoff⟩
    rw [← compl_eq_univ_sdiff] at hsub
    exact h.isRegionConstant hn y hoff.2 _ (hsub ⟨_, CornerChart.middle_mem_sector j, rfl⟩)
  have key : ∀ {j : Fin (4 * k + 1)} {r θ : ℝ}, r ∈ Ioo (0 : ℝ) 1 → InSector H.angle j θ →
      extend s n (s (H.endChart.symm ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) =
        n (H.sectorPoint j) := fun hr hθ => by
    obtain ⟨hoff, hv⟩ := apply_inSector H hn hr hθ
    rw [extend_apply (h.mem_source hoff), hv]
  exact ⟨Ψ, hΨ, hax, (hq 0 _ h0).trans (key hr hθ), (hq 1 _ h1).trans (indicator_of_notMem hs₁ _),
    (hq 2 _ h2).trans (indicator_of_notMem hs₂ _), (hq 3 _ h3).trans (key hr' hθ')⟩

/-- The point measure at an end is a quarter of the sum of the values beside it. -/
theorem pointMeasureAt_end (q : Fin (4 * k)) :
    pointMeasureAt (P.circles false) (P.circles true) (extend s n) (c q) =
      ((n (H.sectorPoint q.castSucc) : ℚ) + n (H.sectorPoint q.succ)) / 4 := by
  obtain ⟨Ψ, hΨ, hax, h0, h1, h2, h3⟩ := h.exists_chart_values hn q
  rw [pointMeasureAt_eq_sum (a := P.circles false) (b := P.circles true) (A := P.union false)
    (B := P.union true) rfl rfl (h.isRegionConstant hn)
    (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax),
    show ∑ j : ZMod 4, extend s n (quadrantPoint (CornerChart.onUniv Ψ) j) =
      extend s n (quadrantPoint (CornerChart.onUniv Ψ) 0) +
      extend s n (quadrantPoint (CornerChart.onUniv Ψ) 1) +
      extend s n (quadrantPoint (CornerChart.onUniv Ψ) 2) +
      extend s n (quadrantPoint (CornerChart.onUniv Ψ) 3) from Fin.sum_univ_four _,
    h0, h1, h2, h3]
  push_cast
  ring

variable [RiemannSurface Y]

/-- **Away from the side** the extension vanishes. -/
theorem dartValue_eq_zero {p : P.Crossing} (hp : (p : Y) ∉ closure s.target) (j : ZMod 4) :
    P.dartValue (extend s n) (p, j) = 0 := by
  by_contra hne
  refine hp (closure_mono ?_ (P.mem_closure_cornerRegion (p, j)))
  intro z hz
  have hv : extend s n z ≠ 0 := by
    rwa [h.isRegionConstant hn _ (P.cornerPoint_mem_off (p, j)) z hz]
  exact by_contra fun hs => hv (indicator_of_notMem hs _)

/-- **The corners at the ends** are the jumps between the sectors beside them. -/
theorem defect_end {p : P.Crossing} {q : Fin (4 * k)} (hp : (p : Y) = c q) :
    P.dartValue (extend s n) (p, 1) + P.dartValue (extend s n) (p, 3) -
      P.dartValue (extend s n) (p, 0) - P.dartValue (extend s n) (p, 2) =
        n (H.sectorPoint q.succ) - n (H.sectorPoint q.castSucc) := by
  obtain ⟨Ψ, hΨ, hax, h0, h1, h2, h3⟩ := h.exists_chart_values hn q
  have := CodeCells.alternatingSum_eq_dartValue (h.isRegionConstant hn) p (hp ▸ hΨ) hax
  rw [CornerChart.alternatingSum, h0, h1, h2, h3] at this
  linarith

variable (h0 : ∀ a ∈ H.alphaSet ∪ H.betaSet, n a = 0)
include h0

/-- **The corners in the diagram** are kept. -/
theorem defect_piece {x y : H.Generator} (hc : IndexAdditivity.HasCornerJumps n x y)
    {p : P.Crossing} {a : H.Surface} (ha : a ∈ H.alphaSet ∩ H.betaSet) (hp : (p : Y) = e a) :
    P.dartValue (extend s n) (p, 1) + P.dartValue (extend s n) (p, 3) -
      P.dartValue (extend s n) (p, 0) - P.dartValue (extend s n) (p, 2) =
        y.1.indicator 1 a - x.1.indicator 1 a := by
  obtain ⟨Ψ, hΨ, hax, hsum⟩ := hc a ha
  have hf := h.isRegionConstant hn
  obtain ⟨Φ, hΦ, hax', hq⟩ := h.piece.exists_chart ha hΨ hax hf
  have h1 := CodeCells.alternatingSum_eq_dartValue hf p (hp ▸ hΦ) hax'
  rw [h.pieceDomain_extend hn h0] at hq
  rw [CornerChart.alternatingSum] at hsum h1
  rw [← hq, ← hq, ← hq, ← hq, hsum] at h1
  linarith

/-- The point measures in the diagram are kept. -/
theorem pointMeasureAt_piece {a : H.Surface} (ha : a ∈ H.alphaSet ∩ H.betaSet) :
    pointMeasureAt (P.circles false) (P.circles true) (extend s n) (e a) =
      pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) n a := by
  rw [← h.piece.pointMeasureAt_eq (a := P.circles false) (b := P.circles true) rfl rfl ha
    (h.isRegionConstant hn), h.pieceDomain_extend hn h0]

/-- **Point measures over the crossings**: those of the diagram and those of the ends. -/
theorem finsum_pointMeasureAt {T : Set Y} :
    ∑ᶠ p ∈ P.crossings, (T.indicator 1 p : ℚ) *
        pointMeasureAt (P.circles false) (P.circles true) (extend s n) p =
      (∑ᶠ a ∈ H.alphaSet ∩ H.betaSet, (T.indicator 1 (e a) : ℚ) *
        pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) n a) +
      ∑ q, (T.indicator 1 (c q) : ℚ) *
        (((n (H.sectorPoint q.castSucc) : ℚ) + n (H.sectorPoint q.succ)) / 4) := by
  rw [h.finsum_crossings fun p hp hcl => ?_]
  · refine congrArg₂ (· + ·) (finsum_mem_congr rfl fun a ha => ?_)
      (Finset.sum_congr rfl fun q _ => ?_)
    · rw [h.pointMeasureAt_piece hn h0 ha]
    · rw [h.pointMeasureAt_end hn q]
  · rw [CurvePair.pointMeasureAt_eq (h.isRegionConstant hn) ⟨p, hp⟩,
      Finset.sum_eq_zero fun j _ => h.dartValue_eq_zero hn (p := ⟨p, hp⟩) hcl j]
    simp

end FurtherProofs.BorderedRigid.IsClosing
