/-
Bordered diagrams closed up along a circle about the puncture.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.PieceDomain
import Canon.Lemmas.FloerTheory.BorderedPairing.Sectors
import Canon.Lemmas.FloerAnalysis.HAT.CodeDomains

/-!
# Diagrams closed up along a circle

The punctured surface of a bordered diagram is one side of a circle in a closed surface with two
families of circles: the lower circles extend the α-curves, the upper ones are the β-circles, the
circle about the puncture and circles on the other side.  Functions on the regions of the diagram
extend by zero.

## Main definitions

* `FurtherProofs.BorderedRigid.IsClosing`: such a closed surface.
* `FurtherProofs.BorderedRigid.extend`: the extension by zero.

## Main results

* `FurtherProofs.BorderedRigid.IsClosing.regionOf_eq`: the regions of the diagram are regions.
* `FurtherProofs.BorderedRigid.IsClosing.isRegionConstant`: extensions are constant on regions.
* `FurtherProofs.BorderedRigid.IsClosing.pieceDomain_extend`: the diagram reads the function.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Cells
open BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedPairing

noncomputable section

namespace FurtherProofs.BorderedRigid

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z) {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace ℂ Y] {d : ℕ}

/-- The punctured surface of the diagram is, by the chart `s`, one side of an upper circle of the
pair `P`, and holomorphically so, by the chart `e`, outside a disc at the puncture.  The lower
circles cross the circle in the points `c` at the ends of the arcs, where the circle separates the
two sectors beside the end from the other side. -/
structure IsClosing (s e : OpenPartialHomeomorph H.Surface Y) (P : CurvePair Y d)
    (c : Fin (4 * k) → Y) : Prop where
  /-- Outside a disc the diagram is a piece of the surface. -/
  piece : IsPieceOf H e (P.union false) (P.union true)
  /-- There the two charts agree. -/
  eq_piece : ∀ x ∉ H.endChart.symm '' ball 0 (1 / 2), s x = e x
  /-- The side is the punctured surface. -/
  source_eq : s.source = {H.puncture}ᶜ
  /-- The α-curves are the lower circles on the side. -/
  mem_lower : ∀ x ≠ H.puncture, (s x ∈ P.union false ↔ x ∈ H.alphaSet)
  /-- The β-circles are the upper circles on the side. -/
  mem_upper : ∀ x ≠ H.puncture, (s x ∈ P.union true ↔ x ∈ H.betaSet)
  /-- The side is bounded by upper circles. -/
  closure_target : closure s.target ⊆ s.target ∪ P.union true
  /-- Different ends have different points. -/
  injective : Function.Injective c
  /-- They are not on the side. -/
  notMem_target : ∀ q, c q ∉ s.target
  /-- The other crossings are those of the diagram or away from the side. -/
  crossing_cases : ∀ p ∈ P.crossings, (∃ a ∈ H.alphaSet ∩ H.betaSet, e a = p) ∨
    p ∈ range c ∨ p ∉ closure s.target
  /-- The quarters at the point of an end: the sectors beside it and two on the other side. -/
  exists_chart : ∀ q, ∃ Ψ : OpenPartialHomeomorph Y ℂ, IsStraightening 1 (c q) Ψ ∧
    (∀ z ∈ Ψ.source, (z ∈ P.union false ↔ (Ψ z).im = 0) ∧ (z ∈ P.union true ↔ (Ψ z).re = 0)) ∧
    (∃ r ∈ Ioo (0 : ℝ) 1, ∃ θ : ℝ, InSector H.angle q.castSucc θ ∧
      s (H.endChart.symm ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ∈
        cornerSet (CornerChart.onUniv Ψ) 0) ∧
    (∃ y ∉ s.target, y ∈ cornerSet (CornerChart.onUniv Ψ) 1) ∧
    (∃ y ∉ s.target, y ∈ cornerSet (CornerChart.onUniv Ψ) 2) ∧
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ θ : ℝ, InSector H.angle q.succ θ ∧
      s (H.endChart.symm ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ∈
        cornerSet (CornerChart.onUniv Ψ) 3

variable {H}

/-- A function on the diagram extended by zero. -/
def extend (s : OpenPartialHomeomorph H.Surface Y) (n : H.Surface → ℤ) : Y → ℤ :=
  s.target.indicator (n ∘ s.symm)

variable {s e : OpenPartialHomeomorph H.Surface Y} {n : H.Surface → ℤ}

omit [ChartedSpace ℂ Y] in
/-- The extension at a point of the side. -/
theorem extend_apply {a : H.Surface} (ha : a ∈ s.source) : extend s n (s a) = n a := by
  rw [extend, indicator_of_mem (s.map_source ha), Function.comp_apply, s.left_inv ha]

namespace IsClosing

variable {P : CurvePair Y d} {c : Fin (4 * k) → Y} (h : IsClosing H s e P c)
include h

/-- A point off the curves is not the puncture. -/
theorem mem_source {a : H.Surface} (ha : a ∉ H.alphaSet ∪ H.betaSet) : a ∈ s.source := by
  rw [h.source_eq]
  rintro rfl
  exact ha (.inl (.inl (.inl rfl)))

/-- A point of the side is off the circles when it is off the curves. -/
theorem mem_off_iff {a : H.Surface} (ha : a ∈ s.source) :
    s a ∈ P.off ↔ a ∉ H.alphaSet ∪ H.betaSet := by
  rw [h.source_eq] at ha
  rw [P.mem_off_iff, Bool.forall_bool, h.mem_lower a ha, h.mem_upper a ha, mem_union, not_or]

/-- **The regions of the diagram are regions of the surface.** -/
theorem regionOf_eq {a : H.Surface} (ha : a ∉ H.alphaSet ∪ H.betaSet) :
    P.regionOf (s a) = s '' connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a := by
  have hoff : s a ∈ P.off := (h.mem_off_iff (h.mem_source ha)).2 ha
  have hsub : connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a ⊆ s.source := fun b hb =>
    h.mem_source (connectedComponentIn_subset _ _ hb)
  have htarget : P.regionOf (s a) ⊆ s.target := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset s.open_target
      ⟨s a, mem_connectedComponentIn hoff, s.map_source (h.mem_source ha)⟩ ?_
    rintro z ⟨hz, hzR⟩
    exact (h.closure_target hz).resolve_right
      (P.mem_off_iff.1 (connectedComponentIn_subset _ _ hzR) true)
  refine Subset.antisymm (fun z hz => ⟨s.symm z, ?_, s.right_inv (htarget hz)⟩) ?_
  · refine (isPreconnected_connectedComponentIn.image s.symm
      (s.continuousOn_symm.mono htarget)).subset_connectedComponentIn
        ⟨s a, mem_connectedComponentIn hoff, s.left_inv (h.mem_source ha)⟩ ?_
          (mem_image_of_mem _ hz)
    rintro _ ⟨w, hw, rfl⟩
    refine (h.mem_off_iff (s.map_target (htarget hw))).1 ?_
    rw [s.right_inv (htarget hw)]
    exact connectedComponentIn_subset _ _ hw
  · refine (isPreconnected_connectedComponentIn.image s
      (s.continuousOn.mono hsub)).subset_connectedComponentIn
        (mem_image_of_mem s (mem_connectedComponentIn ha)) ?_
    rintro _ ⟨b, hb, rfl⟩
    exact (h.mem_off_iff (hsub hb)).2 (connectedComponentIn_subset _ _ hb)

/-- A point of the side off the circles is a point off the curves. -/
theorem exists_eq_of_mem_target {y : Y} (hy : y ∈ P.off) (hs : y ∈ s.target) :
    ∃ a ∉ H.alphaSet ∪ H.betaSet, s a = y := by
  refine ⟨s.symm y, (h.mem_off_iff (s.map_target hs)).1 ?_, s.right_inv hs⟩
  rwa [s.right_inv hs]

variable (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
  ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
include hn

/-- **Extensions are constant on the regions.** -/
theorem isRegionConstant : P.IsRegionConstant (extend s n) := by
  intro q hq r hr
  have key : ∀ {y z : Y}, y ∈ P.off → y ∈ s.target → z ∈ P.regionOf y →
      z ∈ s.target ∧ extend s n z = extend s n y := by
    intro y z hy hs hz
    obtain ⟨a, ha, rfl⟩ := h.exists_eq_of_mem_target hy hs
    rw [h.regionOf_eq ha] at hz
    obtain ⟨b, hb, rfl⟩ := hz
    have hbs := h.mem_source (connectedComponentIn_subset _ _ hb)
    exact ⟨s.map_source hbs, by rw [extend_apply hbs, extend_apply (h.mem_source ha),
      hn a ha b hb]⟩
  by_cases hs : q ∈ s.target
  · exact (key hq hs hr).2
  · have hr' : r ∉ s.target := fun hrs => hs (key (connectedComponentIn_subset _ _ hr) hrs (by
      rw [CurvePair.regionOf, ← connectedComponentIn_eq hr]
      exact mem_connectedComponentIn hq)).1
    rw [extend, indicator_of_notMem hs, indicator_of_notMem hr']

/-- **The diagram reads the function** off its extension. -/
theorem pieceDomain_extend (h0 : ∀ a ∈ H.alphaSet ∪ H.betaSet, n a = 0) :
    pieceDomain H e (extend s n) = n := by
  funext a
  by_cases ha : a ∈ H.alphaSet ∪ H.betaSet
  · rw [pieceDomain_eq_zero ha, h0 a ha]
  · have hne : a ≠ H.puncture := fun he => ha (he ▸ .inl (.inl (.inl rfl)))
    have hp := radialPush_notMem H a hne
    rw [pieceDomain_apply ha, ← h.eq_piece _ hp, extend_apply, radialPush_value H hn ha]
    rw [h.source_eq]
    exact fun he => hp (he ▸ puncture_mem H (by norm_num))

end IsClosing

end FurtherProofs.BorderedRigid
