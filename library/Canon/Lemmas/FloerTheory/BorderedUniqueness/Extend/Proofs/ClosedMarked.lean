/-
The corners in the region of the basepoint of the closed diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Extend.Proofs.ClosedRegions
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Edges

/-!
# The corners in the region of the basepoint

The region of a corner of a code holds the basepoint of the closed diagram exactly when the corner
is marked.  An unmarked region is a disc with a crossing corner.  Just outside the collar lie the
regions of the corners at the puncture, just inside that of the basepoint.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.IsClosing.mem_regionOf_iff_mem`: the marked corners.
* `FloerTheory.BorderedUniqueness.Extend.exists_corner_of_disjoint`: a disc with a corner.
* `FloerTheory.BorderedUniqueness.Extend.IsClosing.mem_regionOf_inside`: inside the collar.
* `FloerTheory.BorderedUniqueness.Extend.closingMap_chartPolar`: outside the collar.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
  BorderedFloer.Gluing BorderedFloer.CodeGluing
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.BorderedUniqueness.Nice (cap collar halfCircle outer capSide sideMap)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Extend

variable {H : AnalyticBorderedDiagram torusCircle} {γ : Fin 2 → Circle → H.Surface} {m : ℕ}
  {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin H.alphaCount ⊕ Fin 2} {up : Fin m → Fin (H.alphaCount + 1)}
  {P : Finset (Fin m × ZMod 4)} {pt : Fin m → H.Surface}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {v : H.Surface}

/-- **A region away from the direction of the basepoint** of a nice diagram is a disc with a
crossing corner. -/
theorem exists_corner_of_disjoint (hγ : IsLoopPair H γ)
    (hcode : IsBorderedCodeAt univ H.alpha (upperCircles H) γ p₀ edge low up P pt c v)
    (hn : IsNiceBordered H) {y : H.Surface} (hy : y ∉ H.alphaSet ∪ H.betaSet)
    (hd : Disjoint (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y) H.baseRay) :
    Nonempty (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y ≃ₜ ball (0 : ℂ) 1) ∧
      ∃ p k, p ≠ p₀ ∧
        cornerComponent c (p, k) = connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y := by
  have hγ' := isLoopPairAt_iff.2 hγ
  have hZ : ∀ s, torusCircle.matching (frontEnd s) = torusCircle.matching (backEnd s) := by decide
  obtain ⟨hA, hB⟩ := curves_eq hγ' hZ hcode
  set R := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y
  obtain ⟨hdisc, n, hn0, hcor⟩ : Nonempty (R ≃ₜ ball (0 : ℂ) 1) ∧
      ∃ n ≠ 0, HasCorners H.alphaSet H.betaSet n R := by
    rcases hn.2 y hy hd with ⟨-, hdisc, h2 | h4⟩ | ⟨q, q', -, ⟨f, hf, hfi, hfR, -⟩, h2⟩
    · exact ⟨hdisc, 2, two_ne_zero, h2⟩
    · exact ⟨hdisc, 4, four_ne_zero, h4⟩
    · obtain ⟨φ⟩ := (nonempty_homeomorph_rectangle zero_lt_one zero_lt_one hf hfi).2
      exact ⟨⟨(Homeomorph.setCongr hfR.symm).trans φ⟩, 2, two_ne_zero, h2⟩
  refine ⟨hdisc, ?_⟩
  have hcov : ∀ z : (H.alphaSet ∩ H.betaSet : Set H.Surface), ∃ p, p ≠ p₀ ∧ pt p = z := fun z => by
    obtain ⟨p, hp⟩ := (hcode.1.2.2.2 z).2 (.inr (by rw [hA]; exact ⟨z.2.1, hB.symm ▸ z.2.2⟩))
    exact ⟨p, fun e => hcode.1.2.2.1 (by rw [← e, hp]; exact hB.symm ▸ z.2.2), hp⟩
  choose pre hpre hpre' using hcov
  have henc := hcor (fun z => c (pre z)) fun z =>
    hpre' z ▸ CodeDomain.isCrossingChart hcode hA hB (hpre z)
  obtain ⟨⟨z, k⟩, hzk⟩ := Set.encard_ne_zero.1 (henc ▸ Nat.cast_ne_zero.2 hn0)
  refine ⟨pre z, k, hpre z, ?_⟩
  have hq : quadrantPoint (c (pre z)) k ∈ cornerSet (c (pre z)) k :=
    ⟨_, CornerChart.middle_mem_sector k, rfl⟩
  rw [← cornerComponent_eq (d := (pre z, k))
    (cornerSet_subset_cornerComponent hγ' hZ hcode _ hq)]
  exact (connectedComponentIn_eq (hzk hq)).symm

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y]
  [ConnectedSpace Y] {ι : OpenPartialHomeomorph (GluedSurface cap H) Y} {ε : ℝ} {w : Y}

omit [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y] [ConnectedSpace Y] in
/-- Just outside the collar the piece of the diagram is the punctured diagram shifted. -/
theorem closingMap_chartPolar {r : ℝ} (hr : r ∈ Ioo (1 / 2 : ℝ) (7 / 12)) {θ : ℝ}
    (hs : chartPolar H r θ ∈ (closingMap ι).source) :
    chartPolar H (5 * (r - 1 / 2)) θ ∈ (outerMap ι).source ∧
      outerMap ι (chartPolar H (5 * (r - 1 / 2)) θ) = closingMap ι (chartPolar H r θ) := by
  have ht : 5 * (r - 1 / 2) ∈ Ioc (0 : ℝ) (5 / 8) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have he : sideMap H sideRadius_mem (chartPolar H (5 * (r - 1 / 2)) θ) =
      right cap H (chartPolar H r θ) := by
    rw [chartPolar, Nice.sideMap_polar H sideRadius_mem ht (Complex.norm_exp_ofReal_mul_I θ),
      chartPolar]
    norm_num
    ring_nf
  refine ⟨⟨fun e => ?_, ?_⟩, congrArg ι he⟩
  · have hn := norm_polar (θ := θ) ht.1.le
    have htt := mem_endChart_target H (hn.trans_lt (ht.2.trans_lt (by norm_num)))
    have := congrArg H.endChart (mem_singleton_iff.1 e)
    rw [chartPolar, H.endChart.right_inv htt, H.endChart_spec.2.1] at this
    rw [this, norm_zero] at hn
    linarith [ht.1]
  · show sideMap H sideRadius_mem _ ∈ ι.source
    rw [he]
    exact hs.2

variable (h : IsClosing H ε ι w)
include h

/-- **The marked corners**: the regions that go into that of the basepoint. -/
theorem IsClosing.mem_regionOf_iff_mem (hγ : IsLoopPair H γ)
    (hcode : IsBorderedCodeAt univ H.alpha (upperCircles H) γ p₀ edge low up P pt c v)
    (hP : (p₀, 0) ∈ P) {d : Fin m × ZMod 4} {y : H.Surface} (hy : y ∈ cornerComponent c d)
    (hys : y ∈ (outerMap ι).source) :
    w ∈ (FarFloer.Based.Cells.cellPair (closedDiagram h)).regionOf (outerMap ι y) ↔ d ∈ P := by
  have hoff : y ∉ H.alphaSet ∪ H.betaSet := connectedComponentIn_subset _ _ hy
  rw [mem_iff_not_disjoint_baseRay (isLoopPairAt_iff.2 hγ) (by decide) hcode hP,
    ← cornerComponent_eq hy]
  refine ⟨fun hw hd => ?_, h.mem_regionOf_outerMap hys hoff⟩
  obtain ⟨-, hR, hnot⟩ := h.regionOf_outerMap hoff hd
  exact hnot (hR ▸ hw)

/-- Just inside the collar lies the region of the basepoint. -/
theorem IsClosing.mem_regionOf_inside {r : ℝ} (hr : r ∈ Ioo (5 / 12 : ℝ) (1 / 2)) {θ : ℝ}
    (hs : chartPolar H r θ ∈ (closingMap ι).source)
    (hoff : closingMap ι (chartPolar H r θ) ∈
      (FarFloer.Based.Cells.cellPair (closedDiagram h)).off) :
    w ∈ (FarFloer.Based.Cells.cellPair (closedDiagram h)).regionOf
      (closingMap ι (chartPolar H r θ)) := by
  rw [closingMap_apply] at hoff ⊢
  rw [h.off_cellPair] at hoff
  have hn := norm_polar (θ := θ) (show (0 : ℝ) ≤ r by linarith [hr.1])
  have ht := mem_endChart_target H (hn.trans_lt (hr.2.trans (by norm_num)))
  refine h.mem_regionOf_capSide hs.2 ⟨?_, fun hl => hoff ⟨_, .inl hl, rfl⟩⟩
  rintro (ho | hc)
  · exact (Nice.right_mem_outer_iff H hs.1).1 ho
      ⟨_, mem_closedBall_zero_iff.2 (hn.trans_le hr.2.le), rfl⟩
  · obtain ⟨u, hu⟩ := (right_mem_collar_iff H hs.1).1 hc
    have := congrArg H.endChart hu
    rw [(Nice.halfCircle_spec H u).2.1, chartPolar, H.endChart.right_inv ht] at this
    have hn' := Nice.norm_half u
    rw [this, hn] at hn'
    linarith [hr.2]

end FloerTheory.BorderedUniqueness.Extend

end
