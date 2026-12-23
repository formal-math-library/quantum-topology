/-
The crossings of the diagram closed by the peripheral circle.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.Peripheral.Code
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Extend.ClosedRim
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Extend.Proofs.ClosedDiagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Edges
import Canon.Lemmas.FloerApplications.Based.NICE.CellsNiceDomain

/-!
# The crossings of the closed diagram

The piece of the diagram in the closed surface carries the crossings of a code read off it, other
than the extra point, and the four points at which the rays meet the collar.  These are the
crossings of the closed diagram, named as those of the closed code: the crossing of the peripheral
code on the end `j` is on the ray of the end `1 - j` of the diagram.

## Main definitions

* `FloerTheory.BorderedUniqueness.Extend.closingMap`: the piece of the diagram in the closed
  surface.
* `FloerTheory.BorderedUniqueness.Extend.crossPoint`: the crossings.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.IsClosing.crossPoint_spec`: they are all the crossings.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open BorderedFloer.CurvePairing
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.BorderedUniqueness.Nice (cap collar halfCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Extend

variable {H : AnalyticBorderedDiagram torusCircle} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace ℂ Y] {ι : OpenPartialHomeomorph (GluedSurface cap H) Y}

/-- The piece of the diagram in the closed surface. -/
def closingMap (ι : OpenPartialHomeomorph (GluedSurface cap H) Y) :
    OpenPartialHomeomorph H.Surface Y :=
  (right cap H).trans ι

theorem closingMap_apply (y : H.Surface) : closingMap ι y = ι (right cap H y) := rfl

/-- The points at which the rays meet the circle of radius `1/2`, by the crossings of the
peripheral code. -/
def rimPoint (H : AnalyticBorderedDiagram torusCircle) (q : {q : Fin 5 // q ≠ 0}) : H.Surface :=
  rayPoint H (endRay (1 - Peripheral.endOf q.1)) (1 / 2)

/-- The crossings of the closed diagram, by those of the two pieces. -/
def crossPoint (ι : OpenPartialHomeomorph (GluedSurface cap H) Y) {m : ℕ} {p₀ : Fin m}
    (pt : Fin m → H.Surface) : {p // p ≠ p₀} ⊕ {q : Fin 5 // q ≠ 0} → Y :=
  Sum.elim (fun p => closingMap ι (pt p.1)) fun q => closingMap ι (rimPoint H q)

theorem endRay_endOf_bijective :
    Bijective fun q : {q : Fin 5 // q ≠ 0} => endRay (1 - Peripheral.endOf q.1) := by
  decide

/-- A ray point of radius `1/2` is on the circle and on the α-curves. -/
theorem rayPoint_half_mem (q : Fin (4 * 1)) :
    rayPoint H q (1 / 2) ∈ range (halfCircle H) ∧ rayPoint H q (1 / 2) ∈ H.alphaSet ∧
      rayPoint H q (1 / 2) ∈ H.endChart.source ∧
      rayPoint H q (1 / 2) ∉ H.endChart.symm '' ball 0 (1 / 2) := by
  have he : halfCircle H (Circle.exp (H.angle q)) = rayPoint H q (1 / 2) := by
    simp [halfCircle, rayPoint, div_eq_inv_mul]
  obtain ⟨hs, -, -, hr⟩ := rayPoint_spec H q (r := 1 / 2) ⟨by norm_num, by norm_num⟩
  exact ⟨⟨_, he⟩, .inr (mem_iUnion.2 ⟨_, hr⟩), hs, he ▸ (Nice.halfCircle_spec H _).2.2⟩

/-- A point of the circle on the α-curves is on a ray. -/
theorem exists_rayPoint_half {u : Circle} (h : halfCircle H u ∈ H.alphaSet) :
    ∃ q, halfCircle H u = rayPoint H q (1 / 2) := by
  obtain ⟨hs, hv, hb⟩ := Nice.halfCircle_spec H u
  rcases h with (h | h) | h
  · exact absurd (mem_singleton_iff.1 h ▸ puncture_mem H (by norm_num)) hb
  · obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
    exact absurd (ht ▸ hs) (alpha_notMem H i t)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    obtain ⟨q, -, -, hq⟩ := exists_rayPoint H hi hs fun e => hb (e ▸ puncture_mem H (by norm_num))
    rw [hv, Nice.norm_half] at hq
    exact ⟨q, hq⟩

variable [RiemannSurface Y] [CompactSpace Y] [ConnectedSpace Y] {ε : ℝ} {w : Y}
  (h : IsClosing H ε ι w)
include h

omit [RiemannSurface Y] [CompactSpace Y] [ConnectedSpace Y] in
/-- The circles are in the part that is kept, so in the source. -/
theorem IsClosing.curves_subset :
    circleSet (lowerCircle cap H) ∪ (right cap H '' H.betaSet ∪ range (collar H)) ⊆ ι.source :=
  (union_subset (range_subset_keptSet h.radius_mem h.disjoint_curves).1
    (range_subset_keptSet h.radius_mem h.disjoint_curves).2).trans h.isCapOff.subset_source

omit [RiemannSurface Y] [CompactSpace Y] [ConnectedSpace Y] in
/-- The piece is holomorphic both ways. -/
theorem IsClosing.mdifferentiable_closingMap :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (closingMap ι) (closingMap ι).source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (closingMap ι).symm (closingMap ι).target :=
  have hr : (right cap H).MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
    ⟨BoundaryCoordinates.ConformalSewing.contMDiffOn_toRight_symm.mdifferentiableOn (by simp),
      BoundaryCoordinates.ConformalSewing.contMDiffOn_toRight.mdifferentiableOn (by simp)⟩
  OpenPartialHomeomorph.MDifferentiable.trans hr
    ⟨h.isCapOff.mdifferentiableOn, h.isCapOff.mdifferentiableOn_symm⟩

/-- The families of the pair of the closed diagram. -/
theorem IsClosing.union_cellPair :
    (FarFloer.Based.Cells.cellPair (closedDiagram h)).union false =
        ι '' circleSet (lowerCircle cap H) ∧
      (FarFloer.Based.Cells.cellPair (closedDiagram h)).union true =
        ι '' (right cap H '' H.betaSet ∪ range (collar H)) := by
  constructor
  · rw [← iUnion_closedLower, ← iUnion_range_comp]
    rfl
  · rw [← iUnion_closedUpper, ← iUnion_range_comp]
    rfl

/-- Which points of the piece are on the lower circles. -/
theorem IsClosing.closingMap_mem_lower_iff {y : H.Surface} (hy : y ∈ (closingMap ι).source)
    (hd : y ∉ H.endChart.symm '' closedBall 0 (1 / 3)) :
    closingMap ι y ∈ (FarFloer.Based.Cells.cellPair (closedDiagram h)).union false ↔
      y ∈ H.alphaSet := by
  rw [h.union_cellPair.1, closingMap_apply, ← right_mem_lower_iff_of_third H hd]
  exact ⟨fun ⟨g, hg, he⟩ => ι.injOn (h.curves_subset (.inl hg)) hy.2 he ▸ hg,
    fun hm => ⟨_, hm, rfl⟩⟩

/-- Which points of the piece are on the upper circles. -/
theorem IsClosing.closingMap_mem_upper_iff {y : H.Surface} (hy : y ∈ (closingMap ι).source) :
    closingMap ι y ∈ (FarFloer.Based.Cells.cellPair (closedDiagram h)).union true ↔
      y ∈ H.betaSet ∪ range (halfCircle H) := by
  rw [h.union_cellPair.2, closingMap_apply]
  constructor
  · rintro ⟨g, hg, he⟩
    rw [ι.injOn (h.curves_subset (.inr hg)) hy.2 he] at hg
    refine hg.imp (fun ⟨x, hx, hxy⟩ => ?_) (right_mem_collar_iff H hy.1).1
    rwa [← (right cap H).injOn (Nice.outside_subset_source H (notMem_disc H
      (notMem_source_of_mem_betaSet H hx) (closedBall_subset_ball (by norm_num)))) hy.1 hxy]
  · exact fun hm => ⟨_, hm.imp (fun hb => ⟨y, hb, rfl⟩) (right_mem_collar_iff H hy.1).2, rfl⟩

omit [RiemannSurface Y] [CompactSpace Y] [ConnectedSpace Y] in
/-- The curves outside the radius `1/3` are in the source. -/
theorem IsClosing.mem_source {y : H.Surface}
    (hd : y ∉ H.endChart.symm '' closedBall 0 (1 / 3))
    (hy : y ∈ H.alphaSet ∪ (H.betaSet ∪ range (halfCircle H))) :
    y ∈ (closingMap ι).source := by
  have hs : y ∈ (right cap H).source := by
    rw [right_source]
    exact fun h' => hd (image_mono (closedBall_subset_closedBall (by norm_num)) h')
  exact ⟨hs, h.curves_subset (hy.imp (right_mem_lower_iff_of_third H hd).2 fun h' =>
    h'.imp (fun hb => ⟨y, hb, rfl⟩) (right_mem_collar_iff H hs).2)⟩

omit [RiemannSurface Y] [CompactSpace Y] [ConnectedSpace Y] in
/-- The points on the rim are in the source. -/
theorem IsClosing.rimPoint_mem (q : {q : Fin 5 // q ≠ 0}) :
    rimPoint H q ∉ H.endChart.symm '' closedBall 0 (1 / 3) ∧
      rimPoint H q ∈ (closingMap ι).source := by
  obtain ⟨hc, ha, -, hb⟩ := rayPoint_half_mem (H := H) (endRay (1 - Peripheral.endOf q.1))
  have hd : rimPoint H q ∉ H.endChart.symm '' closedBall 0 (1 / 3) := fun h' =>
    hb (image_mono (closedBall_subset_ball (by norm_num)) h')
  exact ⟨hd, h.mem_source hd (.inl ha)⟩

variable {γ : Fin 2 → Circle → H.Surface} (hγ : IsLoopPair H γ) {m : ℕ} {p₀ : Fin m}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin H.alphaCount ⊕ Fin 2}
  {up : Fin m → Fin (H.alphaCount + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → H.Surface}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {v : H.Surface}
  (hcode : IsBorderedCodeAt univ H.alpha (upperCircles H) γ p₀ edge low up P pt c v)
include hγ hcode

omit [RiemannSurface Y] [CompactSpace Y] [ConnectedSpace Y] in
/-- The crossings of the code are in the source, off the chart at the puncture. -/
theorem IsClosing.pt_mem {p : Fin m} (hp : p ≠ p₀) :
    pt p ∈ H.alphaSet ∩ H.betaSet ∧ pt p ∉ H.endChart.source ∧
      pt p ∈ (closingMap ι).source := by
  obtain ⟨hm, hs⟩ := crossing_spec (isLoopPairAt_iff.2 hγ) (by decide) hcode hp
  exact ⟨hm, hs, h.mem_source (notMem_disc H hs (closedBall_subset_ball (by norm_num)))
    (.inl hm.1)⟩

/-- **The crossings of the closed diagram.** -/
theorem IsClosing.crossPoint_spec :
    Injective (crossPoint ι pt : {p // p ≠ p₀} ⊕ {q : Fin 5 // q ≠ 0} → Y) ∧
      range (crossPoint ι pt : {p // p ≠ p₀} ⊕ {q : Fin 5 // q ≠ 0} → Y) =
        (FarFloer.Based.Cells.cellPair (closedDiagram h)).crossings := by
  have hpne : ∀ (p : {p // p ≠ p₀}) q, closingMap ι (pt p.1) ≠ closingMap ι (rimPoint H q) :=
    fun p q e => (h.pt_mem hγ hcode p.2).2.1 <| (closingMap ι).injOn (h.pt_mem hγ hcode p.2).2.2
      (h.rimPoint_mem q).2 e ▸ (rayPoint_half_mem _).2.2.1
  refine ⟨?_, subset_antisymm ?_ ?_⟩
  · rintro (p | q) (p' | q') e
    · exact congrArg Sum.inl (Subtype.ext (hcode.1.1 ((closingMap ι).injOn
        (h.pt_mem hγ hcode p.2).2.2 (h.pt_mem hγ hcode p'.2).2.2 e)))
    · exact absurd e (hpne p q')
    · exact absurd e.symm (hpne p' q)
    · exact congrArg Sum.inr (endRay_endOf_bijective.1 (rayPoint_injective H
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        ((closingMap ι).injOn (h.rimPoint_mem q).2 (h.rimPoint_mem q').2 e)).1)
  · rintro _ ⟨p | q, rfl⟩
    · obtain ⟨hm, hs, hsrc⟩ := h.pt_mem hγ hcode p.2
      exact ⟨(h.closingMap_mem_lower_iff hsrc (notMem_disc H hs (closedBall_subset_ball
        (by norm_num)))).2 hm.1, (h.closingMap_mem_upper_iff hsrc).2 (.inl hm.2)⟩
    · obtain ⟨hd, hsrc⟩ := h.rimPoint_mem q
      obtain ⟨hc, ha, -⟩ := rayPoint_half_mem (H := H) (endRay (1 - Peripheral.endOf q.1))
      exact ⟨(h.closingMap_mem_lower_iff hsrc hd).2 ha,
        (h.closingMap_mem_upper_iff hsrc).2 (.inr hc)⟩
  · rintro y ⟨hl, hu⟩
    rw [h.union_cellPair.1] at hl
    rw [h.union_cellPair.2] at hu
    obtain ⟨g, hg, rfl⟩ := hl
    obtain ⟨g', hg', he⟩ := hu
    obtain rfl := ι.injOn (h.curves_subset (.inr hg')) (h.curves_subset (.inl hg)) he
    rcases hg' with ⟨x, hx, rfl⟩ | ⟨u, rfl⟩
    · have hxs := notMem_source_of_mem_betaSet H hx
      have hxa : x ∈ H.alphaSet := (right_mem_lower_iff_of_third H
        (notMem_disc H hxs (closedBall_subset_ball (by norm_num)))).1 hg
      obtain ⟨hA, hB⟩ := curves_eq (isLoopPairAt_iff.2 hγ) (by decide) hcode
      obtain ⟨p, hp⟩ := (hcode.1.2.2.2 x).2 (.inr (by rw [hA]; exact ⟨hxa, hB.symm ▸ hx⟩))
      exact ⟨.inl ⟨p, fun e => hcode.1.2.2.1 (by
        rw [← e, hp]; exact hB.symm ▸ hx)⟩, congrArg (closingMap ι) hp⟩
    · have hd : halfCircle H u ∉ H.endChart.symm '' closedBall 0 (1 / 3) := fun h' =>
        (Nice.halfCircle_spec H u).2.2 (image_mono (closedBall_subset_ball (by norm_num)) h')
      obtain ⟨q, hq⟩ := exists_rayPoint_half ((right_mem_lower_iff_of_third H hd).1 hg)
      obtain ⟨q', rfl⟩ := endRay_endOf_bijective.2 q
      exact ⟨.inr q', congrArg (closingMap ι) hq.symm⟩

end FloerTheory.BorderedUniqueness.Extend

end
