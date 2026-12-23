import Canon.Lemmas.FloerAnalysis.HAT.CodeOrientation
import Canon.Lemmas.FloerAnalysis.NICE.ModelEmbedded
import Canon.Lemmas.Links2.Domains.OrientedCharts

/-!
# Domains of two families of curves

The proofs give a domain of two crossing families of curves by its coefficients, a function on the
surface that is constant on the regions, and read its corners off in a frame at each crossing.  The
official notions are the two-chains and their end points.

## Main results

* `Published2.Links.Domains.isRegionConstant_iff`: the functions that are constant on the regions
  give the official two-chains.
* `Published2.Links.Domains.hasDefect_iff`,
  `Published2.Links.Domains.hasDefect_iff_hasEndpoints`: they have the same corners.
-/

open Set Filter Topology Metric
open FloerAnalysis FloerAnalysis.CornerChart FloerAnalysis.Cells

namespace Published2.Links.Domains

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (P : CurvePair S d)

/-- A function is constant on the regions of two families of curves exactly when it gives an
official two-chain of the surface cut along all curves.  The official one has the value zero on the
curves, where the values of the function do not matter. -/
theorem isRegionConstant_iff (f : S → ℤ) : P.IsRegionConstant f ↔
    Published2.Domains.IsTwoChain (P.union false ∪ P.union true)
      ((P.union false ∪ P.union true)ᶜ.indicator f) := by
  have h : P.off = (P.union false ∪ P.union true)ᶜ := by
    ext x
    simp [P.mem_off_iff]
  rw [CurvePair.IsRegionConstant, h, Published2.Domains.isTwoChain_indicator_iff]
  unfold CurvePair.regionOf
  rw [h]
  rfl

variable [RiemannSurface S]

/-- The chart of a frame keeps the orientation. -/
theorem exists_hasFDerivAt_frame (p : P.Crossing) : ∃ L : ℂ →L[ℝ] ℂ,
    HasFDerivAt (fun z => chartAt ℂ (p : S) ((onUniv (P.frame p).chart).symm z : S)) L 0 ∧
      0 < L.det := by
  set F := P.frame p
  set φ := chartAt ℂ (p : S)
  have h0 : (0 : ℂ) ∈ F.chart.target := by simp [F.target_eq]
  have hp : (p : S) ∈ F.chart.source := mem_of_eq_of_mem F.symm_zero.symm (F.chart.map_target h0)
  obtain ⟨L, hL, hpos⟩ := F.isPositive p hp
  rw [FloerAnalysis.CodeOrientation.area_eq_det] at hpos
  set E := L.toContinuousLinearEquivOfDetNeZero hpos.ne'
  have hc : ContinuousAt F.chart.symm 0 := F.chart.continuousAt_symm h0
  have hs : F.chart.symm 0 ∈ φ.source := mem_of_eq_of_mem F.symm_zero (mem_chart_source ℂ _)
  refine ⟨(E.symm : ℂ →L[ℝ] ℂ), HasFDerivAt.of_local_left_inverse (f := F.chart ∘ φ.symm)
    ((φ.continuousAt hs).comp hc) ?_ ?_, ?_⟩
  · have : φ (F.chart.symm 0) = φ p := congrArg φ F.symm_zero
    exact (this ▸ hL).congr_fderiv (by ext; simp [E])
  · filter_upwards [F.chart.open_target.mem_nhds h0,
      hc.preimage_mem_nhds (φ.open_source.mem_nhds hs)] with z hz hz'
    exact (congrArg F.chart (φ.left_inv hz')).trans (F.chart.right_inv hz)
  · show 0 < LinearMap.det (E.toLinearEquiv.symm : ℂ →ₗ[ℝ] ℂ)
    rw [LinearEquiv.det_coe_symm]
    exact inv_pos.2 hpos

open Classical SymmetricProductSpace in
/-- A function that is constant on the regions has the corners of a domain from `x` to `y` exactly
when the end points of this two-chain on the first family are `y - x` at the crossings.  The points
of `x` and `y` off the crossings, which a generator does not have, have to be the same. -/
theorem hasDefect_iff {f : S → ℤ} (hf : P.IsRegionConstant f) (x y : SymmetricProductSpace S d) :
    (P.HasDefect x y f ∧ ∀ p ∉ P.crossings, (points y).count p = (points x).count p) ↔
      Published2.Domains.HasEndpoints (P.union false) (P.union true) f fun p =>
        (points y).count p - (points x).count p := by
  have hex := fun p (hp : p ∈ P.union false ∩ P.union true) =>
    And.intro (P.isCrossingChart_frame ⟨p, hp⟩) (exists_hasFDerivAt_frame P ⟨p, hp⟩)
  constructor
  · rintro ⟨h, hoff⟩
    exact ⟨fun p hp => by simp [hoff p hp], fun p hp =>
      ⟨_, (hex p hp).1, (hex p hp).2, (h ⟨p, hp⟩).symm⟩⟩
  · rw [Published2.Domains.hasEndpoints_iff_forall
      (Published2.Domains.isTwoChain_indicator_iff.1 ((isRegionConstant_iff P f).1 hf))
      fun p hp => ⟨_, hex p hp⟩]
    rintro ⟨hoff, h⟩
    exact ⟨fun p => (h p p.2 _ (hex p p.2).1 (hex p p.2).2).symm, fun p hp => by
      have := hoff p hp
      omega⟩

open Classical SymmetricProductSpace in
/-- For tuples of crossings the corners are the official end points. -/
theorem hasDefect_iff_hasEndpoints {f : S → ℤ} (hf : P.IsRegionConstant f)
    {x y : SymmetricProductSpace S d} (hx : ∀ p ∈ points x, p ∈ P.crossings)
    (hy : ∀ p ∈ points y, p ∈ P.crossings) :
    P.HasDefect x y f ↔ Published2.Domains.HasEndpoints (P.union false) (P.union true) f fun p =>
      (points y).count p - (points x).count p := by
  refine Iff.trans ⟨fun h => ⟨h, fun p hp => ?_⟩, And.left⟩ (hasDefect_iff P hf x y)
  rw [Multiset.count_eq_zero_of_notMem (mt (hy p) hp),
    Multiset.count_eq_zero_of_notMem (mt (hx p) hp)]

end Published2.Links.Domains
