/-
A manifold over the ball from positively oriented parametrisations.
-/
import Canon.Lemmas.GordonLitherland.Setup
import Canon.Lemmas.Manifold.DomainChart
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Manifold.BranchedDoubleCoverBall
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Manifolds over the ball

Let `K` be a subset of `ℝ⁴ × W` parametrised near each point by a piece of the half-space, in such
a way that the Jacobian of the projection to `ℝ⁴` is nowhere negative, and positive on a dense set.
Then `K` is a smooth manifold with boundary, and these parametrisations orient it: changes of
parameters have positive Jacobian.  The orientation is the lift of that of `ℝ⁴` wherever the
projection is a local diffeomorphism.

## Main definitions

* `Knot.GordonLitherland.Atlas.projDet`, `Knot.GordonLitherland.Atlas.IsPositive`.
* `Knot.GordonLitherland.Atlas.chartedSpace`, `Knot.GordonLitherland.Atlas.orientation`.

## Main results

* `Knot.GordonLitherland.Atlas.isManifold`, `Knot.GordonLitherland.Atlas.contMDiff_proj`,
  `Knot.GordonLitherland.Atlas.preservesAt_proj`,
  `Knot.GordonLitherland.Atlas.isBoundaryPoint_iff`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold Metric Module

noncomputable section

namespace Knot.GordonLitherland.Atlas

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {K : Set (E4 × W)}

/-- The range of the model of the half-space. -/
theorem mem_range_iff {z : E4} : z ∈ range (𝓡∂ 4) ↔ 0 ≤ z 0 := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  rfl

/-- The Jacobian of the projection to four-space in a parametrisation. -/
def projDet (c : DomainChart (𝓡∂ 4) K) (z : E4) : ℝ :=
  (fderiv ℝ (Prod.fst ∘ c.param) z).det

/-- A **positive parametrisation**: the Jacobian of the projection is nowhere negative and is
positive off `B` and at interior points near every point, and the boundary lies over the
sphere. -/
structure IsPositive (B : Set E4) (c : DomainChart (𝓡∂ 4) K) : Prop where
  /-- The Jacobian is nowhere negative. -/
  nonneg : ∀ z ∈ c.domain, 0 ≤ z 0 → 0 ≤ projDet c z
  /-- The Jacobian is positive off `B`. -/
  pos : ∀ z ∈ c.domain, 0 ≤ z 0 → (c.param z).1 ∉ B → 0 < projDet c z
  /-- The interior points with positive Jacobian are dense. -/
  dense : ∀ z ∈ c.domain, 0 ≤ z 0 → z ∈ closure {w | w ∈ c.domain ∧ 0 < w 0 ∧ 0 < projDet c w}
  /-- The boundary is over the sphere. -/
  eq_zero_iff : ∀ z ∈ c.domain, 0 ≤ z 0 → (z 0 = 0 ↔ ‖(c.param z).1‖ = 1)

/-- The change of parameters. -/
def change (c c' : DomainChart (𝓡∂ 4) K) : E4 → E4 := c'.coord ∘ c.param

/-- The domain of a change of parameters. -/
def common (c c' : DomainChart (𝓡∂ 4) K) : Set E4 := c.domain ∩ c.param ⁻¹' c'.source

/-- The domain of a change of parameters is open. -/
theorem isOpen_common (c c' : DomainChart (𝓡∂ 4) K) : IsOpen (common c c') :=
  c.contDiffOn_param.continuousOn.isOpen_inter_preimage c.isOpen_domain c'.isOpen_source

/-- A change of parameters is smooth. -/
theorem contDiffOn_change (c c' : DomainChart (𝓡∂ 4) K) :
    ContDiffOn ℝ ∞ (change c c') (common c c') :=
  c'.contDiffOn_coord.comp (c.contDiffOn_param.mono inter_subset_left) fun _ hz => hz.2

/-- A change of parameters has a derivative. -/
theorem hasFDerivAt_change (c c' : DomainChart (𝓡∂ 4) K) {z : E4} (hz : z ∈ common c c') :
    HasFDerivAt (change c c') (fderiv ℝ (change c c') z) z :=
  (((contDiffOn_change c c').differentiableOn (by simp)).differentiableAt
    ((isOpen_common c c').mem_nhds hz)).hasFDerivAt

/-- A change of parameters and the one back. -/
theorem change_spec (c c' : DomainChart (𝓡∂ 4) K) {z : E4} (hz : z ∈ common c c') (h0 : 0 ≤ z 0) :
    change c c' z ∈ common c' c ∧ 0 ≤ change c c' z 0 ∧
      c'.param (change c c' z) = c.param z ∧ change c' c (change c c' z) = z := by
  obtain ⟨hK, hs⟩ := c.param_mem z ⟨hz.1, mem_range_iff.2 h0⟩
  obtain ⟨h1, h2⟩ := c'.coord_mem _ ⟨hK, hz.2⟩
  have h3 : c'.param (c'.coord (c.param z)) = c.param z := c'.param_coord _ ⟨hK, hz.2⟩
  refine ⟨⟨h1, ?_⟩, mem_range_iff.1 h2, h3, ?_⟩
  · show c'.param (c'.coord (c.param z)) ∈ c.source
    rwa [h3]
  · show c.coord (c'.param (c'.coord (c.param z))) = z
    rw [h3]
    exact c.coord_param z ⟨hz.1, mem_range_iff.2 h0⟩

/-- **Changes of positive parameters are positive.** -/
theorem det_change_pos {B : Set E4} {c c' : DomainChart (𝓡∂ 4) K} (hc : IsPositive B c)
    (hc' : IsPositive B c')
    {z : E4} (hz : z ∈ common c c') (h0 : 0 ≤ z 0) : 0 < (fderiv ℝ (change c c') z).det := by
  have hd : ∀ (d : DomainChart (𝓡∂ 4) K) (w : E4), w ∈ d.domain →
      HasFDerivAt (Prod.fst ∘ d.param) (fderiv ℝ (Prod.fst ∘ d.param) w) w := fun d w hw =>
    ((differentiableAt_fst.comp w ((d.contDiffOn_param.differentiableOn (by simp)).differentiableAt
      (d.isOpen_domain.mem_nhds hw)))).hasFDerivAt
  have hnonneg : ∀ w ∈ common c c' ∩ {w | 0 < w 0 ∧ 0 < projDet c w},
      0 ≤ (fderiv ℝ (change c c') w).det := fun w hw => by
    obtain ⟨hw1, hw0, hwJ⟩ := hw
    obtain ⟨h1, h2, -, -⟩ := change_spec c c' hw1 hw0.le
    have hev : Prod.fst ∘ c.param =ᶠ[𝓝 w] (Prod.fst ∘ c'.param) ∘ change c c' := by
      filter_upwards [(isOpen_common c c').mem_nhds hw1,
        (EuclideanSpace.proj (0 : Fin 4)).continuous.continuousAt.eventually
          (lt_mem_nhds hw0)] with v hv hv0
      show (c.param v).1 = (c'.param (change c c' v)).1
      rw [(change_spec c c' hv (le_of_lt hv0)).2.2.1]
    have he : projDet c w = projDet c' (change c c' w) * (fderiv ℝ (change c c') w).det := by
      rw [projDet, hev.fderiv_eq,
        ((hd c' _ h1.1).comp w (hasFDerivAt_change c c' hw1)).fderiv]
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
        projDet]
    have := hc'.nonneg _ h1.1 h2
    nlinarith
  have hge : 0 ≤ (fderiv ℝ (change c c') z).det := by
    have hcl : z ∈ closure (common c c' ∩ {w | 0 < w 0 ∧ 0 < projDet c w}) := by
      rw [mem_closure_iff_nhds]
      intro U hU
      obtain ⟨w, hw, hw1, hw2⟩ := mem_closure_iff_nhds.1 (hc.dense z hz.1 h0) _
        (inter_mem hU ((isOpen_common c c').mem_nhds hz))
      exact ⟨w, hw.1, hw.2, hw2⟩
    have hcont : ContinuousWithinAt (fun w => (fderiv ℝ (change c c') w).det)
        (common c c' ∩ {w | 0 < w 0 ∧ 0 < projDet c w}) z :=
      ((ContinuousLinearMap.continuous_det.comp_continuousOn
        ((contDiffOn_change c c').continuousOn_fderiv_of_isOpen (isOpen_common c c')
          (by simp))).continuousAt ((isOpen_common c c').mem_nhds hz)).continuousWithinAt
    exact closure_minimal (by rintro _ ⟨w, hw, rfl⟩; exact hnonneg w hw) isClosed_Ici
      (hcont.mem_closure_image hcl)
  refine lt_of_le_of_ne hge fun he => ?_
  obtain ⟨h1, -, -, -⟩ := change_spec c c' hz h0
  have hcomp := (hasFDerivAt_change c' c h1).comp z (hasFDerivAt_change c c' hz)
  have hid : HasFDerivWithinAt (change c' c ∘ change c c') (ContinuousLinearMap.id ℝ E4)
      (range (𝓡∂ 4)) z := by
    refine (hasFDerivWithinAt_id z _).congr_of_eventuallyEq ?_ (change_spec c c' hz h0).2.2.2
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_common c c').mem_nhds hz),
      self_mem_nhdsWithin] with v hv hv0
    exact (change_spec c c' hv (mem_range_iff.1 hv0)).2.2.2
  have heq := ((𝓡∂ 4).uniqueDiffOn.uniqueDiffWithinAt (mem_range_iff.2 h0)).eq
    hcomp.hasFDerivWithinAt hid
  have := congrArg ContinuousLinearMap.det heq
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    at this he
  simp [← he] at this

variable {B : Set E4}
  (h : ∀ x : K, ∃ c : DomainChart (𝓡∂ 4) K, IsPositive B c ∧ (x : E4 × W) ∈ c.source)

/-- The manifold structure given by the parametrisations, with positive preferred charts. -/
@[reducible]
def chartedSpace : ChartedSpace (EuclideanHalfSpace 4) K where
  atlas := {e | ∃ (c : DomainChart (𝓡∂ 4) K) (p : K), e = c.chart p}
  chartAt x := (h x).choose.chart x
  mem_chart_source x := (h x).choose_spec.2
  chart_mem_atlas x := ⟨(h x).choose, x, rfl⟩

/-- The atlas is smooth. -/
theorem isManifold :
    letI := chartedSpace h
    IsManifold (𝓡∂ 4) ∞ K := by
  let _ := chartedSpace h
  have hm := DomainChart.isManifold (I := 𝓡∂ 4) (K := K) fun x => (h x).imp fun _ hc => hc.2
  exact { compatible := fun {e e'} he he' => hm.compatible he he' }

/-- The parametrisation at a point. -/
def paramAt (x : K) : DomainChart (𝓡∂ 4) K := (h x).choose

/-- The parametrisation at a point is positive. -/
theorem isPositive_paramAt (x : K) : IsPositive B (paramAt h x) := (h x).choose_spec.1

/-- The parametrisation at a point is defined there. -/
theorem mem_source_paramAt (x : K) : (x : E4 × W) ∈ (paramAt h x).source := (h x).choose_spec.2

/-- The preferred extended chart reads the parameters. -/
theorem extChartAt_apply {x y : K} (hy : (y : E4 × W) ∈ (paramAt h x).source) :
    letI := chartedSpace h
    extChartAt (𝓡∂ 4) x y = (paramAt h x).coord y :=
  (paramAt h x).chart_apply x hy

/-- The inverse of the preferred extended chart. -/
theorem extChartAt_symm_apply (x : K) {z : E4} (hz : z ∈ (paramAt h x).domain) (h0 : 0 ≤ z 0) :
    letI := chartedSpace h
    (((extChartAt (𝓡∂ 4) x).symm z : K) : E4 × W) = (paramAt h x).param z :=
  (paramAt h x).chart_symm_val x ⟨hz, mem_range_iff.2 h0⟩

/-- The change of preferred coordinates is the derivative of the change of parameters. -/
theorem tangentCoordChange_eq {x x₀ y : K} (hy : (y : E4 × W) ∈ (paramAt h x).source)
    (hy₀ : (y : E4 × W) ∈ (paramAt h x₀).source) :
    letI := chartedSpace h
    haveI := isManifold h
    tangentCoordChange (𝓡∂ 4) x x₀ y =
      fderiv ℝ (change (paramAt h x) (paramAt h x₀)) ((paramAt h x).coord y) := by
  let _ := chartedSpace h
  have := isManifold h
  obtain ⟨hz, hzr⟩ := (paramAt h x).coord_mem y ⟨y.2, hy⟩
  have hp := (paramAt h x).param_coord y ⟨y.2, hy⟩
  have hzc : (paramAt h x).coord y ∈ common (paramAt h x) (paramAt h x₀) :=
    ⟨hz, by rw [mem_preimage, hp]; exact hy₀⟩
  rw [tangentCoordChange_def, extChartAt_apply h hy]
  have hev : ((extChartAt (𝓡∂ 4) x₀) ∘ (extChartAt (𝓡∂ 4) x).symm)
      =ᶠ[𝓝[range (𝓡∂ 4)] ((paramAt h x).coord y)] change (paramAt h x) (paramAt h x₀) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_common _ _).mem_nhds hzc),
      self_mem_nhdsWithin] with v hv hv0
    have e := extChartAt_symm_apply h x hv.1 (mem_range_iff.1 hv0)
    rw [Function.comp_apply, extChartAt_apply h (by rw [e]; exact hv.2)]
    exact congrArg (paramAt h x₀).coord e
  rw [hev.fderivWithin_eq (hev.eq_of_nhdsWithin hzr)]
  exact (hasFDerivAt_change _ _ hzc).hasFDerivWithinAt.fderivWithin
    ((𝓡∂ 4).uniqueDiffOn.uniqueDiffWithinAt hzr)

/-- The standard orientation of the model vector space. -/
def standard : _root_.Orientation ℝ E4 (Fin (finrank ℝ E4)) :=
  _root_.Orientation.reindex ℝ E4 (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation

/-- The orientation given by the positive parametrisations. -/
def orientation :
    letI := chartedSpace h
    haveI := isManifold h
    Manifold.Orientation (𝓡∂ 4) K :=
  letI := chartedSpace h
  haveI := isManifold h
  { toFun := fun _ => standard
    locally_const := fun x₀ => by
      filter_upwards [(paramAt h x₀).isOpen_source.preimage continuous_subtype_val |>.mem_nhds
        (mem_source_paramAt h x₀)] with x hx
      have hxs := mem_source_paramAt h x
      obtain ⟨hz, hzr⟩ := (paramAt h x).coord_mem x ⟨x.2, hxs⟩
      have hzc : (paramAt h x).coord x ∈ common (paramAt h x) (paramAt h x₀) :=
        ⟨hz, by rw [mem_preimage, (paramAt h x).param_coord x ⟨x.2, hxs⟩]; exact hx⟩
      have hpos := det_change_pos (isPositive_paramAt h x) (isPositive_paramAt h x₀) hzc
        (mem_range_iff.1 hzr)
      set A : E4 ≃ₗ[ℝ] E4 := LinearMap.equivOfDetNeZero
        (fderiv ℝ (change (paramAt h x) (paramAt h x₀)) ((paramAt h x).coord x) : E4 →ₗ[ℝ] E4)
        hpos.ne'
      have hA : (A : E4 →ₗ[ℝ] E4) =
          (fderiv ℝ (change (paramAt h x) (paramAt h x₀)) ((paramAt h x).coord x) : E4 →ₗ[ℝ] E4) :=
        LinearEquiv.coe_ofIsUnitDet _
      refine ⟨A, fun v => ?_, ?_⟩
      · rw [tangentCoordChange_eq h hxs hx]
        exact LinearMap.congr_fun hA v
      · exact (_root_.Orientation.map_eq_iff_det_pos standard A (by simp)).mpr
          (by rw [hA]; exact hpos) }

/-- The projection to four-space in the chart at a point. -/
theorem hasMFDerivAt_proj (x : K) :
    letI := chartedSpace h
    HasMFDerivAt (𝓡∂ 4) (𝓡 4) (fun m : K => (m : E4 × W).1) x
      (fderiv ℝ (Prod.fst ∘ (paramAt h x).param) ((paramAt h x).coord x)) := by
  let _ := chartedSpace h
  obtain ⟨hz, hzr⟩ := (paramAt h x).coord_mem x ⟨x.2, mem_source_paramAt h x⟩
  refine ⟨(continuous_fst.comp continuous_subtype_val).continuousAt, ?_⟩
  rw [extChartAt_apply h (mem_source_paramAt h x)]
  have hd : HasFDerivAt (Prod.fst ∘ (paramAt h x).param) _ ((paramAt h x).coord x) :=
    (differentiableAt_fst.comp _ (((paramAt h x).contDiffOn_param.differentiableOn
      (by simp)).differentiableAt ((paramAt h x).isOpen_domain.mem_nhds hz))).hasFDerivAt
  refine hd.hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds ((paramAt h x).isOpen_domain.mem_nhds hz),
      self_mem_nhdsWithin] with v hv hv0
    exact congrArg Prod.fst (extChartAt_symm_apply h x hv (mem_range_iff.1 hv0))
  · exact congrArg Prod.fst (extChartAt_symm_apply h x hz (mem_range_iff.1 hzr))

/-- The projection to four-space is smooth. -/
theorem contMDiff_proj :
    letI := chartedSpace h
    ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (fun m : K => (m : E4 × W).1) := by
  let _ := chartedSpace h
  intro x
  rw [contMDiffAt_iff]
  obtain ⟨hz, hzr⟩ := (paramAt h x).coord_mem x ⟨x.2, mem_source_paramAt h x⟩
  refine ⟨(continuous_fst.comp continuous_subtype_val).continuousAt, ?_⟩
  rw [extChartAt_apply h (mem_source_paramAt h x)]
  have h1 : ContDiffWithinAt ℝ ∞ (Prod.fst ∘ (paramAt h x).param) (range (𝓡∂ 4))
      ((paramAt h x).coord x) :=
    (contDiff_fst.contDiffAt.comp _ ((paramAt h x).contDiffOn_param.contDiffAt
      ((paramAt h x).isOpen_domain.mem_nhds hz))).contDiffWithinAt
  refine h1.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds ((paramAt h x).isOpen_domain.mem_nhds hz),
      self_mem_nhdsWithin] with v hv hv0
    exact congrArg Prod.fst (extChartAt_symm_apply h x hv (mem_range_iff.1 hv0))
  · exact congrArg Prod.fst (extChartAt_symm_apply h x hz (mem_range_iff.1 hzr))

/-- **The lifted orientation.**  Off `B` the projection carries the orientation to the standard
one. -/
theorem preservesAt_proj {x : K} (hx : (x : E4 × W).1 ∉ B) :
    letI := chartedSpace h
    haveI := isManifold h
    (orientation h).PreservesAt (Manifold.Orientation.euclidean 4)
      (fun m : K => (m : E4 × W).1) x := by
  let _ := chartedSpace h
  have := isManifold h
  obtain ⟨hz, hzr⟩ := (paramAt h x).coord_mem x ⟨x.2, mem_source_paramAt h x⟩
  exact Manifold.Orientation.preservesAt_of_det_mfderiv_pos (rfl : _ = standard) rfl
    (hasMFDerivAt_proj h x).mfderiv ((isPositive_paramAt h x).pos _ hz (mem_range_iff.1 hzr)
      (by rwa [(paramAt h x).param_coord x ⟨x.2, mem_source_paramAt h x⟩]))

/-- The boundary is the part over the sphere. -/
theorem isBoundaryPoint_iff (x : K) :
    letI := chartedSpace h
    (𝓡∂ 4).IsBoundaryPoint x ↔ ‖(x : E4 × W).1‖ = 1 := by
  let _ := chartedSpace h
  have := isManifold h
  have : IsManifold (𝓡∂ 4) 1 K := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  obtain ⟨hz, hzr⟩ := (paramAt h x).coord_mem x ⟨x.2, mem_source_paramAt h x⟩
  have he := (isPositive_paramAt h x).eq_zero_iff _ hz (mem_range_iff.1 hzr)
  rw [(paramAt h x).param_coord x ⟨x.2, mem_source_paramAt h x⟩] at he
  rw [← he, ModelWithCorners.isBoundaryPoint_iff, extChartAt_apply h (mem_source_paramAt h x),
    frontier_range_modelWithCornersEuclideanHalfSpace]
  exact eq_comm

end Knot.GordonLitherland.Atlas
