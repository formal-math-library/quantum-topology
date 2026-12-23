/-
Riemann surfaces as Riemann surfaces with empty boundary.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.SkeinCount.DiscModel

/-!
# Riemann surfaces as Riemann surfaces with empty boundary

The charts of a Riemann surface, moved into the open upper half-plane, make it a Riemann surface
with boundary whose boundary is empty.

## Main definition

* `SkeinCount.Unbordered S`: the Riemann surface `S` with charts in the half-plane.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

open EuclideanHalfSpace BorderedRiemannSurface
open SkeinsOnBranes.Disc (planeEquiv planeEquiv_apply)

/-- The open upper half-plane, as a part of the model half-plane. -/
def upperHalfPlane : OpenPartialHomeomorph ℂ (EuclideanHalfSpace 2) where
  toFun := ofComplex
  invFun := toComplex
  source := {z | 0 < z.im}
  target := {v | 0 < v.val 0}
  map_source' z (hz : 0 < z.im) := hz.trans_eq (ofComplex_val hz.le).1.symm
  map_target' _ hv := hv
  left_inv' z (hz : 0 < z.im) := toComplex_ofComplex hz.le
  right_inv' v _ := ofComplex_toComplex v
  open_source := isOpen_lt continuous_const Complex.continuous_im
  open_target := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  continuousOn_toFun := continuous_ofComplex.continuousOn
  continuousOn_invFun := by
    have h : toComplex = fun v => planeEquiv ((𝓡∂ 2) v) := funext fun v => by
      rw [planeEquiv_apply, Canon.Models.CayleyDisc.planeCoord_apply]
      rfl
    rw [h]
    exact (planeEquiv.continuous.comp (𝓡∂ 2).continuous).continuousOn

/-- The Riemann surface `S`, with charts in the half-plane. -/
def Unbordered (S : Type*) : Type _ := S

namespace Unbordered

variable {S : Type*} [TopologicalSpace S]

instance : TopologicalSpace (Unbordered S) := inferInstanceAs (TopologicalSpace S)

instance [CompactSpace S] : CompactSpace (Unbordered S) := inferInstanceAs (CompactSpace S)

instance [ConnectedSpace S] : ConnectedSpace (Unbordered S) := inferInstanceAs (ConnectedSpace S)

variable [ChartedSpace ℂ S]

/-- The chart of `S` about `x`, moved so that `x` goes to `i`. -/
def chart (x : S) : OpenPartialHomeomorph S (EuclideanHalfSpace 2) :=
  ((chartAt ℂ x).trans (Homeomorph.addRight
    (Complex.I - chartAt ℂ x x)).toOpenPartialHomeomorph).trans upperHalfPlane

instance : ChartedSpace (EuclideanHalfSpace 2) (Unbordered S) where
  atlas := range (chart (S := S))
  chartAt := chart (S := S)
  mem_chart_source (x : S) := by
    refine ⟨⟨mem_chart_source ℂ x, trivial⟩, ?_⟩
    show 0 < (chartAt ℂ x x + (Complex.I - chartAt ℂ x x)).im
    simp
  chart_mem_atlas := mem_range_self

/-- The change of the charts about `x` and `y`, in the complex coordinate. -/
def change (x y : S) (z : ℂ) : ℂ :=
  chartAt ℂ y ((chartAt ℂ x).symm (z + -(Complex.I - chartAt ℂ x x))) +
    (Complex.I - chartAt ℂ y y)

/-- The changes of charts preserve the open half-plane and are holomorphic. -/
theorem change_spec [RiemannSurface S] {x y : S} {v : EuclideanHalfSpace 2}
    (hv : v ∈ ((chart x).symm ≫ₕ chart y).source) :
    0 < v.val 0 ∧ ContDiffAt ℂ ω (change x y) (toComplex v) ∧
      0 < (change x y (toComplex v)).im := by
  obtain ⟨⟨hv0, -, hx⟩, ⟨hy, -⟩, hi⟩ := hv
  have hy : (chartAt ℂ x).symm (toComplex v + -(Complex.I - chartAt ℂ x x)) ∈
    (chartAt ℂ y).source := hy
  have h1 : ContDiffAt ℂ ω (chartAt ℂ y ∘ (chartAt ℂ x).symm)
      (toComplex v + -(Complex.I - chartAt ℂ x x)) :=
    ((contMDiffOn_chart.contMDiffAt ((chartAt ℂ y).open_source.mem_nhds hy)).comp _
      (contMDiffOn_chart_symm.contMDiffAt ((chartAt ℂ x).open_target.mem_nhds hx))).contDiffAt
  exact ⟨hv0, (h1.comp (toComplex v) (contDiffAt_id.add contDiffAt_const)).add contDiffAt_const, hi⟩

/-- The coordinate of a point in a moved chart. -/
theorem toComplex_chart_symm {x y : S} {z : ℂ} (hz : 0 ≤ z.im) (hc : 0 ≤ (change x y z).im) :
    toComplex (chart y ((chart x).symm (ofComplex z))) = change x y z := by
  have h : (chart x).symm (ofComplex z) =
      (chartAt ℂ x).symm (z + -(Complex.I - chartAt ℂ x x)) := by
    show (chartAt ℂ x).symm (toComplex (ofComplex z) + _) = _
    rw [toComplex_ofComplex hz]
    rfl
  rw [h]
  exact toComplex_ofComplex hc

instance [RiemannSurface S] : IsManifold (𝓡∂ 2) ∞ (Unbordered S) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ v ⟨hv, hvr⟩
  have hv : (𝓡∂ 2).symm v ∈ ((chart (S := S) x).symm ≫ₕ chart (S := S) y).source := hv
  obtain ⟨-, h1, h2⟩ := change_spec hv
  have e (w : EuclideanHalfSpace 2) : planeEquiv ((𝓡∂ 2) w) = toComplex w := by
    rw [planeEquiv_apply, Canon.Models.CayleyDisc.planeCoord_apply]
    rfl
  have ev : toComplex ((𝓡∂ 2).symm v) = planeEquiv v := by rw [← e, (𝓡∂ 2).right_inv hvr]
  rw [ev] at h1 h2
  have h3 : ContDiffAt ℝ ∞ (planeEquiv.symm ∘ change (S := S) x y ∘ planeEquiv) v :=
    planeEquiv.symm.contDiff.contDiffAt.comp v
      (((h1.restrict_scalars ℝ).of_le (by simp)).comp v planeEquiv.contDiff.contDiffAt)
  refine h3.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ ⟨hv, hvr⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((Complex.continuous_im.continuousAt.comp
    (h1.continuousAt.comp planeEquiv.continuous.continuousAt)).eventually (lt_mem_nhds h2))]
    with w hw hw'
  have h4 : toComplex ((𝓡∂ 2).symm w) = planeEquiv w := by rw [← e, (𝓡∂ 2).right_inv hw.2]
  have h5 : 0 ≤ (planeEquiv w).im := h4 ▸ ((𝓡∂ 2).symm w).2
  have h6 := toComplex_chart_symm (S := S) h5 (le_of_lt hw')
  rw [← h4, ofComplex_toComplex, h4] at h6
  exact planeEquiv.injective ((e _).trans (h6.trans (planeEquiv.apply_symm_apply _).symm))

instance [RiemannSurface S] : BorderedRiemannSurface (Unbordered S) where
  toT2Space := inferInstanceAs (T2Space S)
  isHolomorphicInside := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    refine isHolomorphicInside_of_eventuallyEq fun z hz hs => ?_
    have hs : ofComplex z ∈ ((chart (S := S) x).symm ≫ₕ chart (S := S) y).source := hs
    obtain ⟨-, h1, h2⟩ := change_spec hs
    rw [toComplex_ofComplex hz.le] at h1 h2
    refine ⟨change x y, h1.differentiableAt (by simp), ?_⟩
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz),
      (Complex.continuous_im.continuousAt.comp h1.continuousAt).eventually (lt_mem_nhds h2)]
      with u hu hu'
    exact toComplex_chart_symm (S := S) hu.le hu'.le

/-- The boundary is empty. -/
theorem boundary_eq_empty : (𝓡∂ 2).boundary (Unbordered S) = ∅ := by
  refine eq_empty_of_forall_notMem fun (x : S) hx => ?_
  have hi : (chartAt ℂ x x + (Complex.I - chartAt ℂ x x)).im = 1 := by simp
  have h1 : (chart x x).val 0 = 1 := (ofComplex_val (hi ▸ zero_le_one)).1.trans hi
  have h2 := ((𝓡∂ 2).isBoundaryPoint_iff.1 hx)
  rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h2
  exact zero_ne_one ((show 0 = (chart x x).val 0 from h2).trans h1)

end Unbordered

end SkeinCount
