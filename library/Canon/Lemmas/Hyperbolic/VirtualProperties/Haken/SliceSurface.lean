/-
Surfaces in the interior of a 3-manifold that are flattened by charts.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Flattened surfaces in the interior of a 3-manifold

A subset of a smooth 3-manifold with boundary which some chart at each of its points, taking it to
an interior point of the half-space, carries to the plane of vanishing third coordinate is a
smooth surface: the first two coordinates of the flattening charts are a smooth atlas for which
the inclusion is a smooth embedding.

## Main results

* `Manifold.exists_isSmoothEmbedding_subtype_val_of_slice`: the surface and its embedding.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane times the line as space, the line last. -/
private def planeTimesLine : (E2 × ℝ) ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => !₂[q.1 0, q.1 1, q.2]
      invFun := fun w => (!₂[w 0, w 1], w 2)
      left_inv := fun q => by
        refine Prod.ext (PiLp.ext fun i => ?_) (by simp)
        fin_cases i <;> simp
      right_inv := fun w => by ext i; fin_cases i <;> simp
      map_add' := fun q q' => by ext i; fin_cases i <;> simp
      map_smul' := fun c q => by ext i; fin_cases i <;> simp }

/-- The plane of vanishing third coordinate. -/
private def planeIn : E2 →L[ℝ] E3 :=
  (planeTimesLine : (E2 × ℝ) →L[ℝ] E3).comp (ContinuousLinearMap.inl ℝ E2 ℝ)

/-- The first two coordinates. -/
private def planeOut : E3 →L[ℝ] E2 :=
  (ContinuousLinearMap.fst ℝ E2 ℝ).comp (planeTimesLine.symm : E3 →L[ℝ] E2 × ℝ)

private lemma planeIn_apply_zero (u : E2) : planeIn u 0 = u 0 := by
  show !₂[u 0, u 1, (0 : ℝ)] 0 = u 0
  simp

private lemma planeIn_apply_two (u : E2) : planeIn u 2 = 0 := by
  show !₂[u 0, u 1, (0 : ℝ)] 2 = 0
  simp

private lemma planeOut_apply_zero (q : E3) : planeOut q 0 = q 0 := by
  show !₂[q 0, q 1] 0 = q 0
  simp

private lemma planeOut_planeIn (u : E2) : planeOut (planeIn u) = u := by
  show (planeTimesLine.symm (planeTimesLine (u, 0))).1 = u
  rw [ContinuousLinearEquiv.symm_apply_apply]

private lemma planeIn_planeOut {q : E3} (hq : q 2 = 0) : planeIn (planeOut q) = q := by
  show planeTimesLine ((planeTimesLine.symm q).1, 0) = q
  conv_rhs => rw [← planeTimesLine.apply_symm_apply q]
  congr 1
  exact Prod.ext rfl hq.symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}

/-- A chart of the manifold flattening the set near one of its points, away from the boundary. -/
private structure SliceChart (S : Set M) (x : S) where
  toChart : OpenPartialHomeomorph M (EuclideanHalfSpace 3)
  mem_atlas : toChart ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M
  mem_source : (x : M) ∈ toChart.source
  pos : 0 < (toChart x).val 0
  mem_iff : ∀ y ∈ toChart.source, y ∈ S ↔ (toChart y).val 2 = 0

namespace SliceChart

variable {x : S} (d : SliceChart S x)

/-- The point of the half-space over a point of the plane. -/
private def lift (u : E2) : EuclideanHalfSpace 3 := (𝓡∂ 3).symm (planeIn u)

private lemma val_lift {u : E2} (hu : 0 ≤ u 0) : (lift u).val = planeIn u :=
  (𝓡∂ 3).right_inv (by
    rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ planeIn u 0
    rwa [planeIn_apply_zero])

private lemma continuous_lift : Continuous lift :=
  (𝓡∂ 3).continuous_symm.comp planeIn.continuous

private lemma lift_planeOut {y : M} (hy : y ∈ d.toChart.source) (hyS : y ∈ S) :
    lift (planeOut (d.toChart y).val) = d.toChart y := by
  rw [lift, planeIn_planeOut ((d.mem_iff y hy).1 hyS)]
  exact (𝓡∂ 3).left_inv _

private lemma symm_lift_mem {u : E2} (hu : 0 < u 0) (ht : lift u ∈ d.toChart.target) :
    d.toChart.symm (lift u) ∈ S := by
  rw [d.mem_iff _ (d.toChart.map_target ht), d.toChart.right_inv ht, val_lift hu.le,
    planeIn_apply_two]

open Classical in
/-- The inverse of the surface chart. -/
private def chartInv (u : E2) : S :=
  if h : 0 < u 0 ∧ lift u ∈ d.toChart.target then
    ⟨d.toChart.symm (lift u), d.symm_lift_mem h.1 h.2⟩ else x

private lemma chartInv_val {u : E2} (h : 0 < u 0 ∧ lift u ∈ d.toChart.target) :
    (d.chartInv u : M) = d.toChart.symm (lift u) := by
  rw [chartInv, dif_pos h]

/-- The chart of the surface: the first two coordinates of the flattening chart. -/
private def chart : OpenPartialHomeomorph S E2 where
  toFun y := planeOut (d.toChart y).val
  invFun := d.chartInv
  source := {y | (y : M) ∈ d.toChart.source ∧ 0 < (d.toChart y).val 0}
  target := {u | 0 < u 0 ∧ lift u ∈ d.toChart.target}
  map_source' y hy := by
    refine ⟨by rw [planeOut_apply_zero]; exact hy.2, ?_⟩
    rw [d.lift_planeOut hy.1 y.2]
    exact d.toChart.map_source hy.1
  map_target' u hu := by
    show (d.chartInv u : M) ∈ d.toChart.source ∧ 0 < (d.toChart (d.chartInv u : M)).val 0
    rw [d.chartInv_val hu, d.toChart.right_inv hu.2, val_lift hu.1.le, planeIn_apply_zero]
    exact ⟨d.toChart.map_target hu.2, hu.1⟩
  left_inv' y hy := by
    refine Subtype.ext ?_
    rw [d.chartInv_val ⟨by rw [planeOut_apply_zero]; exact hy.2,
      by rw [d.lift_planeOut hy.1 y.2]; exact d.toChart.map_source hy.1⟩,
      d.lift_planeOut hy.1 y.2, d.toChart.left_inv hy.1]
  right_inv' u hu := by
    show planeOut (d.toChart (d.chartInv u : M)).val = u
    rw [d.chartInv_val hu, d.toChart.right_inv hu.2, val_lift hu.1.le, planeOut_planeIn]
  open_source := by
    have h : IsOpen (d.toChart.source ∩ d.toChart ⁻¹' {q | 0 < q.val 0}) :=
      d.toChart.continuousOn.isOpen_inter_preimage d.toChart.open_source
        (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val))
    exact h.preimage continuous_subtype_val
  open_target := (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    (d.toChart.open_target.preimage continuous_lift)
  continuousOn_toFun := planeOut.continuous.comp_continuousOn
    (continuous_subtype_val.comp_continuousOn
      (d.toChart.continuousOn.comp continuous_subtype_val.continuousOn fun y hy => hy.1))
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (d.toChart.continuousOn_symm.comp continuous_lift.continuousOn fun u hu => hu.2).congr
      fun u hu => d.chartInv_val hu

/-- The inverse of the chart, into the manifold, is smooth. -/
private lemma contMDiffOn_val_chart_symm :
    ContMDiffOn (𝓡 2) (𝓡∂ 3) ∞ (fun u => (d.chartInv u : M)) d.chart.target := by
  have h : ContMDiffOn (𝓡 2) (𝓡∂ 3) ∞ lift d.chart.target :=
    (𝓡∂ 3).contMDiffOn_symm.comp planeIn.contMDiff.contMDiffOn fun u hu => by
      rw [mem_preimage, range_modelWithCornersEuclideanHalfSpace]
      show 0 ≤ planeIn u 0
      rw [planeIn_apply_zero]
      exact hu.1.le
  exact ((contMDiffOn_symm_of_mem_maximalAtlas d.mem_atlas).comp h fun u hu => hu.2).congr
    fun u hu => d.chartInv_val hu

end SliceChart

/-- **A flattened surface is smoothly embedded.**  A subset of a 3-manifold which, around each of
its points, a chart taking the point to an interior point of the half-space carries to the plane
of vanishing third coordinate has a smooth structure for which its inclusion is a smooth
embedding. -/
theorem exists_isSmoothEmbedding_subtype_val_of_slice
    (h : ∀ x ∈ S, ∃ e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M, x ∈ e.source ∧ 0 < (e x).val 0 ∧
      ∀ y ∈ e.source, y ∈ S ↔ (e y).val 2 = 0) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S) (_ : IsManifold (𝓡 2) ∞ S),
      IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (Subtype.val : S → M) := by
  choose e he hx hpos hiff using fun x : S => h x x.2
  let D : ∀ x : S, SliceChart S x := fun x => ⟨e x, he x, hx x, hpos x, hiff x⟩
  let cs : ChartedSpace E2 S :=
    { atlas := range fun x => (D x).chart
      chartAt := fun x => (D x).chart
      mem_chart_source := fun x => ⟨hx x, hpos x⟩
      chart_mem_atlas := fun x => mem_range_self x }
  have hm : IsManifold (𝓡 2) ∞ S := by
    refine isManifold_of_contDiffOn (𝓡 2) ∞ S ?_
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, preimage_id, range_id, inter_univ]
    refine contMDiffOn_iff_contDiffOn.1 ?_
    refine (planeOut.contMDiff.comp_contMDiffOn ((𝓡∂ 3).contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas (D b).mem_atlas).comp
        ((D a).contMDiffOn_val_chart_symm.mono inter_subset_left) fun u hu => hu.2.1))).congr
      fun u hu => rfl
  refine ⟨cs, hm, ?_, IsEmbedding.subtypeVal⟩
  suffices hc : IsImmersionOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ (Subtype.val : S → M) from
    hc.isImmersion
  intro x
  refine IsImmersionAtOfComplement.mk_of_charts planeTimesLine (D x).chart (D x).toChart
    ⟨hx x, hpos x⟩ (hx x) (IsManifold.subset_maximalAtlas (mem_range_self x)) (he x)
    (fun y hy => hy.1) fun u hu => ?_
  have hu' : u ∈ (D x).chart.target := by simpa using hu
  show ((D x).toChart ((D x).chartInv u : M)).val = planeTimesLine (u, 0)
  rw [(D x).chartInv_val hu', (D x).toChart.right_inv hu'.2, SliceChart.val_lift hu'.1.le]
  rfl

end Manifold

end
