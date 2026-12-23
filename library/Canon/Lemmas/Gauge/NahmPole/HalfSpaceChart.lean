/-
The flat half space in its standard chart, the normal coordinate last.
-/
import Canon.Lemmas.Gauge.NahmPole.ChartChange
import Canon.Lemmas.Manifold.HalfSpaceFlatMetric

/-!
# The standard chart of the half space

The closed half space `y ≥ 0` of `ℝ⁴` with the flat metric and the orientation of
`(∂₀, ∂₁, ∂₂, ∂_y)`, read in its chart by itself.

## Main results

* `KapustinWitten.HalfSpace.gram_chart`: the Gram matrix in the standard chart is `1`.
* `KapustinWitten.HalfSpace.isProductChart_chart`: it is a product chart.
-/

open Set Module
open scoped Manifold ContDiff Bundle Topology

noncomputable section

namespace KapustinWitten.HalfSpace

/-- The closed half space. -/
abbrev Half : Type := EuclideanHalfSpace 4

/-- The flat metric of the half space. -/
abbrev metric : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : Half => TangentSpace (𝓡∂ 4) x) :=
  Manifold.halfSpaceFlatMetric 4

/-- The basis `∂₀, ∂₁, ∂₂, ∂_y` of the model space. -/
def basis : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (EuclideanSpace ℝ (Fin 4)) :=
  ((Pi.basisFun ℝ (Fin 4)).map reorder.toLinearEquiv).reindex
    (finCongr finrank_euclideanSpace_fin.symm)

/-- The vectors of the basis. -/
theorem basis_apply (k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) :
    basis k = reorder (Pi.single (finCongr finrank_euclideanSpace_fin k) 1) := by
  rw [basis, Basis.reindex_apply, Basis.map_apply, Pi.basisFun_apply]
  rfl

/-- The orientation of the half space by `(∂₀, ∂₁, ∂₂, ∂_y)`. -/
def orientation : Manifold.Orientation (𝓡∂ 4) Half :=
  Manifold.Orientation.ofModel (𝓡∂ 4) basis.orientation

/-- The chart of the half space by itself. -/
def chart : OpenPartialHomeomorph Half (EuclideanHalfSpace 4) :=
  OpenPartialHomeomorph.refl Half

theorem chart_mem_maximalAtlas : chart ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Half :=
  IsManifold.subset_maximalAtlas (by simp [chart, chartedSpaceSelf_atlas])

/-- The domain of the standard chart is the closed half space. -/
theorem domain_chart : domain chart = {z : Coord | 0 ≤ z 3} := by
  ext z
  simp only [domain, chart, OpenPartialHomeomorph.extend, OpenPartialHomeomorph.refl_partialEquiv,
    PartialEquiv.refl_trans, ModelWithCorners.target_eq, mem_preimage, mem_ofPred_eq,
    range_modelWithCornersEuclideanHalfSpace, reorder_apply_zero]

/-- In the standard chart a point with `0 ≤ y` has its coordinates as coordinates. -/
theorem coe_param_chart {z : Coord} (hz : 0 ≤ z 3) :
    (𝓡∂ 4) (param chart z) = reorder z := by
  have h : reorder z ∈ range (𝓡∂ 4) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    simpa [reorder_apply_zero] using hz
  simpa [param, chart, OpenPartialHomeomorph.extend] using (𝓡∂ 4).right_inv h

/-- The coordinate frame of the standard chart. -/
theorem frame_chart {z : Coord} (hz : 0 ≤ z 3) (μ : Fin 4) :
    frame chart z μ = reorder (Pi.single μ 1) := by
  have hD : z ∈ domain chart := by rw [domain_chart]; exact hz
  have hd : MDifferentiableWithinAt 𝓘(ℝ, Coord) (𝓡∂ 4) (param chart) (domain chart) z :=
    ((contMDiffOn_param chart_mem_maximalAtlas) z hD).mdifferentiableWithinAt (by simp)
  have hw : EqOn (writtenInExtChartAt 𝓘(ℝ, Coord) (𝓡∂ 4) z (param chart)) reorder
      (domain chart) := fun w hw => by
    rw [domain_chart] at hw
    simpa [writtenInExtChartAt, chartAt_self_eq] using coe_param_chart hw
  have h : mfderivWithin 𝓘(ℝ, Coord) (𝓡∂ 4) (param chart) (domain chart) z =
      fderivWithin ℝ reorder (domain chart) z := by
    rw [hd.mfderivWithin]
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      modelWithCornersSelf_coe, range_id, preimage_id_eq, id_eq, inter_univ]
    exact fderivWithin_congr hw (hw hD)
  rw [frame, h, reorder.fderivWithin ((uniqueDiffOn_domain chart) z hD)]
  rfl

/-- The change of the order of the coordinates on a coordinate vector. -/
theorem reorder_single (μ : Fin 4) :
    reorder (Pi.single μ 1) = EuclideanSpace.single (finRotate 4 μ) (1 : ℝ) := by
  ext i
  obtain ⟨k, rfl⟩ := (finRotate 4).surjective i
  have h : reorder (Pi.single μ 1) (finRotate 4 k) = (Pi.single μ 1 : Coord) k :=
    Equiv.piCongrLeft_apply_apply (fun _ : Fin 4 => ℝ) (finRotate 4) _ k
  rw [h]
  simp [Pi.single_apply]

/-- In the standard chart the flat metric has Gram matrix `1`. -/
theorem gram_chart {z : Coord} (hz : 0 ≤ z 3) : gram metric chart z = 1 := by
  ext μ ν
  have h : gram metric chart z μ ν =
      inner ℝ (reorder (Pi.single μ 1)) (reorder (Pi.single ν (1 : ℝ))) := by
    simp only [gram, frame_chart hz]
    exact Manifold.halfSpaceFlatMetric_inner 4 _ _ _
  rw [h, reorder_single, reorder_single]
  simp [EuclideanSpace.inner_single_left, Matrix.one_apply]

/-- The standard chart is oriented. -/
theorem isOrientedChart_chart : IsOrientedChart orientation chart := by
  refine ⟨chart_mem_maximalAtlas, fun z hz => ⟨basis, fun μ => ?_, rfl⟩⟩
  rw [domain_chart] at hz
  rw [frame_chart hz]
  exact basis_apply μ

/-- The standard chart is a product chart. -/
theorem isProductChart_chart : IsProductChart metric chart := by
  refine ⟨chart_mem_maximalAtlas, fun z hz => ?_, fun z hz z' hz' _ => ?_⟩
  · rw [domain_chart] at hz
    rw [gram_chart hz]
    exact ⟨Matrix.one_apply_eq 3, fun a => Matrix.one_apply_ne (Fin.castSucc_lt_last a).ne⟩
  · rw [domain_chart] at hz hz'
    rw [gram_chart hz, gram_chart hz']

/-- The coordinates of the standard chart fill `0 ≤ y`. -/
theorem mem_domain_chart {z : Coord} : z ∈ domain chart ↔ 0 ≤ z 3 := by
  rw [domain_chart]; rfl

/-- Every point lies in the standard chart. -/
theorem mem_source_chart (x : Half) : x ∈ chart.source := trivial

/-- The normal coordinate of a point is its distinguished component. -/
theorem coords_chart_three (x : Half) : coords chart x 3 = x.1 0 := by
  rw [← reorder_apply_zero (coords chart x)]
  simp only [coords, ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- The reordering keeps the inner product. -/
theorem inner_reorder (v w : Coord) : inner ℝ (reorder v) (reorder w) = ∑ μ, v μ * w μ := by
  have h : ∀ (u : Coord) (μ : Fin 4), reorder u (finRotate 4 μ) = u μ := fun u μ =>
    Equiv.piCongrLeft_apply_apply (fun _ : Fin 4 => ℝ) (finRotate 4) u μ
  rw [PiLp.inner_apply, ← Equiv.sum_comp (finRotate 4)
    (fun i => inner ℝ (reorder v i) (reorder w i))]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [h, h]
  exact mul_comm _ _

/-- The Gram matrix of a metric in the standard chart. -/
theorem gram_chart_apply (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : Half => TangentSpace (𝓡∂ 4) x)) {z : Coord} (hz : 0 ≤ z 3) (μ ν : Fin 4) :
    gram g chart z μ ν =
      g.inner (param chart z) (reorder (Pi.single μ 1)) (reorder (Pi.single ν 1)) := by
  simp only [gram, frame_chart hz]

/-- The coefficients of the divergence of the flat metric vanish. -/
theorem divCoeff_chart {z : Coord} (hz : 0 ≤ z 3) :
    divCoeff (gram metric chart) (domain chart) z = 0 := by
  funext ν
  simp only [divCoeff, Pi.zero_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun μ _ => ?_)
  rw [fderivWithin_congr (f := fun _ => Real.sqrt (1 : Matrix (Fin 4) (Fin 4) ℝ).det *
      (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ μ ν)
      (fun w hw => by rw [gram_chart (mem_domain_chart.1 hw)]) (by rw [gram_chart hz])]
  simp

/-- A boundary point has normal coordinate `0`. -/
theorem coords_three_of_mem_boundary {x : Half} (hx : x ∈ (𝓡∂ 4).boundary Half) :
    coords chart x 3 = 0 := by
  refine le_antisymm (le_of_not_gt fun h => ?_)
    (nonneg_of_mem_domain (coords_mem_domain (mem_source_chart x)))
  have := (param_mem_interior_iff chart_mem_maximalAtlas
    (coords_mem_domain (mem_source_chart x))).2 h
  rw [param_coords (mem_source_chart x), ← ModelWithCorners.compl_boundary] at this
  exact this hx

/-- The point of coordinates `0` lies on the boundary. -/
theorem param_zero_mem_boundary : param chart 0 ∈ (𝓡∂ 4).boundary Half := by
  rw [← ModelWithCorners.compl_interior]
  intro h
  exact lt_irrefl (0 : ℝ)
    ((param_mem_interior_iff chart_mem_maximalAtlas (mem_domain_chart.2 le_rfl)).1 h)

end KapustinWitten.HalfSpace

end
