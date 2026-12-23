/-
Coordinates of a four-manifold with boundary and their changes.
-/
import Canon.Gauge.NahmPole.Chart
import Canon.Lemmas.Manifold.CodimensionZero
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Matrix.PosDef

/-!
# Charts with the normal coordinate last: smoothness and changes of coordinates

For the coordinates `KapustinWitten.coords` and `KapustinWitten.param` of a chart of the maximal
atlas of a four-manifold with boundary: the coordinate set is relatively open in `0 ≤ y`, its
points with `y > 0` are those of the interior, changes of coordinates are smooth up to `y = 0`, the
coordinate frames change by the Jacobian, and the Gram matrix of a metric is smooth.
-/

open Set Filter Module
open scoped Manifold ContDiff Bundle Topology Matrix

noncomputable section

namespace KapustinWitten

section

variable {W : Type*} [TopologicalSpace W]

/-- The normal coordinate is the distinguished coordinate of the model space. -/
theorem reorder_apply_zero (z : Coord) : reorder z 0 = z 3 :=
  Equiv.piCongrLeft_apply_apply (fun _ : Fin 4 => ℝ) (finRotate 4) z 3

/-- The normal coordinate of the point of the coordinate set is non-negative. -/
theorem nonneg_of_mem_domain {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {z : Coord}
    (hz : z ∈ domain φ) : 0 ≤ z 3 := by
  have h : reorder z ∈ range (𝓡∂ 4) := φ.extend_target_subset_range hz
  rw [range_modelWithCornersEuclideanHalfSpace] at h
  simpa [reorder_apply_zero] using h

/-- The point of given coordinates lies in the chart. -/
theorem param_mem_source {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {z : Coord}
    (hz : z ∈ domain φ) : param φ z ∈ φ.source := by
  rw [← φ.extend_source (I := 𝓡∂ 4)]
  exact (φ.extend (𝓡∂ 4)).map_target hz

/-- The coordinates of the point of given coordinates. -/
theorem coords_param {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {z : Coord}
    (hz : z ∈ domain φ) : coords φ (param φ z) = z := by
  simp only [coords, param, (φ.extend (𝓡∂ 4)).right_inv hz, ContinuousLinearEquiv.symm_apply_apply]

/-- The point with the coordinates of a point of the chart. -/
theorem param_coords {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {x : W}
    (hx : x ∈ φ.source) : param φ (coords φ x) = x := by
  simp only [coords, param, ContinuousLinearEquiv.apply_symm_apply]
  exact φ.extend_left_inv hx

/-- The coordinates of a point of the chart lie in the coordinate set. -/
theorem coords_mem_domain {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {x : W}
    (hx : x ∈ φ.source) : coords φ x ∈ domain φ := by
  simp only [coords, domain, mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
  exact (φ.extend (𝓡∂ 4)).map_source (by rwa [φ.extend_source])

/-- The coordinate set is relatively open in the half-space `0 ≤ y`. -/
theorem exists_isOpen_domain_eq (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) :
    ∃ U, IsOpen U ∧ domain φ = U ∩ {z | 0 ≤ z 3} := by
  refine ⟨reorder ⁻¹' ((𝓡∂ 4).symm ⁻¹' φ.target),
    (φ.open_target.preimage (𝓡∂ 4).continuous_symm).preimage reorder.continuous, ?_⟩
  ext z
  simp only [domain, φ.extend_target, range_modelWithCornersEuclideanHalfSpace, mem_inter_iff,
    mem_preimage, mem_ofPred_eq, reorder_apply_zero]

/-- The coordinate points with `y > 0` form an open set. -/
theorem isOpen_domain_inter_pos (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) :
    IsOpen (domain φ ∩ {z | 0 < z 3}) := by
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
  have hsub : {z : Coord | 0 < z 3} ⊆ {z | 0 ≤ z 3} := fun z hz => show 0 ≤ z 3 from le_of_lt hz
  rw [hUe, inter_assoc, inter_eq_right.2 hsub]
  exact hU.inter (isOpen_lt continuous_const (continuous_apply 3))

/-- Derivatives within the coordinate set are unique. -/
theorem uniqueDiffOn_domain (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) :
    UniqueDiffOn ℝ (domain φ) := by
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
  rw [hUe, inter_comm]
  refine UniqueDiffOn.inter ?_ hU
  have hconv : Convex ℝ {z : Coord | 0 ≤ z 3} :=
    convex_halfSpace_ge (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).isLinear 0
  refine uniqueDiffOn_convex hconv ⟨fun _ => 1, ?_⟩
  exact interior_maximal (fun z (hz : z ∈ {z : Coord | 0 < z 3}) => show 0 ≤ z 3 from le_of_lt (show 0 < z 3 from hz))
    (isOpen_lt continuous_const (continuous_apply 3)) (one_pos : (0 : ℝ) < 1)

end

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The parametrisation of a chart of the maximal atlas is smooth. -/
theorem contMDiffOn_param (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) :
    ContMDiffOn 𝓘(ℝ, Coord) (𝓡∂ 4) ∞ (param φ) (domain φ) := by
  refine ((contMDiffOn_extend_symm hφ).comp reorder.contDiff.contMDiff.contMDiffOn
    fun z hz => ?_)
  simp only [domain, mem_preimage, φ.extend_target'] at hz
  exact hz

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The coordinates of a chart of the maximal atlas are smooth. -/
theorem contMDiffOn_coords (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) :
    ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, Coord) ∞ (coords φ) φ.source :=
  reorder.symm.contDiff.contMDiff.comp_contMDiffOn (φ.contMDiffOn_extend hφ)

/-- The points with `y > 0` are the interior points. -/
theorem param_mem_interior_iff (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z : Coord}
    (hz : z ∈ domain φ) : param φ z ∈ (𝓡∂ 4).interior W ↔ 0 < z 3 := by
  set x := param φ z with hx
  have hxs : x ∈ φ.source := param_mem_source hz
  have he : φ.extend (𝓡∂ 4) x = reorder z := (φ.extend (𝓡∂ 4)).right_inv hz
  have key : φ.extend (𝓡∂ 4) x ∈ interior (φ.extend (𝓡∂ 4)).target ↔ 0 < z 3 := by
    constructor
    · intro h
      have h' := interior_mono φ.extend_target_subset_range h
      rw [interior_range_modelWithCornersEuclideanHalfSpace, he] at h'
      simpa [reorder_apply_zero] using h'
    · intro h
      refine φ.mem_interior_extend_target (y := φ x) (φ.map_source hxs) ?_
      rw [interior_range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq,
        show (𝓡∂ 4) (φ x) = reorder z from he, reorder_apply_zero]
      exact h
  rw [← key]
  change (𝓡∂ 4).IsInteriorPoint x ↔ _
  rw [ModelWithCorners.isInteriorPoint_iff]
  exact ⟨Manifold.mem_interior_extend_target_of_mem_maximalAtlas (by simp)
      (IsManifold.chart_mem_maximalAtlas x) hφ (mem_chart_source _ x) hxs,
    Manifold.mem_interior_extend_target_of_mem_maximalAtlas (by simp) hφ
      (IsManifold.chart_mem_maximalAtlas x) hxs (mem_chart_source _ x)⟩

/-- A change of coordinates keeps the sign of the normal coordinate. -/
theorem coords_param_pos_iff (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z : Coord} (hz : z ∈ domain φ)
    (hzψ : param φ z ∈ ψ.source) : 0 < coords ψ (param φ z) 3 ↔ 0 < z 3 := by
  rw [← param_mem_interior_iff hψ (coords_mem_domain hzψ), param_coords hzψ,
    param_mem_interior_iff hφ hz]

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The overlap of two charts is relatively open in the coordinate set of the first. -/
theorem overlap_mem_nhdsWithin (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z : Coord}
    (hz : z ∈ domain φ) (hzψ : param φ z ∈ ψ.source) :
    domain φ ∩ param φ ⁻¹' ψ.source ∈ 𝓝[domain φ] z :=
  inter_mem self_mem_nhdsWithin
    (((contMDiffOn_param hφ).continuousOn z hz).preimage_mem_nhdsWithin
      (ψ.open_source.mem_nhds hzψ))

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- Derivatives within an overlap are unique. -/
theorem uniqueDiffOn_overlap (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) :
    UniqueDiffOn ℝ (domain φ ∩ param φ ⁻¹' ψ.source) := by
  intro z hz
  exact (uniqueDiffWithinAt_inter' (((contMDiffOn_param hφ).continuousOn z
    hz.1).preimage_mem_nhdsWithin (ψ.open_source.mem_nhds hz.2))).2 (uniqueDiffOn_domain φ z hz.1)

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- Changes of coordinates are smooth up to the boundary. -/
theorem contDiffOn_coords_param (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) :
    ContDiffOn ℝ ∞ (coords ψ ∘ param φ) (domain φ ∩ param φ ⁻¹' ψ.source) :=
  contMDiffOn_iff_contDiffOn.1 <| (contMDiffOn_coords hψ).comp
    ((contMDiffOn_param hφ).mono inter_subset_left) fun _ hz => hz.2

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The coordinate frames of two charts differ by the Jacobian of the change of coordinates. -/
theorem frame_eq_sum (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {z : Coord} (hz : z ∈ domain φ)
    (hzψ : param φ z ∈ ψ.source) (μ : Fin 4) :
    (frame φ z μ : EuclideanSpace ℝ (Fin 4)) = ∑ ν, fderivWithin ℝ (coords ψ ∘ param φ)
        (domain φ ∩ param φ ⁻¹' ψ.source) z (Pi.single μ 1) ν •
      (frame ψ (coords ψ (param φ z)) ν : EuclideanSpace ℝ (Fin 4)) := by
  set O := domain φ ∩ param φ ⁻¹' ψ.source with hO
  set T := coords ψ ∘ param φ with hT
  have hzO : z ∈ O := ⟨hz, hzψ⟩
  have hdψ : MDifferentiableWithinAt 𝓘(ℝ, Coord) (𝓡∂ 4) (param ψ) (domain ψ) (T z) :=
    (contMDiffOn_param hψ _ (coords_mem_domain hzψ)).mdifferentiableWithinAt (by simp)
  have hdT : MDifferentiableWithinAt 𝓘(ℝ, Coord) 𝓘(ℝ, Coord) T O z :=
    ((contDiffOn_coords_param hφ hψ z hzO).differentiableWithinAt
      (by simp)).mdifferentiableWithinAt
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, Coord) O z :=
    (uniqueDiffOn_overlap hφ ψ z hzO).uniqueMDiffWithinAt
  have hcomp := mfderivWithin_comp z hdψ hdT (fun w hw => coords_mem_domain hw.2) hu
  have hcongr : mfderivWithin 𝓘(ℝ, Coord) (𝓡∂ 4) (param ψ ∘ T) O z =
      mfderivWithin 𝓘(ℝ, Coord) (𝓡∂ 4) (param φ) O z :=
    mfderivWithin_congr (fun w hw => param_coords hw.2) (param_coords hzψ)
  have hsub : mfderivWithin 𝓘(ℝ, Coord) (𝓡∂ 4) (param φ) O z =
      mfderivWithin 𝓘(ℝ, Coord) (𝓡∂ 4) (param φ) (domain φ) z :=
    mfderivWithin_subset inter_subset_left hu
      ((contMDiffOn_param hφ z hz).mdifferentiableWithinAt (by simp))
  rw [hcongr, hsub, mfderivWithin_eq_fderivWithin] at hcomp
  let L : Coord →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderivWithin 𝓘(ℝ, Coord) (𝓡∂ 4) (param ψ) (domain ψ) (T z)
  have hv : ∀ v : Coord, L v = ∑ ν, v ν • L (Pi.single ν 1) := fun v => by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul]
  exact (congrArg (fun f : Coord →L[ℝ] EuclideanSpace ℝ (Fin 4) => f (Pi.single μ 1)) hcomp).trans (hv _)

/-- The coordinate frame is a smooth section over the parametrisation. -/
theorem contMDiffOn_frame (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (μ : Fin 4) :
    ContMDiffOn 𝓘(ℝ, Coord) (𝓡∂ 4).tangent ∞
      (fun z => (⟨param φ z, frame φ z μ⟩ : TangentBundle (𝓡∂ 4) W)) (domain φ) := by
  have hs : ContMDiffOn 𝓘(ℝ, Coord) 𝓘(ℝ, Coord).tangent ∞ (fun z : Coord =>
      (Bundle.TotalSpace.mk z (Pi.single μ 1 : Coord) : TangentBundle 𝓘(ℝ, Coord) Coord))
      (domain φ) := by
    intro z hz
    refine Bundle.contMDiffWithinAt_totalSpace.2 ⟨contMDiffWithinAt_id, ?_⟩
    simp only [trivializationAt_model_space_apply]
    exact contMDiffWithinAt_const
  have h := (contMDiffOn_param hφ).contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    (uniqueDiffOn_domain φ).uniqueMDiffOn
  refine (h.comp hs fun z hz => hz).congr fun z _ => ?_
  simp only [Function.comp_apply, tangentMapWithin, frame]

/-- The Gram matrix is smooth up to the boundary. -/
theorem contDiffOn_gram (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (μ ν : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => gram g φ z μ ν) (domain φ) := by
  refine contMDiffOn_iff_contDiffOn.1 ?_
  have hg := g.contMDiff.comp_contMDiffOn (contMDiffOn_param hφ)
  have h := hg.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial W ℝ) (b := param φ)
    (contMDiffOn_frame hφ μ) (contMDiffOn_frame hφ ν)
  intro z hz
  exact (Bundle.contMDiffWithinAt_totalSpace.1 (h z hz)).2

variable (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The determinant of a field of matrices is smooth when the entries are. -/
theorem contDiffOn_det {D : Set Coord} {M : Coord → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ μ ν, ContDiffOn ℝ ∞ (fun z => M z μ ν) D) :
    ContDiffOn ℝ ∞ (fun z => (M z).det) D := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hM _ _)

/-- The Gram matrix of an oriented chart is positive definite. -/
theorem posDef_gram {o : Manifold.Orientation (𝓡∂ 4) W} (hφ : IsOrientedChart o φ) {z : Coord}
    (hz : z ∈ domain φ) : (gram g φ z).PosDef := by
  obtain ⟨b, hb, -⟩ := hφ.2 z hz
  have hsymm : (gram g φ z).IsHermitian := by
    ext μ ν
    simp [gram, g.symm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun c hc => ?_
  let f : Fin 4 → TangentSpace (𝓡∂ 4) (param φ z) := frame φ z
  have hli : LinearIndependent ℝ f := by
    have : f = ⇑b ∘ (finCongr finrank_euclideanSpace_fin).symm := by
      funext μ; simp [f, hb]
    rw [this]
    exact b.linearIndependent.comp _ (Equiv.injective _)
  have hne : ∑ μ, c μ • f μ ≠ 0 := fun h =>
    hc (funext fun μ => Fintype.linearIndependent_iff.1 hli c h μ)
  have := g.pos _ _ hne
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul] at this
  refine lt_of_lt_of_eq this ?_
  simp only [f, gram, dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- The entries of the inverse of a smooth field of invertible matrices are smooth. -/
theorem contDiffOn_inv_apply {D : Set Coord} {M : Coord → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ a b, ContDiffOn ℝ ∞ (fun z => M z a b) D) (hd : ∀ z ∈ D, (M z).det ≠ 0)
    (a b : Fin 4) : ContDiffOn ℝ ∞ (fun z => (M z)⁻¹ a b) D := by
  have hadj : ContDiffOn ℝ ∞ (fun z => (M z).adjugate a b) D := by
    simp only [Matrix.adjugate_apply]
    refine contDiffOn_det fun i j => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact contDiffOn_const
    · exact hM i j
  refine (((contDiffOn_det hM).inv hd).mul hadj).congr fun z _ => ?_
  simp [Matrix.inv_def, Ring.inverse_eq_inv']

/-- The entries of the inverse Gram matrix are smooth up to the boundary. -/
theorem contDiffOn_gram_inv {o : Manifold.Orientation (𝓡∂ 4) W} (hφ : IsOrientedChart o φ)
    (μ ν : Fin 4) : ContDiffOn ℝ ∞ (fun z => (gram g φ z)⁻¹ μ ν) (domain φ) :=
  contDiffOn_inv_apply (fun a b => contDiffOn_gram g hφ.1 a b)
    (fun _ hz => (posDef_gram g hφ hz).det_pos.ne') μ ν

/-- The density `√det g` is smooth up to the boundary. -/
theorem contDiffOn_sqrt_det {o : Manifold.Orientation (𝓡∂ 4) W} (hφ : IsOrientedChart o φ) :
    ContDiffOn ℝ ∞ (fun z => Real.sqrt (gram g φ z).det) (domain φ) :=
  (contDiffOn_det fun a b => contDiffOn_gram g hφ.1 a b).sqrt fun _ hz =>
    (posDef_gram g hφ hz).det_pos.ne'

/-- The coefficients of the divergence are continuous up to the boundary. -/
theorem continuousOn_divCoeff {o : Manifold.Orientation (𝓡∂ 4) W} (hφ : IsOrientedChart o φ)
    (ν : Fin 4) :
    ContinuousOn (fun z => divCoeff (gram g φ) (domain φ) z ν) (domain φ) := by
  refine ContinuousOn.mul ((contDiffOn_sqrt_det g hφ).continuousOn.inv₀ fun z hz =>
    (Real.sqrt_pos.2 (posDef_gram g hφ hz).det_pos).ne') (continuousOn_finsetSum _ fun μ _ => ?_)
  exact (((contDiffOn_sqrt_det g hφ).mul (contDiffOn_gram_inv g hφ μ ν)).continuousOn_fderivWithin
    (uniqueDiffOn_domain φ) (by simp)).clm_apply continuousOn_const

end KapustinWitten

end
