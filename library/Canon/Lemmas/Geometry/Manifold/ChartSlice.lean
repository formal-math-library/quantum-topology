import Canon.Geometry.Manifold.Transversality
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Slices of a global chart

Let `P` be a manifold with a chart `c` defined on all of `P` and onto its model space `EP`, and
let `A` be a linear isomorphism of `ℝ^d × F` with `EP`. The points that `c` takes into
`A (U × 0)`, for an open set `U` of `ℝ^d`, form a submanifold of `P` of dimension `d`: the
coordinates in `U` are a chart of it, and its inclusion is a smooth embedding whose differential
is `u ↦ A (u, 0)`.

## Main definitions

* `Manifold.chartSlice`: the slice.
* `Manifold.chartSliceChart`, `Manifold.chartSliceChartedSpace`: its chart and its structure of
  charted space.

## Main statements

* `Manifold.isSmoothEmbedding_chartSlice`: the inclusion of the slice is a smooth embedding.
* `Manifold.hasMFDerivAt_chartSlice_val`: its differential.
* `Manifold.hasMFDerivAt_of_hasFDerivAt_chart_comp`: the differential of a map from a normed
  space to `P`, read in the chart.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section
namespace Manifold

universe u

variable {EP : Type u} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {P : Type*} [TopologicalSpace P]
  {d : ℕ} {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The slice of a chart `c` of `P` given by a linear isomorphism `A` of `ℝ^d × F` with the model
space and a set `U` of `ℝ^d`: the points that `c` takes into `A (U × 0)`. -/
def chartSlice (c : OpenPartialHomeomorph P EP) (A : (EuclideanSpace ℝ (Fin d) × F) ≃L[ℝ] EP)
    (U : Set (EuclideanSpace ℝ (Fin d))) : Set P :=
  {p | (A.symm (c p)).1 ∈ U ∧ (A.symm (c p)).2 = 0}

variable {c : OpenPartialHomeomorph P EP} {A : (EuclideanSpace ℝ (Fin d) × F) ≃L[ℝ] EP}
  {U : Set (EuclideanSpace ℝ (Fin d))}

theorem chart_eq_of_mem_chartSlice {p : P} (hp : p ∈ chartSlice c A U) :
    c p = A ((A.symm (c p)).1, 0) := by
  rw [← hp.2, Prod.mk.eta, A.apply_symm_apply]

/-- The point of the slice with coordinates `u`, for a chart defined everywhere and onto. -/
theorem symm_mem_chartSlice (ht : c.target = univ) {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ U) :
    c.symm (A (u, 0)) ∈ chartSlice c A U := by
  have h : c (c.symm (A (u, 0))) = A (u, 0) := c.right_inv (ht ▸ mem_univ _)
  exact ⟨by rwa [h, A.symm_apply_apply], by rw [h, A.symm_apply_apply]⟩

open Classical in
/-- The chart of a slice of a chart `c` defined everywhere and onto: a point goes to its
coordinates in `ℝ^d`, a homeomorphism of the slice with the open set `U`. -/
def chartSliceChart (c : OpenPartialHomeomorph P EP) (hs : c.source = univ)
    (ht : c.target = univ) (A : (EuclideanSpace ℝ (Fin d) × F) ≃L[ℝ] EP)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hne : U.Nonempty) :
    OpenPartialHomeomorph (chartSlice c A U) (EuclideanSpace ℝ (Fin d)) where
  toFun p := (A.symm (c p)).1
  invFun u := ⟨c.symm (A (if u ∈ U then u else hne.some, 0)), symm_mem_chartSlice ht (by
    split_ifs with h
    exacts [h, hne.some_mem])⟩
  source := univ
  target := U
  map_source' p _ := p.2.1
  map_target' _ _ := mem_univ _
  left_inv' p _ := by
    refine Subtype.ext ?_
    simp only [if_pos p.2.1]
    rw [← chart_eq_of_mem_chartSlice p.2]
    exact c.left_inv (hs ▸ mem_univ _)
  right_inv' u hu := by
    simp only [if_pos hu]
    rw [c.right_inv (ht ▸ mem_univ _), A.symm_apply_apply]
  open_source := isOpen_univ
  open_target := hU
  continuousOn_toFun := by
    have hc : Continuous c := by
      rw [← continuousOn_univ, ← hs]; exact c.continuousOn
    exact (continuous_fst.comp (A.symm.continuous.comp
      (hc.comp continuous_subtype_val))).continuousOn
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have hc : Continuous c.symm := by
      rw [← continuousOn_univ, ← ht]; exact c.continuousOn_symm
    have hg : Continuous fun u : EuclideanSpace ℝ (Fin d) => c.symm (A (u, (0 : F))) :=
      hc.comp (A.continuous.comp (continuous_id.prodMk continuous_const))
    refine hg.continuousOn.congr fun u hu => ?_
    simp only [Function.comp_apply, if_pos hu]

@[simp]
theorem chartSliceChart_source (hs : c.source = univ) (ht : c.target = univ) (hU : IsOpen U)
    (hne : U.Nonempty) : (chartSliceChart c hs ht A hU hne).source = univ := rfl

@[simp]
theorem chartSliceChart_target (hs : c.source = univ) (ht : c.target = univ) (hU : IsOpen U)
    (hne : U.Nonempty) : (chartSliceChart c hs ht A hU hne).target = U := rfl

theorem chartSliceChart_apply (hs : c.source = univ) (ht : c.target = univ) (hU : IsOpen U)
    (hne : U.Nonempty) (p : chartSlice c A U) :
    chartSliceChart c hs ht A hU hne p = (A.symm (c p)).1 := rfl

theorem chartSliceChart_symm_apply (hs : c.source = univ) (ht : c.target = univ) (hU : IsOpen U)
    (hne : U.Nonempty) {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ U) :
    (((chartSliceChart c hs ht A hU hne).symm u : chartSlice c A U) : P) = c.symm (A (u, 0)) := by
  classical
  change c.symm (A (if u ∈ U then u else hne.some, 0)) = _
  rw [if_pos hu]

/-- The structure of charted space of a slice, with its one chart. -/
@[reducible]
def chartSliceChartedSpace (c : OpenPartialHomeomorph P EP) (hs : c.source = univ)
    (ht : c.target = univ) (A : (EuclideanSpace ℝ (Fin d) × F) ≃L[ℝ] EP)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hne : U.Nonempty) :
    ChartedSpace (EuclideanSpace ℝ (Fin d)) (chartSlice c A U) :=
  (chartSliceChart c hs ht A hU hne).singletonChartedSpace rfl

variable [ChartedSpace EP P]

/-- The inclusion of a slice of a chart of the maximal atlas, defined everywhere and onto, is a
smooth embedding. -/
theorem isSmoothEmbedding_chartSlice (hs : c.source = univ) (ht : c.target = univ)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, EP) ∞ P) (hU : IsOpen U) (hne : U.Nonempty) :
    letI := chartSliceChartedSpace c hs ht A hU hne
    IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, EP) ∞ (Subtype.val : chartSlice c A U → P) := by
  let _ := chartSliceChartedSpace c hs ht A hU hne
  have : IsManifold (𝓡 d) ∞ (chartSlice c A U) :=
    (chartSliceChart c hs ht A hU hne).isManifold_singleton rfl
  refine ⟨⟨F, inferInstance, inferInstance, fun p => ?_⟩, Topology.IsEmbedding.subtypeVal⟩
  refine IsImmersionAtOfComplement.mk_of_charts A (chartSliceChart c hs ht A hU hne) c
    (mem_univ _) (hs ▸ mem_univ _) ?_ hc (fun _ _ => hs ▸ mem_univ _) fun u hu => ?_
  · exact IsManifold.chart_mem_maximalAtlas (I := 𝓡 d) (n := ∞) p
  · have hu' : u ∈ U := by simpa using hu
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe_symm,
      OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      id_eq]
    rw [chartSliceChart_symm_apply hs ht hU hne hu', c.right_inv (ht ▸ mem_univ _)]

/-- The differential of the inclusion of a slice, at a point of the slice, is `u ↦ A (u, 0)`
when the chart of `P` at every point is `c`. -/
theorem hasMFDerivAt_chartSlice_val (hs : c.source = univ) (ht : c.target = univ)
    (hchart : ∀ p : P, chartAt EP p = c) (hU : IsOpen U) (hne : U.Nonempty)
    (p : chartSlice c A U) :
    letI := chartSliceChartedSpace c hs ht A hU hne
    HasMFDerivAt (𝓡 d) 𝓘(ℝ, EP) (Subtype.val : chartSlice c A U → P) p
      ((A : (EuclideanSpace ℝ (Fin d) × F) →L[ℝ] EP).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) F)) := by
  let _ := chartSliceChartedSpace c hs ht A hU hne
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hmem : U ∈ 𝓝 (chartSliceChart c hs ht A hU hne p) := hU.mem_nhds p.2.1
  have hd : HasFDerivAt (writtenInExtChartAt (𝓡 d) 𝓘(ℝ, EP) p
      (Subtype.val : chartSlice c A U → P))
      ((A : (EuclideanSpace ℝ (Fin d) × F) →L[ℝ] EP).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) F))
      (chartSliceChart c hs ht A hU hne p) := by
    refine ((A : (EuclideanSpace ℝ (Fin d) × F) →L[ℝ] EP).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) F)).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with u hu
    have h1 : writtenInExtChartAt (𝓡 d) 𝓘(ℝ, EP) p (Subtype.val : chartSlice c A U → P) u =
        c (((chartSliceChart c hs ht A hU hne).symm u : chartSlice c A U) : P) := by
      simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, hchart,
        modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl,
        OpenPartialHomeomorph.toFun_eq_coe, Function.comp_apply,
        OpenPartialHomeomorph.coe_toPartialEquiv_symm]
      rfl
    rw [h1, chartSliceChart_symm_apply hs ht hU hne hu, c.right_inv (ht ▸ mem_univ _)]
    rfl
  rw [modelWithCornersSelf_coe, range_id]
  exact hd.hasFDerivWithinAt

/-- A map `g` from a normed space to `P` has the differential `L` at `x` when `L` is the
derivative at `x` of `g` read in the chart `c`, a chart defined everywhere that is the chart of
`P` at every point. -/
theorem hasMFDerivAt_of_hasFDerivAt_chart_comp {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] (hs : c.source = univ) (hchart : ∀ p : P, chartAt EP p = c) {g : E₀ → P}
    {x : E₀} {L : E₀ →L[ℝ] EP} (h : HasFDerivAt (fun y => c (g y)) L x) :
    HasMFDerivAt 𝓘(ℝ, E₀) 𝓘(ℝ, EP) g x L := by
  have hcont : ContinuousAt g x := by
    have h1 : ContinuousAt (fun y => c.symm (c (g y))) x :=
      ContinuousAt.comp (f := fun y => c (g y)) (g := c.symm)
        (c.continuousAt_symm (c.map_source (hs ▸ mem_univ _))) h.continuousAt
    have h2 : (fun y => c.symm (c (g y))) = g := funext fun y => c.left_inv (hs ▸ mem_univ _)
    rwa [h2] at h1
  refine ⟨hcont, ?_⟩
  have h1 : writtenInExtChartAt 𝓘(ℝ, E₀) 𝓘(ℝ, EP) x g = fun y => c (g y) := by
    funext y
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, hchart,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, PartialEquiv.refl_symm,
      OpenPartialHomeomorph.toFun_eq_coe, Function.comp_apply, PartialEquiv.refl_coe, id_eq,
      chartAt_self_eq, OpenPartialHomeomorph.refl_partialEquiv]
  rw [modelWithCornersSelf_coe, range_id, h1]
  exact h.hasFDerivWithinAt

/-- A differentiable map `g` to `P` is transverse to a slice exactly when, at every point that
`g` takes into the slice, the image of the differential of `g` and the subspace `A (ℝ^d × 0)`
span the model space. -/
theorem isTransverse_chartSlice_iff {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] (I : ModelWithCorners ℝ E₀ H₀) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H₀ M] (hs : c.source = univ) (ht : c.target = univ)
    (hchart : ∀ p : P, chartAt EP p = c) (hU : IsOpen U) (hne : U.Nonempty) {g : M → P}
    (hg : ∀ x, MDifferentiableAt I 𝓘(ℝ, EP) g x) :
    letI := chartSliceChartedSpace c hs ht A hU hne
    IsTransverse I 𝓘(ℝ, EP) (𝓡 d) g (Subtype.val : chartSlice c A U → P) ↔
      ∀ x, g x ∈ chartSlice c A U →
        (LinearMap.range (mfderiv I 𝓘(ℝ, EP) g x :
            TangentSpace I x →ₗ[ℝ] TangentSpace 𝓘(ℝ, EP) (g x)) : Submodule ℝ EP) ⊔
          Submodule.map (A : (EuclideanSpace ℝ (Fin d) × F) →ₗ[ℝ] EP)
            (LinearMap.range (LinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) F)) = ⊤ := by
  let _ := chartSliceChartedSpace c hs ht A hU hne
  have key : ∀ p : chartSlice c A U,
      (LinearMap.range (mfderiv (𝓡 d) 𝓘(ℝ, EP) (Subtype.val : chartSlice c A U → P) p :
        TangentSpace (𝓡 d) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, EP) (p : P)) : Submodule ℝ EP) =
      Submodule.map (A : (EuclideanSpace ℝ (Fin d) × F) →ₗ[ℝ] EP)
        (LinearMap.range (LinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) F)) := by
    intro p
    rw [(hasMFDerivAt_chartSlice_val hs ht hchart hU hne p).mfderiv, ← LinearMap.range_comp]
    rfl
  constructor
  · intro h x hx
    obtain ⟨-, -, h3⟩ := h x (mem_univ x) ⟨g x, hx⟩ rfl
    rw [← key ⟨g x, hx⟩]
    exact h3
  · intro h x _ p hp
    refine ⟨hg x, (hasMFDerivAt_chartSlice_val hs ht hchart hU hne p).mdifferentiableAt, ?_⟩
    have hx : g x ∈ chartSlice c A U := hp ▸ p.2
    rw [key p]
    exact h x hx

end Manifold
