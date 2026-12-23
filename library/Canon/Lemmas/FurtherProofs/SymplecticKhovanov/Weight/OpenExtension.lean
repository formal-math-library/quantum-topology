/-
Manifolds that extend a manifold with its charts.
-/
import Canon.Lemmas.Manifold.OpenGluing

/-!
# Extending a manifold with its charts

A manifold `N` that is glued to a manifold `M` along open subsets extends `M`.  The glued space is
given the charts of `M` at the points of `M`, and those of `N` at the others.  So the coordinates of
the tangent spaces at the points of `M` do not change.

## Main definitions

* `Manifold.IsChartExtension H j`: an open embedding which carries charts to charts.
* `Manifold.OpenGluing.Extension D`: the glued space with the charts of `M`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The map `j` is an open embedding, and the charts at its values are those of the source. -/
structure IsChartExtension (H : Type*) [TopologicalSpace H] {M X : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace X] [ChartedSpace H X] (j : M → X) : Prop where
  isOpenEmbedding : IsOpenEmbedding j
  source_eq : ∀ x, (chartAt H (j x)).source = j '' (chartAt H x).source
  chartAt_apply : ∀ x, ∀ y ∈ (chartAt H x).source, chartAt H (j x) (j y) = chartAt H x y

namespace IsChartExtension

variable {H M X : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace X] [ChartedSpace H X] {j : M → X} (hj : IsChartExtension H j)

include hj

theorem target_eq (x : M) : (chartAt H (j x)).target = (chartAt H x).target := by
  rw [← (chartAt H (j x)).image_source_eq_target, hj.source_eq, image_image,
    ← (chartAt H x).image_source_eq_target]
  exact image_congr (hj.chartAt_apply x)

theorem chartAt_symm_apply (x : M) {z : H} (hz : z ∈ (chartAt H x).target) :
    (chartAt H (j x)).symm z = j ((chartAt H x).symm z) := by
  have h := (chartAt H x).map_target hz
  refine ((chartAt H (j x)).eq_symm_apply ?_ ?_).2 ?_ |>.symm
  · rw [hj.source_eq]
    exact mem_image_of_mem j h
  · rwa [hj.target_eq]
  · rw [hj.chartAt_apply x _ h, (chartAt H x).right_inv hz]

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ModelWithCorners ℝ E H}

/-- In the charts the map is the identity. -/
theorem writtenInExtChartAt_eventuallyEq (x : M) :
    writtenInExtChartAt I I x j =ᶠ[𝓝[range I] (extChartAt I x x)] id := by
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with z hz
  have h : (extChartAt I x).symm z ∈ (chartAt H x).source := by
    rw [← extChartAt_source I]
    exact (extChartAt I x).map_target hz
  change I (chartAt H (j x) (j ((extChartAt I x).symm z))) = z
  rw [hj.chartAt_apply x _ h]
  exact (extChartAt I x).right_inv hz

/-- The derivative is the identity. -/
theorem hasMFDerivAt (x : M) : HasMFDerivAt I I j x (ContinuousLinearMap.id ℝ E) := by
  refine ⟨hj.isOpenEmbedding.continuous.continuousAt,
    (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq (hj.writtenInExtChartAt_eventuallyEq x) ?_⟩
  exact (hj.writtenInExtChartAt_eventuallyEq x).self_of_nhdsWithin (mem_range_self _)

theorem mfderiv_eq (x : M) : mfderiv I I j x = ContinuousLinearMap.id ℝ E :=
  (hj.hasMFDerivAt x).mfderiv

theorem contMDiff (n : WithTop ℕ∞) : ContMDiff I I n j := fun x => by
  refine contMDiffAt_iff.2 ⟨hj.isOpenEmbedding.continuous.continuousAt, ?_⟩
  exact contDiffWithinAt_id.congr_of_eventuallyEq (hj.writtenInExtChartAt_eventuallyEq x)
    ((hj.writtenInExtChartAt_eventuallyEq x).self_of_nhdsWithin (mem_range_self _))

/-- The inverse is smooth. -/
theorem contMDiffOn_symm [Nonempty M] (n : WithTop ℕ∞) [IsManifold I n M] [IsManifold I n X] :
    ContMDiffOn I I n (hj.isOpenEmbedding.toOpenPartialHomeomorph j).symm (range j) := by
  rintro _ ⟨x, rfl⟩
  have h1 : ContMDiffAt I I n ((chartAt H x).symm ∘ chartAt H (j x)) (j x) := by
    refine ContMDiffAt.comp (j x) (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas x) ?_) (contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (j x)) (mem_chart_source H (j x)))
    rw [← hj.target_eq]
    exact (chartAt H (j x)).map_source (mem_chart_source H (j x))
  refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(chartAt H (j x)).open_source.mem_nhds (mem_chart_source H (j x))] with q hq
  rw [hj.source_eq] at hq
  obtain ⟨y, hy, rfl⟩ := hq
  rw [comp_apply, hj.chartAt_apply x y hy, (chartAt H x).left_inv hy]
  exact hj.isOpenEmbedding.toOpenPartialHomeomorph_left_inv j

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {Z : Type*} [TopologicalSpace Z] [ChartedSpace H' Z]

/-- A map of the extension is smooth at a point of `M` if its restriction is. -/
theorem contMDiffAt_of_comp {n : WithTop ℕ∞} [IsManifold I n M] [IsManifold I n X] {f : X → Z}
    {x : M}
    (h : ContMDiffAt I J n (f ∘ j) x) : ContMDiffAt I J n f (j x) := by
  have : Nonempty M := ⟨x⟩
  have h1 := (hj.contMDiffOn_symm (I := I) n).contMDiffAt
    (hj.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self x))
  have h2 := hj.isOpenEmbedding.toOpenPartialHomeomorph_left_inv j (x := x)
  refine (ContMDiffAt.comp (j x) (by rwa [h2]) h1).congr_of_eventuallyEq ?_
  filter_upwards [hj.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self x)] with q hq
  exact (congrArg f (hj.isOpenEmbedding.toOpenPartialHomeomorph_right_inv j hq)).symm

/-- The derivative of a map of the extension at a point of `M` is that of its restriction. -/
theorem mfderiv_comp {f : X → Z} {x : M} (h : MDifferentiableAt I J f (j x)) :
    mfderiv I J (f ∘ j) x = mfderiv I J f (j x) := by
  rw [_root_.mfderiv_comp x h (hj.hasMFDerivAt x).mdifferentiableAt, hj.mfderiv_eq]
  exact ContinuousLinearMap.comp_id _

end Smooth

end IsChartExtension

namespace OpenGluing

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (D : OpenGluing M N)

/-- The gluing data with the two spaces exchanged. -/
def swap : OpenGluing N M where
  U := D.V
  V := D.U
  σ := D.τ
  τ := D.σ
  σ_mem := D.τ_mem
  τ_mem := D.σ_mem
  τ_σ := D.σ_τ
  σ_τ := D.τ_σ
  continuousOn_σ := D.continuousOn_τ
  continuousOn_τ := D.continuousOn_σ

/-- The glued space as an extension of `M`: its charts at the points of `M` are those of `M`. -/
def Extension (D : OpenGluing M N) : Type _ := D.Space

instance : TopologicalSpace D.Extension := inferInstanceAs (TopologicalSpace D.Space)

/-- The points of `M` in the extension. -/
def extend (x : M) : D.Extension := D.inl x

/-- The points of `N` in the extension. -/
def extendRight (y : N) : D.Extension := D.inr y

theorem isOpenEmbedding_extend : IsOpenEmbedding D.extend := D.isOpenEmbedding_inl

theorem isOpenEmbedding_extendRight : IsOpenEmbedding D.extendRight := D.isOpenEmbedding_inr

/-- The new points come from `N`. -/
theorem exists_extendRight_eq {q : D.Extension} (hq : q ∉ range D.extend) :
    ∃ y ∉ D.V, D.extendRight y = q := by
  obtain ⟨x | y, rfl⟩ := D.surjective_proj q
  · exact absurd (mem_range_self x) hq
  · exact ⟨y, fun hy => hq ⟨D.τ y, (D.inr_of_mem hy).symm⟩, rfl⟩

section Charts

variable {H : Type*} [TopologicalSpace H] [ChartedSpace H M] [ChartedSpace H N]

variable (H) in
/-- The chart of `M` at a point of `M`, as a chart of the extension. -/
def leftChart (x : M) : OpenPartialHomeomorph D.Extension H :=
  have : Nonempty H := ⟨chartAt H x x⟩
  (chartAt H x).lift_openEmbedding D.isOpenEmbedding_extend

variable (H) in
/-- The chart of `N` at a point of `N`, as a chart of the extension. -/
def rightChart (y : N) : OpenPartialHomeomorph D.Extension H :=
  have : Nonempty H := ⟨chartAt H y y⟩
  (chartAt H y).lift_openEmbedding D.isOpenEmbedding_extendRight

/-- The charts of the extension at the points of `M` are those of `M`; at the other points they are
those of `N`. -/
instance : ChartedSpace H D.Extension where
  atlas := range (D.leftChart H) ∪ range (D.rightChart H)
  chartAt q := Sum.elim (D.leftChart H) (fun y => D.rightChart H y) (Space.val q)
  mem_chart_source q := by
    obtain ⟨x | y⟩ := q
    · exact mem_image_of_mem D.extend (mem_chart_source H x)
    · have h := mem_image_of_mem D.extendRight (mem_chart_source H y.1)
      rwa [extendRight, D.inr_of_notMem y.2] at h
  chart_mem_atlas q := by
    obtain ⟨x | y⟩ := q
    · exact Or.inl (mem_range_self x)
    · exact Or.inr (mem_range_self y.1)

theorem chartAt_extend (x : M) : chartAt H (D.extend x) = D.leftChart H x := rfl

theorem chartAt_extendRight {y : N} (hy : y ∉ D.V) :
    chartAt H (D.extendRight y) = D.rightChart H y := by
  change Sum.elim (D.leftChart H) (fun y => D.rightChart H y) (Space.val (D.inr y)) = _
  rw [D.inr_of_notMem hy]
  rfl

/-- The extension has the charts of `M`. -/
theorem isChartExtension : IsChartExtension H D.extend where
  isOpenEmbedding := D.isOpenEmbedding_extend
  source_eq _ := rfl
  chartAt_apply x _ _ :=
    have : Nonempty H := ⟨chartAt H x x⟩
    (chartAt H x).lift_openEmbedding_apply D.isOpenEmbedding_extend

/-- The derivative of the inclusion of `N` at the new points is the identity. -/
theorem hasMFDerivAt_extendRight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : ModelWithCorners ℝ E H} {y : N} (hy : y ∉ D.V) :
    HasMFDerivAt I I D.extendRight y (ContinuousLinearMap.id ℝ E) := by
  have h1 : writtenInExtChartAt I I y D.extendRight =ᶠ[𝓝[range I] (extChartAt I y y)] id := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) y] with z hz
    have : Nonempty H := ⟨chartAt H y y⟩
    change I (chartAt H (D.extendRight y) (D.extendRight ((extChartAt I y).symm z))) = z
    rw [D.chartAt_extendRight hy]
    exact (congrArg I ((chartAt H y).lift_openEmbedding_apply
      D.isOpenEmbedding_extendRight)).trans ((extChartAt I y).right_inv hz)
  exact ⟨D.isOpenEmbedding_extendRight.continuous.continuousAt,
    (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq h1
      (h1.self_of_nhdsWithin (mem_range_self _))⟩

end Charts

section Smooth

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞} [ChartedSpace H M] [ChartedSpace H N]
  [IsManifold I n M] [IsManifold I n N] {D}

/-- The charts of `M` are smooth for the charts of the glued space. -/
theorem leftChart_mem_maximalAtlas (hD : D.IsSmooth I n) (x : M) :
    letI := isManifold hD
    (D.leftChart H x : OpenPartialHomeomorph D.Space H) ∈ IsManifold.maximalAtlas I n D.Space := by
  have : Nonempty H := ⟨chartAt H x x⟩
  let _ := isManifold hD
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    refine ((isLocalDiffeomorphAt_inl hD y).contMDiffAt_comp_iff.1 ?_).contMDiffWithinAt
    refine (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
      hy).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    exact (chartAt H x).lift_openEmbedding_apply D.isOpenEmbedding_inl
  · exact (contMDiff_inl hD).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x))

/-- The charts of `N` are smooth for the charts of the glued space. -/
theorem rightChart_mem_maximalAtlas (hD : D.IsSmooth I n) (x : N) :
    letI := isManifold hD
    (D.rightChart H x : OpenPartialHomeomorph D.Space H) ∈ IsManifold.maximalAtlas I n D.Space := by
  have : Nonempty H := ⟨chartAt H x x⟩
  let _ := isManifold hD
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    refine ((isLocalDiffeomorphAt_inr hD y).contMDiffAt_comp_iff.1 ?_).contMDiffWithinAt
    refine (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
      hy).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    exact (chartAt H x).lift_openEmbedding_apply D.isOpenEmbedding_inr
  · exact (contMDiff_inr hD).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x))

/-- The charts of the extension are smooth for the charts of the glued space. -/
theorem mem_maximalAtlas_of_mem_atlas (hD : D.IsSmooth I n)
    {e : OpenPartialHomeomorph D.Extension H}
    (he : e ∈ atlas H D.Extension) :
    letI := isManifold hD
    (e : OpenPartialHomeomorph D.Space H) ∈ IsManifold.maximalAtlas I n D.Space := by
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := he
  · exact leftChart_mem_maximalAtlas hD x
  · exact rightChart_mem_maximalAtlas hD y

/-- The extension is a manifold. -/
theorem isManifold_extension (hD : D.IsSmooth I n) : IsManifold I n D.Extension := by
  let _ := isManifold hD
  have h : ∀ e ∈ atlas H D.Extension, ∀ e' ∈ atlas H D.Extension,
      e.symm.trans e' ∈ contDiffGroupoid n I := fun e he e' he' =>
    StructureGroupoid.compatible_of_mem_maximalAtlas (M := D.Space)
      (mem_maximalAtlas_of_mem_atlas hD he) (mem_maximalAtlas_of_mem_atlas hD he')
  exact { compatible := fun he he' => h _ he _ he' }

/-- The extension is diffeomorphic to the glued space. -/
def toExtension (hD : D.IsSmooth I n) : D.Space ≃ₘ^n⟮I, I⟯ D.Extension where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun q := by
    let _ := isManifold hD
    refine contMDiffAt_iff_target.2 ⟨continuousAt_id, ?_⟩
    exact OpenPartialHomeomorph.contMDiffAt_extend
      (mem_maximalAtlas_of_mem_atlas hD (chart_mem_atlas H (id q : D.Extension)))
      (mem_chart_source H (id q : D.Extension))
  contMDiff_invFun q := by
    let _ := isManifold hD
    refine contMDiffAt_iff_source.2 ?_
    refine (contMDiffOn_extend_symm (mem_maximalAtlas_of_mem_atlas hD (chart_mem_atlas H q)) _
      (mem_image_of_mem I ((chartAt H q).map_source (mem_chart_source H q)))).mono_of_mem_nhdsWithin
        ?_
    exact I.image_mem_nhdsWithin (chart_target_mem_nhds H q)

/-- The inclusion of `N` into the extension is a local diffeomorphism. -/
theorem isLocalDiffeomorph_extendRight (hD : D.IsSmooth I n) :
    IsLocalDiffeomorph I I n D.extendRight := fun y =>
  IsLocalDiffeomorphAt.comp I D.Extension (isLocalDiffeomorphAt_inr hD y)
    ((toExtension hD).isLocalDiffeomorph (D.inr y))

/-- The inclusion of `M` into the extension is a local diffeomorphism. -/
theorem isLocalDiffeomorph_extend (hD : D.IsSmooth I n) :
    IsLocalDiffeomorph I I n D.extend := fun x =>
  IsLocalDiffeomorphAt.comp I D.Extension (isLocalDiffeomorphAt_inl hD x)
    ((toExtension hD).isLocalDiffeomorph (D.inl x))

end Smooth

end OpenGluing

end Manifold
