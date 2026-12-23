/-
Subsets of a manifold with local retractions onto parametrised pieces are smooth manifolds.
-/
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Slices

A subset `S` of a manifold `M` has a slice at `p` with model space `F` when, on an open
neighbourhood `U` of `p`, a smooth map `π : M → F` has a smooth parametrisation `s` of `S ∩ U`,
defined on an open set of `F`, as an inverse. The maps `π` are then the charts of a smooth
structure on `S`: the inclusion is a smooth immersion, and a map into `S` is smooth as soon as it
is smooth as a map into `M`.

## Main definitions and statements

* `Manifold.SliceAt I F S p`: slice data at `p`.
* `Manifold.sliceChartedSpace`, `Manifold.isManifold_slice`: the smooth structure.
* `Manifold.contMDiff_slice_val`, `Manifold.injective_mfderiv_slice_val`: the inclusion.
* `Manifold.contMDiffAt_slice_of_comp_val`: maps into `S`.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Slice data of the subset `S` at `p`: a smooth map `proj` on an open neighbourhood `U` of `p`
and a smooth map `param` on an open set `V`, inverse to each other between `S ∩ U` and `V`. -/
structure SliceAt (S : Set M) (p : M) where
  /-- The neighbourhood. -/
  U : Set M
  /-- The parameter domain. -/
  V : Set F
  /-- The coordinates. -/
  proj : M → F
  /-- The parametrisation. -/
  param : F → M
  /-- The neighbourhood is open. -/
  isOpen_U : IsOpen U
  /-- The parameter domain is open. -/
  isOpen_V : IsOpen V
  /-- The neighbourhood contains the point. -/
  mem_U : p ∈ U
  /-- The coordinates are smooth. -/
  contMDiffOn_proj : ContMDiffOn I 𝓘(ℝ, F) ∞ proj U
  /-- The parametrisation is smooth. -/
  contMDiffOn_param : ContMDiffOn 𝓘(ℝ, F) I ∞ param V
  /-- The parametrisation lands in the set and inverts the coordinates on the right. -/
  proj_param : ∀ v ∈ V, param v ∈ S ∩ U ∧ proj (param v) = v
  /-- The parametrisation inverts the coordinates on the left. -/
  param_proj : ∀ z ∈ S ∩ U, proj z ∈ V ∧ param (proj z) = z

variable {I F} {S : Set M}

namespace SliceAt

open Classical in
/-- The chart of `S` given by slice data at one of its points: the coordinates, with the
parametrisation as inverse. -/
def chart {p : S} (d : SliceAt I F S p) : OpenPartialHomeomorph S F where
  toFun z := d.proj z
  invFun v := if h : v ∈ d.V then ⟨d.param v, (d.proj_param v h).1.1⟩ else p
  source := Subtype.val ⁻¹' d.U
  target := d.V
  map_source' z hz := (d.param_proj z ⟨z.2, hz⟩).1
  map_target' v hv := by simpa [hv] using (d.proj_param v hv).1.2
  left_inv' z hz := by
    have h := d.param_proj z ⟨z.2, hz⟩
    exact Subtype.ext (by simp [h.1, h.2])
  right_inv' v hv := by simpa [hv] using (d.proj_param v hv).2
  open_source := d.isOpen_U.preimage continuous_subtype_val
  open_target := d.isOpen_V
  continuousOn_toFun := d.contMDiffOn_proj.continuousOn.comp continuous_subtype_val.continuousOn
    fun _ hz => hz
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact d.contMDiffOn_param.continuousOn.congr fun v hv => by simp [hv]

variable {p : S} (d : SliceAt I F S p)

/-- The chart is the coordinate map. -/
theorem chart_apply (z : S) : d.chart z = d.proj z :=
  rfl

/-- The inverse of the chart is the parametrisation. -/
theorem val_chart_symm {v : F} (hv : v ∈ d.V) : ((d.chart.symm v : S) : M) = d.param v := by
  simp [chart, hv]

/-- The point lies in the domain of the chart. -/
theorem mem_chart_source : p ∈ d.chart.source :=
  d.mem_U

/-- The inclusion read in the chart is smooth. -/
theorem contMDiffOn_val_chart_symm :
    ContMDiffOn 𝓘(ℝ, F) I ∞ (fun v => ((d.chart.symm v : S) : M)) d.V :=
  d.contMDiffOn_param.congr fun _ hv => d.val_chart_symm hv

end SliceAt

variable (d : ∀ p : S, SliceAt I F S p)

/-- The smooth structure of a set with slice data at each point. -/
@[instance_reducible]
def sliceChartedSpace : ChartedSpace F S where
  atlas := range fun p => (d p).chart
  chartAt p := (d p).chart
  mem_chart_source p := (d p).mem_chart_source
  chart_mem_atlas p := mem_range_self p

/-- The atlas of slice charts is smooth. -/
theorem isManifold_slice :
    letI := sliceChartedSpace d
    IsManifold 𝓘(ℝ, F) ∞ S := by
  let _ := sliceChartedSpace d
  refine isManifold_of_contDiffOn 𝓘(ℝ, F) ∞ S ?_
  rintro e e' ⟨p, rfl⟩ ⟨p', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id, range_id, inter_univ]
  refine ContMDiffOn.contDiffOn ?_
  exact (d p').contMDiffOn_proj.comp ((d p).contMDiffOn_val_chart_symm.mono fun v hv => hv.1)
    fun v hv => hv.2

/-- The inclusion is smooth. -/
theorem contMDiff_slice_val [IsManifold I ∞ M] :
    letI := sliceChartedSpace d
    ContMDiff 𝓘(ℝ, F) I ∞ (Subtype.val : S → M) := by
  let _ := sliceChartedSpace d
  have := isManifold_slice d
  intro p
  have h1 : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (d p).chart (d p).chart.source :=
    contMDiffOn_chart (I := 𝓘(ℝ, F)) (x := p)
  refine ((((d p).contMDiffOn_val_chart_symm).comp h1 fun z hz => (d p).chart.map_source hz).congr
    fun z hz => ?_).contMDiffAt ((d p).chart.open_source.mem_nhds (d p).mem_chart_source)
  exact congrArg Subtype.val ((d p).chart.left_inv hz).symm

/-- The differential of the inclusion is injective. -/
theorem injective_mfderiv_slice_val [IsManifold I ∞ M] (p : S) :
    letI := sliceChartedSpace d
    Function.Injective (mfderiv 𝓘(ℝ, F) I (Subtype.val : S → M) p) := by
  let _ := sliceChartedSpace d
  have := isManifold_slice d
  have := IsManifold.of_le (I := 𝓘(ℝ, F)) (M := S) (m := 1) (n := ∞) (by simp)
  have hπ : MDifferentiableAt I 𝓘(ℝ, F) (d p).proj (p : M) :=
    ((d p).contMDiffOn_proj.contMDiffAt ((d p).isOpen_U.mem_nhds (d p).mem_U)).mdifferentiableAt
      (by simp)
  have hval : MDifferentiableAt 𝓘(ℝ, F) I (Subtype.val : S → M) p :=
    (contMDiff_slice_val d p).mdifferentiableAt (by simp)
  have hk := (mdifferentiable_chart (I := 𝓘(ℝ, F)) p).ker_mfderiv_eq_bot (mem_chart_source F p)
  have h : (chartAt F p : S → F) = (d p).proj ∘ Subtype.val := rfl
  rw [h, mfderiv_comp p hπ hval] at hk
  exact Function.Injective.of_comp (f := mfderiv I 𝓘(ℝ, F) (d p).proj (p : M))
    (LinearMap.ker_eq_bot.1 hk)

/-- A map into `S` is smooth at a point at which it is smooth as a map into `M`. -/
theorem contMDiffAt_slice_of_comp_val {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*}
    [TopologicalSpace P] [ChartedSpace H' P] {f : P → S} {z : P}
    (hf : ContMDiffAt J I ∞ (fun w => (f w : M)) z) :
    letI := sliceChartedSpace d
    ContMDiffAt J 𝓘(ℝ, F) ∞ f z := by
  let _ := sliceChartedSpace d
  refine contMDiffAt_iff_target.2
    ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 hf.continuousAt, ?_⟩
  exact ContMDiffAt.comp (f := fun w => (f w : M)) z ((d (f z)).contMDiffOn_proj.contMDiffAt
    ((d (f z)).isOpen_U.mem_nhds (d (f z)).mem_U)) hf

/-- A map into `S` is smooth when it is smooth as a map into `M`. -/
theorem contMDiff_slice_of_comp_val {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*}
    [TopologicalSpace P] [ChartedSpace H' P] {f : P → S}
    (hf : ContMDiff J I ∞ fun w => (f w : M)) :
    letI := sliceChartedSpace d
    ContMDiff J 𝓘(ℝ, F) ∞ f :=
  fun z => contMDiffAt_slice_of_comp_val d (hf z)

end Manifold
