/-
Subsets of a complex vector space with holomorphic parametrisations are complex manifolds.
-/
import Canon.TopologicalTheories.SkeinFloer.LagrangianPair
import Canon.Lemmas.FurtherTheory.SkeinFloer.HolomorphicImmersion
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Embedded spaces as complex manifolds

Let `j` embed a space `L` in a finite-dimensional complex vector space, so that the image has an
immersive holomorphic parametrisation around each of its points.  The homeomorphisms between open
subsets of `L` and of a vector space whose inverses are holomorphic immersions are the charts of a
complex manifold, and `j` is a holomorphic embedding of it.

## Main definitions

* `FurtherTheory.SkeinFloer.immersedCharts`: the charts.

## Main results

* `FurtherTheory.SkeinFloer.exists_mem_immersedCharts`: the inverse of a parametrisation is a chart.
* `FurtherTheory.SkeinFloer.isManifold_of_immersedCharts`: the charts are compatible.
* `FurtherTheory.SkeinFloer.isSmoothEmbedding_of_immersedCharts`: the embedding is holomorphic.
-/

open Set Function Filter Module Manifold Topology FarTopology.SkeinFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.SkeinFloer

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Holomorphic coordinates of the ambient space near a point of `S` in which `S` is the first
factor of a product, parametrised by `χ`. -/
structure SliceChart (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] (S : Set V) (χ : E → V)
    (x : S) where
  /-- The coordinates. -/
  toFlat : OpenPartialHomeomorph V (E × F)
  /-- The point lies in their domain. -/
  mem_source : (x : V) ∈ toFlat.source
  /-- The point has coordinates `0`. -/
  apply_self : toFlat x = 0
  /-- The coordinates are holomorphic. -/
  contDiffOn : ContDiffOn ℂ ω toFlat toFlat.source
  /-- Their inverse is holomorphic. -/
  contDiffOn_symm : ContDiffOn ℂ ω toFlat.symm toFlat.target
  /-- The subset is the first factor. -/
  mem_iff : ∀ v ∈ toFlat.source, v ∈ S ↔ (toFlat v).2 = 0
  /-- The first factor is parametrised by `χ`. -/
  symm_apply : ∀ z, (z, (0 : F)) ∈ toFlat.target → toFlat.symm (z, 0) = χ z

/-- **Flattening**: around a point with a parametrisation there is a slice chart. -/
theorem exists_sliceChart [FiniteDimensional ℂ V] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (hdim : finrank ℂ E + finrank ℂ F = finrank ℂ V) {S : Set V} {χ : E → V} {x : S}
    (h : IsParametrisation S (x : V) χ) : Nonempty (SliceChart F S χ x) := by
  obtain ⟨hχ, hx, hA, hS, hN⟩ := h
  obtain ⟨Θ, h0, hΘ, hΘs, hsymm⟩ := exists_flattening (F := F) hdim hχ hA
  -- an open set of parameters with values in `S`, and the part of the coordinates over it
  obtain ⟨U, hU, hUo, h0U⟩ := mem_nhds_iff.1 hS
  have hW : IsOpen (Θ.source ∩ Θ ⁻¹' (Prod.fst ⁻¹' U)) :=
    Θ.isOpen_inter_preimage (hUo.preimage continuous_fst)
  have hxΘ : (x : V) ∈ Θ.source ∧ Θ x = 0 := by
    rw [← hx, ← hsymm]
    exact ⟨Θ.map_target h0, Θ.right_inv h0⟩
  -- near `x` the set is covered by the parametrisation
  have hT : χ '' ((fun z => (z, (0 : F))) ⁻¹' Θ.target) ∈ 𝓝[S] (x : V) :=
    hN (mem_map.2 (mem_of_superset ((Θ.open_target.preimage
      (f := fun z : E => (z, (0 : F))) (by fun_prop)).mem_nhds h0) (subset_preimage_image _ _)))
  obtain ⟨O, hO, hxO, hOS⟩ := mem_nhdsWithin.1 hT
  have hR : IsOpen ((Θ.source ∩ Θ ⁻¹' (Prod.fst ⁻¹' U)) ∩ O) := hW.inter hO
  refine ⟨⟨Θ.restrOpen _ hR, ⟨hxΘ.1, ⟨hxΘ.1, ?_⟩, hxO⟩, hxΘ.2, hΘ.mono fun v hv => hv.1,
    hΘs.mono fun p hp => hp.1, ?_, fun z _ => hsymm z⟩⟩
  · show (Θ x).1 ∈ U
    rw [hxΘ.2]
    exact h0U
  · rintro v ⟨hv, ⟨-, hvU⟩, hvO⟩
    constructor
    · intro hvS
      obtain ⟨z, hz, rfl⟩ := hOS ⟨hvO, hvS⟩
      show (Θ (χ z)).2 = 0
      rw [← hsymm, Θ.right_inv hz]
    · intro h2
      have h : v = χ (Θ v).1 := by
        rw [← hsymm]
        conv_lhs => rw [← Θ.left_inv hv]
        exact congrArg Θ.symm (Prod.ext rfl h2)
      rw [h]
      exact hU hvU

namespace SliceChart

variable {S : Set V} {χ : E → V} {x : S}

open Classical in
/-- The inverse of the chart of `S` given by a slice chart, equal to `χ` where it is defined. -/
def chartInv (_ : SliceChart F S χ x) (z : E) : S :=
  if h : χ z ∈ S then ⟨χ z, h⟩ else x

/-- On the first factor `χ` takes values in `S`. -/
theorem apply_mem (d : SliceChart F S χ x) {z : E} (hz : (z, (0 : F)) ∈ d.toFlat.target) :
    χ z ∈ d.toFlat.source ∧ χ z ∈ S ∧ d.toFlat (χ z) = (z, 0) := by
  have h := d.toFlat.map_target hz
  have h' := d.toFlat.right_inv hz
  rw [d.symm_apply z hz] at h h'
  exact ⟨h, (d.mem_iff _ h).2 (by rw [h']), h'⟩

/-- The inverse of the chart is `χ`. -/
theorem chartInv_val (d : SliceChart F S χ x) {z : E} (hz : (z, (0 : F)) ∈ d.toFlat.target) :
    (d.chartInv z : V) = χ z := by
  rw [chartInv, dif_pos (d.apply_mem hz).2.1]

/-- A point of `S` in the domain of a slice chart is parametrised by its first coordinate. -/
theorem apply_eq (d : SliceChart F S χ x) {y : S} (hy : (y : V) ∈ d.toFlat.source) :
    ((d.toFlat y).1, (0 : F)) ∈ d.toFlat.target ∧ χ (d.toFlat y).1 = y := by
  have h : d.toFlat y = ((d.toFlat y).1, 0) := Prod.ext rfl ((d.mem_iff _ hy).1 y.2)
  have h' : ((d.toFlat y).1, (0 : F)) ∈ d.toFlat.target := h ▸ d.toFlat.map_source hy
  exact ⟨h', by rw [← d.symm_apply _ h', ← h, d.toFlat.left_inv hy]⟩

/-- The chart of `S` given by a slice chart: the inverse of the parametrisation. -/
def chart (d : SliceChart F S χ x) : OpenPartialHomeomorph S E where
  toFun y := (d.toFlat y).1
  invFun := d.chartInv
  source := {y | (y : V) ∈ d.toFlat.source}
  target := {z | (z, (0 : F)) ∈ d.toFlat.target}
  map_source' _ hy := (d.apply_eq hy).1
  map_target' _ hz := by
    show (d.chartInv _ : V) ∈ d.toFlat.source
    rw [d.chartInv_val hz]
    exact (d.apply_mem hz).1
  left_inv' y hy := Subtype.ext ((d.chartInv_val (d.apply_eq hy).1).trans (d.apply_eq hy).2)
  right_inv' z hz := by
    show (d.toFlat (d.chartInv z)).1 = z
    rw [d.chartInv_val hz, (d.apply_mem hz).2.2]
  open_source := d.toFlat.open_source.preimage continuous_subtype_val
  open_target := d.toFlat.open_target.preimage (by fun_prop)
  continuousOn_toFun := continuous_fst.comp_continuousOn
    (d.toFlat.continuousOn.comp continuous_subtype_val.continuousOn fun _ hy => hy)
  continuousOn_invFun := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    exact (d.toFlat.continuousOn_symm.comp (f := fun z => (z, (0 : F)))
      (Continuous.continuousOn (by fun_prop)) fun z hz => hz).congr fun z hz =>
        (d.chartInv_val hz).trans (d.symm_apply z hz).symm

/-- The inverse of the chart, followed by the inclusion, is the parametrisation. -/
theorem chart_symm_val (d : SliceChart F S χ x) {z : E} (hz : z ∈ d.chart.target) :
    (d.chart.symm z : V) = χ z := d.chartInv_val hz

/-- The parametrisation is holomorphic on the range of the chart. -/
theorem contDiffOn_param (d : SliceChart F S χ x) : ContDiffOn ℂ ω χ d.chart.target :=
  (d.contDiffOn_symm.comp (f := fun z => (z, (0 : F))) (contDiff_prodMk_left _).contDiffOn
    fun _ hz => hz).congr fun _ hz => (d.symm_apply _ hz).symm

end SliceChart

variable {L : Type} [TopologicalSpace L] {j : L → V}

variable (E j) in
/-- The charts of a space which `j` embeds in a vector space: the homeomorphisms between open
subsets of the space and of `E` whose inverses are holomorphic immersions. -/
def immersedCharts : Set (OpenPartialHomeomorph L E) :=
  {e | ContDiffOn ℂ ω (j ∘ e.symm) e.target ∧
    ∀ z ∈ e.target, Injective (fderiv ℂ (j ∘ e.symm) z)}

/-- **Parametrisations are inverses of charts.** -/
theorem exists_mem_immersedCharts [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
    (hj : IsEmbedding j) {x : L} {χ : E → V} (h : IsParametrisation (range j) (j x) χ) :
    ∃ e ∈ immersedCharts E j, x ∈ e.source ∧ e x = 0 ∧ EqOn (j ∘ e.symm) χ e.target := by
  have hle : finrank ℂ E ≤ finrank ℂ V :=
    LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℂ χ 0 : E →ₗ[ℂ] V)) h.2.2.1
  have hdim : finrank ℂ E + finrank ℂ (Fin (finrank ℂ V - finrank ℂ E) → ℂ) = finrank ℂ V := by
    rw [finrank_fin_fun]
    omega
  obtain ⟨d⟩ := exists_sliceChart (x := ⟨j x, mem_range_self x⟩) hdim h
  let e : OpenPartialHomeomorph L E := hj.toHomeomorph.toOpenPartialHomeomorph.trans d.chart
  have he : ∀ z ∈ d.chart.target, (j ∘ e.symm) z = χ z := fun z hz => by
    rw [← d.chart_symm_val hz]
    exact congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply (d.chart.symm z))
  have ht : e.target ⊆ d.chart.target := fun z hz => hz.1
  have hχ : ContDiffOn ℂ ω χ e.target := d.contDiffOn_param.mono ht
  refine ⟨e, ⟨hχ.congr fun z hz => he z (ht hz), fun z hz => ?_⟩, ⟨mem_univ _, d.mem_source⟩,
    congrArg Prod.fst d.apply_self, fun z hz => he z (ht hz)⟩
  have h1 : j ∘ e.symm =ᶠ[𝓝 z] χ := by
    filter_upwards [e.open_target.mem_nhds hz] with w hw using he w (ht hw)
  have h2 : d.toFlat ∘ χ =ᶠ[𝓝 z] fun w => (w, 0) := by
    filter_upwards [e.open_target.mem_nhds hz] with w hw using (d.apply_mem (ht hw)).2.2
  have h3 := fderiv_comp z ((d.contDiffOn.contDiffAt (d.toFlat.open_source.mem_nhds
    (d.apply_mem (ht hz)).1)).differentiableAt (by simp))
    ((hχ.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp))
  rw [h2.fderiv_eq, (hasFDerivAt_prodMk_left z _).fderiv] at h3
  rw [h1.fderiv_eq]
  intro u v huv
  have h4 := congrArg (fderiv ℂ d.toFlat (χ z)) huv
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← h3] at h4
  exact congrArg Prod.fst h4

/-- **The charts are compatible.** -/
theorem isManifold_of_immersedCharts [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
    [ChartedSpace E L] (hat : atlas E L ⊆ immersedCharts E j) : IsManifold 𝓘(ℂ, E) ω L := by
  refine isManifold_of_contDiffOn 𝓘(ℂ, E) ω L fun e e' he he' => ?_
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id, range_id, inter_univ]
  intro z hz
  have hb : e' (e.symm z) ∈ e'.target := e'.map_source hz.2
  have hle : finrank ℂ E ≤ finrank ℂ V := LinearMap.finrank_le_finrank_of_injective
    (f := (fderiv ℂ (j ∘ e'.symm) (e' (e.symm z)) : E →ₗ[ℂ] V)) ((hat he').2 _ hb)
  have hdim : finrank ℂ E + finrank ℂ (Fin (finrank ℂ V - finrank ℂ E) → ℂ) = finrank ℂ V := by
    rw [finrank_fin_fun]
    omega
  obtain ⟨Θ, h0, hΘ, -, hsymm⟩ := exists_flattening hdim
    (((hat he').1.contDiffAt (e'.open_target.mem_nhds hb)).analyticAt) ((hat he').2 _ hb)
  have hc : ContinuousAt (fun w => (e' (e.symm w), (0 : Fin (finrank ℂ V - finrank ℂ E) → ℂ))) z :=
    ((e.symm.trans e').continuousAt hz).prodMk continuousAt_const
  have heq : e' ∘ e.symm =ᶠ[𝓝 z] fun w => (Θ ((j ∘ e.symm) w)).1 := by
    filter_upwards [(e.symm.trans e').open_source.mem_nhds hz,
      hc.preimage_mem_nhds (Θ.open_target.mem_nhds h0)] with w hw hw'
    have h1 : (j ∘ e.symm) w = Θ.symm (e' (e.symm w), 0) := by
      rw [hsymm]
      exact congrArg j (e'.left_inv hw.2).symm
    rw [h1, Θ.right_inv hw']
    rfl
  have hΘz : (j ∘ e.symm) z ∈ Θ.source := by
    have h1 : (j ∘ e.symm) z = Θ.symm (e' (e.symm z), 0) := by
      rw [hsymm]
      exact congrArg j (e'.left_inv hz.2).symm
    exact h1 ▸ Θ.map_target h0
  refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq ?_ heq)
  exact contDiffAt_fst.comp z ((hΘ.contDiffAt (Θ.open_source.mem_nhds hΘz)).comp z
    ((hat he).1.contDiffAt (e.open_target.mem_nhds hz.1)))

/-- **The embedding is holomorphic.** -/
theorem isSmoothEmbedding_of_immersedCharts [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
    [ChartedSpace E L] [IsManifold 𝓘(ℂ, E) ω L] (hat : atlas E L ⊆ immersedCharts E j)
    (hj : IsEmbedding j) : IsSmoothEmbedding 𝓘(ℂ, E) 𝓘(ℂ, V) ω j := by
  have hc : ∀ x : L, chartAt E x x ∈ (chartAt E x).target := fun x => mem_chart_target E x
  have hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, V) ω j := fun x => by
    have h1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, V) ω ((j ∘ (chartAt E x).symm) ∘ chartAt E x) x :=
      (((hat (chart_mem_atlas E x)).1.contDiffAt ((chartAt E x).open_target.mem_nhds
        (hc x))).contMDiffAt).comp x
        (contMDiffOn_chart.contMDiffAt (chart_source_mem_nhds E x))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [chart_source_mem_nhds E x] with y hy
    exact congrArg j ((chartAt E x).left_inv hy).symm
  refine ⟨isImmersion_of_injective_mfderiv hf fun x => ?_, hj⟩
  rw [mfderiv_eq_fderiv_chart (hf.mdifferentiableAt (by simp))]
  exact (hat (chart_mem_atlas E x)).2 _ (hc x)

end FurtherTheory.SkeinFloer

end
