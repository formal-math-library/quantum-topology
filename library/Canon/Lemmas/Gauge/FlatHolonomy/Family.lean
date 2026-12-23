/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Gauge.FlatDeformation.Connection
import Canon.Lemmas.Gauge.FlatHolonomy.Transport
import Canon.Lemmas.Gauge.FlatLift

/-!
# Horizontal sections of a family of flat connections

Near an interior point of the base a smooth family of flat connections has horizontal sections that
depend smoothly on the parameter.

## Main results

* `PrincipalBundle.exists_isHorizontalSection_family`
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

universe u

noncomputable section

namespace PrincipalBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ N K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
  {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth J I I'}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Horizontal sections of a family.**  Near an interior point `x₀` of the base, in a chart there,
a smooth family of flat connections has horizontal sections which are translates of a given section
`σ` by a smooth map `T`. -/
theorem exists_isHorizontalSection_family
    {Θ : V → ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}
    (hΘ : ∀ v, Θ v ∈ P.flatConnections I I' hP)
    (hsm : ContMDiff (𝓘(ℝ, V).prod I'.tangent) 𝓘(ℝ, E) ∞
      fun z : V × TangentBundle I' P.E => @id E (Θ z.1 z.2.1 z.2.2))
    {σ : M → P.E} {U₀ : Set M} (hU₀ : IsOpen U₀) (hσ : ContMDiffOn J I' ∞ σ U₀)
    (hσp : ∀ y ∈ U₀, P.proj (σ y) = y) {x₀ : M} (hx₀ : x₀ ∈ U₀) (hint : J.IsInteriorPoint x₀) :
    ∃ (U : Set M) (T : V × N → G), x₀ ∈ U ∧ U ⊆ U₀ ∧ U ⊆ (chartAt K x₀).source ∧
      ContMDiff 𝓘(ℝ, V × N) I ∞ T ∧
      ∀ v, IsHorizontalSection J I' (Θ v) U fun y => op (T (v, extChartAt J x₀ y)) • σ y := by
  have : LieGroup I (minSmoothness ℝ 3) G := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact LieGroup.of_le (I := I) (n := ∞) (WithTop.coe_le_coe.2 le_top)
  set φ := extChartAt J x₀ with hφ
  have hA : φ.target ∩ φ.symm ⁻¹' U₀ ∈ 𝓝 (φ x₀) := by
    refine inter_mem ?_ ((continuousAt_extChartAt_symm x₀).preimage_mem_nhds
      (by rw [extChartAt_to_inv]; exact hU₀.mem_nhds hx₀))
    have h := extChartAt_target_mem_nhdsWithin (I := J) x₀
    rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)] at h
  obtain ⟨k, hk, hkA, hk1⟩ := exists_parameter_cutoff isOpen_interior
    (mem_interior_iff_mem_nhds.2 hA)
  obtain ⟨B, hB1, hB, hxB⟩ := mem_nhds_iff.1 hk1
  have hkA' : ∀ u, k u ∈ φ.target ∩ φ.symm ⁻¹' U₀ := fun u => interior_subset (hkA u)
  have hψ : ContMDiff 𝓘(ℝ, N) I' ∞ fun u => σ (φ.symm (k u)) :=
    (hσ.comp (contMDiffOn_extChartAt_symm x₀ |>.mono inter_subset_left) fun u hu =>
      hu.2).comp_contMDiff hk.contMDiff hkA'
  obtain ⟨T, hT, -, hhor⟩ := exists_horizontal_gauge (fun v => (hΘ v).1) hsm (fun v => (hΘ v).2) hψ
  set U := φ.source ∩ φ ⁻¹' B with hU
  have hUo : IsOpen U := isOpen_extChartAt_preimage' x₀ hB
  have hUk : ∀ y ∈ U, φ.symm (k (φ y)) = y := fun y hy => by
    rw [show k (φ y) = φ y from hB1 hy.2, φ.left_inv hy.1]
  have hφs : ContMDiffOn J 𝓘(ℝ, N) ∞ φ U :=
    (contMDiffOn_extChartAt (I := J) (n := ∞) (x := x₀)).mono fun y hy => by
      rw [← extChartAt_source J]
      exact hy.1
  have hF : ∀ v, ContMDiff 𝓘(ℝ, N) I' ∞ fun u => op (T (v, u)) • σ (φ.symm (k u)) := fun v =>
    hP.contMDiff_smul.comp (hψ.prodMk (hT.comp (contDiff_const.prodMk contDiff_id).contMDiff))
  have hUF : ∀ v, ∀ y ∈ U, op (T (v, φ y)) • σ y = op (T (v, φ y)) • σ (φ.symm (k (φ y))) :=
    fun v y hy => by rw [hUk y hy]
  refine ⟨U, T, ⟨mem_extChartAt_source x₀, hxB⟩, fun y hy => ?_, fun y hy => ?_, hT,
    fun v => ⟨hUo, ?_, fun y hy => ?_, fun y hy w => ?_⟩⟩
  · rw [← hUk y hy]
    exact (hkA' _).2
  · rw [← extChartAt_source J]
    exact hy.1
  · exact ((hF v).comp_contMDiffOn hφs).congr (hUF v)
  · rw [P.proj_smul, hσp y]
    rw [← hUk y hy]
    exact (hkA' _).2
  · have hev : (fun y => op (T (v, φ y)) • σ y) =ᶠ[𝓝 y]
        (fun u => op (T (v, u)) • σ (φ.symm (k u))) ∘ φ :=
      eventually_of_mem (hUo.mem_nhds hy) (hUF v)
    rw [hev.mfderiv_eq, mfderiv_comp y ((hF v).mdifferentiableAt (by simp))
      ((hφs.contMDiffAt (hUo.mem_nhds hy)).mdifferentiableAt (by simp))]
    exact (LieGroup.form_apply_foot_congr (Θ v) hev.eq_of_nhds _).trans (hhor v (φ y) _)

end PrincipalBundle
