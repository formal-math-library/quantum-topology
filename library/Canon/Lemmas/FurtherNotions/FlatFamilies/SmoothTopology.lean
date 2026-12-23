/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FloerAnalysis.TR.PathFamily
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Manifold.SmoothFormTopology

/-!
# Smooth families of one-forms are continuous in the smooth topology

A family of one-forms whose values on tangent vectors depend smoothly on the parameter and the
vector together is a continuous map to the forms with the smooth topology.

## Main results

* `Manifold.contDiffOn_formInChartB_family`: the family read in a chart.
* `Manifold.continuous_family`: continuity.
-/

open Bundle Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {γ : V → ∀ x : M, TangentSpace I x →L[ℝ] F}

/-- A smooth family of one-forms is, in a chart, smooth in the parameter and the point. -/
theorem contDiffOn_formInChartB_family (hγ : ContMDiff (𝓘(ℝ, V).prod I.tangent) 𝓘(ℝ, F) ∞
      fun z : V × TangentBundle I M => γ z.1 z.2.1 z.2.2) (x₀ : M) :
    ContDiffOn ℝ ∞ (fun z : V × E => formInChartB I x₀
      (fun x => .ofSubsingleton ℝ (TangentSpace I x) F (0 : Fin 1) (γ z.1 x)) z.2)
      (univ ×ˢ (extChartAt I x₀).target) := by
  set φ := extChartAt I x₀
  have hu : UniqueDiffOn ℝ φ.target := uniqueDiffOn_extChartAt_target x₀
  let A : V × E → E →L[ℝ] F := fun z =>
    (γ z.1 (φ.symm z.2) : E →L[ℝ] F) ∘L tangentCoordChange I x₀ (φ.symm z.2) (φ.symm z.2)
  suffices hA : ContDiffOn ℝ ∞ A (univ ×ˢ φ.target) from
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F)
      (0 : Fin 1)).toContinuousLinearEquiv.contDiff.comp_contDiffOn hA
  refine contDiffOn_clm_apply.2 fun w => ?_
  have h1 : ContMDiffOn 𝓘(ℝ, E) I.tangent ∞ (fun y => tangentMapWithin 𝓘(ℝ, E) I φ.symm φ.target
      (⟨y, w⟩ : TangentBundle 𝓘(ℝ, E) E)) φ.target :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      (uniqueMDiffOn_iff_uniqueDiffOn.2 hu)).comp
      ((contMDiff_vectorSpace_iff_contDiff (V := fun _ : E => w)).2 contDiff_const).contMDiffOn
      fun y hy => hy
  have h2 : ContMDiffOn (𝓘(ℝ, V).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (fun z : V × E => A z w)
      (univ ×ˢ φ.target) := by
    refine (hγ.comp_contMDiffOn (contMDiffOn_fst.prodMk (h1.comp contMDiffOn_snd
      fun z hz => hz.2))).congr fun z hz => ?_
    have e := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) (x₀ := x₀)
      (x := φ.symm z.2) (by rw [← extChartAt_source I]; exact φ.map_target hz.2)
    rw [φ.right_inv hz.2, ← mfderivWithin_congr_set
      (extChartAt_target_eventuallyEq_of_mem hz.2)] at e
    exact congrArg (fun L : E →L[ℝ] E => (γ z.1 (φ.symm z.2) : E →L[ℝ] F) (L w)) e.symm
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
  exact contMDiffOn_iff_contDiffOn.1 h2

/-- **Continuity.**  A smooth family of one-forms is continuous in the smooth topology. -/
theorem continuous_family (hγ : ContMDiff (𝓘(ℝ, V).prod I.tangent) 𝓘(ℝ, F) ∞
      fun z : V × TangentBundle I M => γ z.1 z.2.1 z.2.2) :
    Continuous[_, smoothFormTopology I M F 1] fun v x =>
      .ofSubsingleton ℝ (TangentSpace I x) F (0 : Fin 1) (γ v x) := by
  refine continuous_iInf_rng.2 fun x₀ => continuous_iInf_rng.2 fun j => continuous_induced_rng.2 ?_
  refine continuous_iff_continuousAt.2 fun v => UniformOnFun.tendsto_iff_tendstoUniformlyOn.2
    fun K hK => ?_
  rw [← nhdsWithin_univ]
  exact FloerAnalysis.tendstoUniformlyOn_iteratedFDerivWithin_section isOpen_univ
    (uniqueDiffOn_extChartAt_target x₀) (contDiffOn_formInChartB_family hγ x₀) j (mem_univ v)
    hK.1 hK.2

end Manifold
