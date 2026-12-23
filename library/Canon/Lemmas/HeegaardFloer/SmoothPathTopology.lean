/-
The topology on paths of endomorphisms and the topology of smooth functions with compact support.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn

/-!
# The `C^∞` topology on paths and the topology of smooth functions

On a vector space `E` a smooth function `f` of `s` and `x`, with values in the endomorphisms of
`E`, is a path `J_s(x) = f (s, x)`.  For the functions supported in a compact subset of
`[0, 1] × E`, the `C^∞` topology on these paths is the topology that Mathlib puts on the
functions (`HeegaardFloer.induced_smoothPathTopology`).
-/

open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology Distributions

namespace HeegaardFloer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a vector space, with its one chart, the coefficients of a path are its values. -/
theorem pathInChart_self_model (J : EndomorphismPath 𝓘(ℝ, E) E) (x₀ : E) :
    pathInChart 𝓘(ℝ, E) J x₀ = fun p => J p.1 p.2 := by
  funext p
  have h₁ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) p.2 = .id ℝ E := by
    rw [extChartAt_model_space_eq_id]
    exact mfderiv_id
  have h₂ : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm univ p.2 = .id ℝ E := by
    rw [extChartAt_model_space_eq_id, mfderivWithin_univ]
    exact mfderiv_id
  have h₃ : (extChartAt 𝓘(ℝ, E) x₀).symm p.2 = p.2 := by
    rw [extChartAt_model_space_eq_id]
    rfl
  simp only [pathInChart, modelWithCornersSelf_coe, range_id]
  rw [h₃]
  exact congrArg₂ (fun a b : E →L[ℝ] E => a.comp ((J p.1 p.2 : E →L[ℝ] E).comp b)) h₁ h₂

/-- The `C^∞` topology on paths is the topology of uniform convergence with all derivatives: on
the smooth functions `f` on `ℝ × E` that vanish outside a compact subset `K` of `[0, 1] × E`,
with values in the endomorphisms of `E`, it induces, through the paths `J_s(x) = f (s, x)`, the
topology that Mathlib puts on the space of these functions. -/
theorem induced_smoothPathTopology {K : Compacts (ℝ × E)}
    (hK : (K : Set (ℝ × E)) ⊆ Icc 0 1 ×ˢ univ) :
    (smoothPathTopology 𝓘(ℝ, E)).induced
        (fun f : 𝓓_{K}(ℝ × E, E →L[ℝ] E) =>
          ((fun s x => f (s, x)) : EndomorphismPath 𝓘(ℝ, E) E)) =
      ContDiffMapSupportedIn.topologicalSpace := by
  set P : 𝓓_{K}(ℝ × E, E →L[ℝ] E) → EndomorphismPath 𝓘(ℝ, E) E := fun f s x => f (s, x)
  have hS : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set E)) :=
    (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  have ht (x₀ : E) : (extChartAt 𝓘(ℝ, E) x₀).target = univ := by
    rw [extChartAt_model_space_eq_id]
    rfl
  have hp (f : 𝓓_{K}(ℝ × E, E →L[ℝ] E)) (x₀ : E) : pathInChart 𝓘(ℝ, E) (P f) x₀ = f :=
    pathInChart_self_model _ x₀
  have hd (f : 𝓓_{K}(ℝ × E, E →L[ℝ] E)) (x₀ : E) (k : ℕ) :
      EqOn (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ k f)
        (iteratedFDerivWithin ℝ k (pathInChart 𝓘(ℝ, E) (P f) x₀)
          (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)) (Icc (0 : ℝ) 1 ×ˢ univ) := by
    intro p h
    rw [hp, ht, ContDiffMapSupportedIn.structureMapCLM_top_apply]
    exact (iteratedFDerivWithin_eq_iteratedFDeriv hS
      (f.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt h).symm
  apply le_antisymm
  · let _ := (smoothPathTopology 𝓘(ℝ, E)).induced P
    have hc : Continuous P := continuous_induced_dom
    refine continuous_id_iff_le.1
      ((ContDiffMapSupportedIn.continuous_iff_comp _).2 fun k => continuous_iff_continuousAt.2 ?_)
    intro f
    refine BoundedContinuousFunction.tendsto_iff_tendstoUniformly.2 ?_
    have hu : Continuous fun J : EndomorphismPath 𝓘(ℝ, E) E => UniformOnFun.ofFun
        {L | IsCompact L ∧ L ⊆ Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) (0 : E)).target}
        (iteratedFDerivWithin ℝ k (pathInChart 𝓘(ℝ, E) J 0)
          (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) (0 : E)).target)) :=
      continuous_iInf_dom (i := (0 : E)) (continuous_iInf_dom (i := k) continuous_induced_dom)
    have h := UniformOnFun.tendsto_iff_tendstoUniformlyOn.1 ((hu.comp hc).tendsto f) K
      ⟨K.isCompact, by rwa [ht]⟩
    rw [Metric.tendstoUniformlyOn_iff] at h
    refine Metric.tendstoUniformly_iff.2 fun ε hε => (h ε hε).mono fun g hg p => ?_
    by_cases hpK : p ∈ K
    · exact (congrArg₂ dist (hd f 0 k (hK hpK)) (hd g 0 k (hK hpK))).trans_lt (hg p hpK)
    · simpa [f.iteratedFDeriv_zero_on_compl hpK, g.iteratedFDeriv_zero_on_compl hpK] using hε
  · refine continuous_iff_le_induced.1 (continuous_iInf_rng.2 fun x₀ => continuous_iInf_rng.2
      fun k => continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun f =>
        UniformOnFun.tendsto_iff_tendstoUniformlyOn.2 fun L hL => ?_))
    have hL' : L ⊆ Icc (0 : ℝ) 1 ×ˢ univ := by
      rw [← ht x₀]
      exact hL.2
    have h := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1
      ((ContDiffMapSupportedIn.structureMapCLM (E := ℝ × E) (F := E →L[ℝ] E) (K := K) ℝ ⊤
        k).continuous.tendsto f)
    exact (h.tendstoUniformlyOn.congr (Eventually.of_forall fun g =>
      (hd g x₀ k).mono hL')).congr_right ((hd f x₀ k).mono hL')

end HeegaardFloer
