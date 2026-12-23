/-
Values of paths and fields of endomorphisms depend continuously on them.
-/
import Canon.Lemmas.FloerAnalysis.TR.PathFamily

/-!
# Values of paths

In the `C^∞` topology on the paths of endomorphisms of the tangent spaces, the endomorphism `J_s(x)`
depends continuously on the path `J`, for every time `s` of the unit interval and every point `x`.
Constant paths give the same for fields.

## Main results

* `HeegaardFloer.continuous_pathValue`: the continuity.
* `HeegaardFloer.continuous_fieldValue`: the same for one field of endomorphisms.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer.PathCoefficients

namespace HeegaardFloer

/-- The value of a path at a time and a point depends continuously on the path. -/
theorem continuous_pathValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*}
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (x : X) : Continuous fun J : EndomorphismPath 𝓘(ℝ, E) X => (J s x : E →L[ℝ] E) := by
  set S := Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x).target
  set p : ℝ × E := (s, extChartAt 𝓘(ℝ, E) x x)
  have hp : p ∈ S := ⟨hs, mem_extChartAt_target x⟩
  have h := (UniformOnFun.uniformContinuous_eval_of_mem (β := ContinuousMultilinearMap ℝ
    (fun _ : Fin 0 => ℝ × E) (E →L[ℝ] E)) (𝔖 := {K | IsCompact K ∧ K ⊆ S}) (mem_singleton p)
    ⟨isCompact_singleton, singleton_subset_iff.2 hp⟩).continuous.comp
      (continuous_iInf_dom (i := x) (continuous_iInf_dom (i := 0) continuous_induced_dom) :
        Continuous fun J : EndomorphismPath 𝓘(ℝ, E) X => UniformOnFun.ofFun {K | IsCompact K ∧ K ⊆ S}
          (iteratedFDerivWithin ℝ 0 (pathInChart 𝓘(ℝ, E) J x) S))
  exact ((continuous_eval_const 0).comp h).congr fun J =>
    ((iteratedFDerivWithin_zero_apply (F := E →L[ℝ] E) (s := S) 0).trans
      (congrFun (FloerAnalysis.pathInChart_eq_coefficients J x) p)).trans (coefficients_self J s x)

/-- The value of a field of endomorphisms at a tangent vector depends continuously on the field. -/
theorem continuous_fieldValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*}
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] (x : X) (v : E) :
    Continuous fun F : EndomorphismField 𝓘(ℝ, E) X => (F x v : E) := by
  have h : Continuous (X := EndomorphismField 𝓘(ℝ, E) X) (Y := EndomorphismPath 𝓘(ℝ, E) X)
      fun F _ => F := continuous_induced_dom
  have h' : Continuous fun F : EndomorphismField 𝓘(ℝ, E) X => (F x : E →L[ℝ] E) :=
    (continuous_pathValue (left_mem_Icc.2 zero_le_one) x).comp h
  exact (ContinuousLinearMap.apply ℝ E v).continuous.comp h'

end HeegaardFloer
