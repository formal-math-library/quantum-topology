/-
Lemmas of `EdgeFlow`, with lighter imports.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# The flow at the edge of a side

The lemmas of `Bridge.Proofs.Sutured.IsolatedFlow.EdgeFlow` that the proofs of the Floer groups use.

## Main results

* `Canon.Sutured.contMDiff_rateAlong'`
-/

noncomputable section

open Set Filter Function Topology

open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The rate of a smooth function along a smooth field is smooth. -/
theorem contMDiff_rateAlong' {X : N → EuclideanSpace ℝ (Fin 3)} {u : N → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (rateAlong X u) := by
  have h1 := (hu.contMDiff_tangentMap (m := ∞) (by simp)).comp hX
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      fun x => (tangentMap (𝓡 3) 𝓘(ℝ, ℝ) u ⟨x, X x⟩).2 :=
    contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) |>.comp h1
  exact h2

end Canon.Sutured

end
