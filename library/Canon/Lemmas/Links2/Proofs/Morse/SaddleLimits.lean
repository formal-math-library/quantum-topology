/-
The points of a level whose orbits tend to a saddle: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.Morse.FlowLimits
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.BandLevels
import Canon.Published2.Morse.StableManifold

/-!
# The points of a level whose orbits tend to a saddle

For the flow of a field with saddles the proofs collect the parameters of a level from which the
orbits tend to one of the saddles as time grows, and those to which orbits come from one of them.
These are the parameters of the points on the official stable manifolds, or unstable manifolds, of
the saddles.

## Main results

* `Published2.Links.Morse.saddleLimitSet_atTop`: the stable manifolds.
* `Published2.Links.Morse.saddleLimitSet_atBot`: the unstable manifolds.
-/

open Set Filter Published2.Morse
open scoped Manifold ContDiff Topology

namespace Published2.Links.Morse

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] {F : X → ℝ} {V : X → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → X → X}
  (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 4) X))
  (hφ : Canon.IsFlowOf φ V) {κ : Type*} (S : κ → Canon.SaddleData F V) {Y : Type} (κ₀ : Y → X)
include hV hφ

/-- The parameters of the points whose orbits tend to a saddle as time grows are those of the points
on the official stable manifolds of the saddles, for the flow of a smooth field. -/
theorem saddleLimitSet_atTop : Canon.saddleLimitSet φ S κ₀ atTop =
    κ₀ ⁻¹' ⋃ i, stableManifold (I := 𝓡 4) V (S i).point := by
  ext y
  simp only [mem_preimage, mem_iUnion, mem_stableManifold_iff_tendsto (hV.of_le (by simp))
    hφ.map_zero hφ.isIntegralCurve]
  rfl

/-- The parameters of the points whose orbits come from a saddle are those of the points on the
official unstable manifolds of the saddles, for the flow of a smooth field. -/
theorem saddleLimitSet_atBot : Canon.saddleLimitSet φ S κ₀ atBot =
    κ₀ ⁻¹' ⋃ i, unstableManifold (I := 𝓡 4) V (S i).point := by
  ext y
  simp only [mem_preimage, mem_iUnion, mem_unstableManifold_iff_tendsto (hV.of_le (by simp))
    hφ.map_zero hφ.isIntegralCurve]
  rfl

end Published2.Links.Morse
