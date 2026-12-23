/-
The bivector of a holomorphic symplectic form and the curvature with lowered index.
-/
import Canon.Lemmas.RozanskyWitten.Bivector
import Canon.Lemmas.RozanskyWitten.Representatives
import Canon.Published2.RozanskyWitten.SymplecticTensors

/-!
# Tensors made from a holomorphic symplectic form

The proofs about Rozansky-Witten invariants compute with the components of the bivector `σ⁻¹` and of
the lowered curvature in a chart.

## Main results

* `Published2.Links.RozanskyWitten.inverseForm_apply`: the components of the bivector in a chart are
  the official ones.
* `Published2.Links.RozanskyWitten.tensorFormInChart_loweredCurvature`: the official lowered
  curvature, read in any chart, is the one of the proofs.
-/

open Manifold RozanskyWitten
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace Published2.Links.RozanskyWitten

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X]
  {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ}

/-- **The bivector of a holomorphic symplectic form.**  In every chart and at every point its
official components are those of the proofs. -/
theorem inverseForm_apply (hσ : IsNondegenerateHolomorphicTwoForm σ) (a : X) (z : Coord m)
    (i j : Fin m) :
    Published2.RozanskyWitten.inverseForm σ hσ a z i j = bivectorInChart σ a z i j :=
  rfl

/-- **The lowered curvature.**  For every connection on the holomorphic tangent bundle and every
2-form the official curvature with lowered index, read in any chart, is the one-form that the proofs
use there. -/
theorem tensorFormInChart_loweredCurvature {Γ : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m}
    (hΓ : IsConnectionOneZero Γ) {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) :
    tensorFormInChart a (Published2.RozanskyWitten.loweredCurvature σ Γ hΓ) z =
      ContinuousAlternatingMap.ofSubsingleton ℝ (Coord m) (CovariantTensor (Coord m) 3) (0 : Fin 1)
        (thetaInChart σ Γ a z) := by
  rw [Published2.RozanskyWitten.loweredCurvature, thetaForm_eq,
    tensorFormInChart_oneTensorForm _ hz, slotFormInChart_theta hΓ hz]

end Published2.Links.RozanskyWitten
