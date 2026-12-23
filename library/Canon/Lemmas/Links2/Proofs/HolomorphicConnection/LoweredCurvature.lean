/-
The covariant derivative of the lowered curvature, in the proofs and officially.
-/
import Canon.Lemmas.RozanskyWitten.CovariantDerivative
import Canon.Published2.HolomorphicConnection.CovariantDerivative

/-!
# The covariant derivative of the lowered curvature

For a connection `Γ` on the holomorphic tangent bundle of a complex manifold with a holomorphic
symplectic form `σ`, the part of type `(1, 1)` of the curvature gives a form of type `(0, 1)` with
values in the covariant tensors of rank three, `RozanskyWitten.thetaForm σ Γ`.  The proofs compute
its covariant derivative in charts.

## Main results

* `Published2.Links.HolomorphicConnection.covariantDerivative_thetaForm`: the official covariant
  derivative, read in any chart, is the one of the proofs.
-/

open Manifold RozanskyWitten
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Published2.Links.HolomorphicConnection

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X]
  {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ}
  {Γ : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m}

/-- The official covariant derivative of the lowered curvature is at every point the one of the
proofs in the preferred chart there. -/
theorem covariantDerivative_thetaForm_eq (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) :
    Published2.HolomorphicConnection.covariantDerivative Γ hΓ (thetaForm σ Γ)
        (isSmoothTensorForm_thetaForm hσ hΓ) =
      oneTensorForm fun x => nablaInChart σ Γ hσ hΓ x (extChartAt 𝓘(ℂ, Coord m) x x) := by
  funext x
  have hx := mem_extChartAt_target (I := 𝓘(ℂ, Coord m)) x
  set z := extChartAt 𝓘(ℂ, Coord m) x x with hz
  have hθ := (contDiffAt_thetaInChart hσ hΓ hx).differentiableAt (by simp)
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Coord m)
    (F := CovariantTensor (Coord m) 3) (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap
  have e : ∀ y ∈ (extChartAt 𝓘(ℂ, Coord m) x).target,
      tensorFormInChart x (thetaForm σ Γ) y = L (thetaInChart σ Γ x y) := fun y hy => by
    rw [thetaForm_eq, tensorFormInChart_oneTensorForm _ hy, slotFormInChart_theta hΓ hy]
    rfl
  have hd : fderiv ℝ (tensorFormInChart x (thetaForm σ Γ)) z =
      L.comp (fderiv ℝ (thetaInChart σ Γ x) z) :=
    (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem
      ((isOpen_extChartAt_target (I := 𝓘(ℂ, Coord m)) x).mem_nhds hx) e)).trans
      (L.hasFDerivAt.comp z hθ.hasFDerivAt).fderiv
  have hP : thetaForm σ Γ x = L (thetaInChart σ Γ x z) := by
    rw [thetaForm_eq]
    rfl
  refine ContinuousAlternatingMap.ext (M := Coord m) fun u =>
    ContinuousMultilinearMap.ext fun v => ?_
  refine (HolomorphicConnection.derivativeAt_apply _ _ _ u v).trans ?_
  rw [hd, hP]
  change _ = nablaInChart σ Γ hσ hΓ x z (u 0) v
  rw [nablaInChart_apply hσ hΓ hx, nablaValue_apply, dholAt_apply, hz, christoffelInChart_self,
    ← hz, fderiv_clm_apply hθ (differentiableAt_const _)]
  simp [L, Fin.tail]

/-- **The covariant derivative of the lowered curvature.**  For every holomorphic symplectic form
and every connection on the holomorphic tangent bundle the official covariant derivative of the
lowered curvature, read in any chart, is the one of the proofs. -/
theorem covariantDerivative_thetaForm (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) :
    tensorFormInChart a (Published2.HolomorphicConnection.covariantDerivative Γ hΓ (thetaForm σ Γ)
        (isSmoothTensorForm_thetaForm hσ hΓ)) z =
      ContinuousAlternatingMap.ofSubsingleton ℝ (Coord m) (CovariantTensor (Coord m) 4) (0 : Fin 1)
        (nablaInChart σ Γ hσ hΓ a z) := by
  rw [covariantDerivative_thetaForm_eq hσ hΓ, tensorFormInChart_oneTensorForm _ hz,
    slotFormInChart_of_family (fun _ _ _ h u v => nablaInChart_eq_chartChange hσ hΓ h u v) hz]

end Published2.Links.HolomorphicConnection
