/-
Continuous coframes of closed connected oriented three-manifolds.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.Gluing

/-!
# Three-manifolds are parallelisable

A closed connected oriented three-manifold is the result of a surgery on a link in the three-sphere,
and so has a continuous coframe.

## Main results

* `FurtherProofs.SurgeryFrame.exists_coframe`
-/

open Set Filter Function
open scoped Manifold Topology ContDiff

noncomputable section

namespace FurtherProofs.SurgeryFrame

/-- **Stiefel's theorem.**  A closed connected oriented three-manifold has a coframe.

Route: the manifold is the result of surgery on a link (`CGP.exists_surgeryGluing_curves`).  The
exterior of the link has the coframe of the three-sphere, turned along a characteristic sublink; it
extends over the new solid tori (`exists_coframe_of_isSurgeryGluing`). -/
theorem exists_coframe (M : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier] :
    ∃ A : (x : M.carrier) → TangentSpace (𝓡 3) x →ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ x, Bijective (A x)) ∧
        Continuous fun v : TangentBundle (𝓡 3) M.carrier => A v.proj v.2 := by
  have : ConnectedSpace M.toOther.carrier := ‹ConnectedSpace M.carrier›
  obtain ⟨L, τ, ψ, σ, -, -, hg, -⟩ := CGP.exists_surgeryGluing_curves M.toOther
  obtain ⟨A, hA, hAc⟩ := exists_coframe_of_isSurgeryGluing hg
  let B : M.carrier → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun x =>
    (coords.symm : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp (A x)
  have hB : ∀ x, Injective (B x) := fun x => coords.symm.injective.comp (hA x)
  exact ⟨fun x => (B x).toLinearMap, fun x => ⟨hB x,
    (LinearMap.injective_iff_surjective (f := (B x).toLinearMap)).1 (hB x)⟩,
    coords.symm.continuous.comp hAc⟩

end FurtherProofs.SurgeryFrame
