import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Gauge.AsymptoticExpansion.Proofs.Semiclassical.Surgery.LayeredWord
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryFrame.Gluing
import Canon.Topology.ThreeManifold.Moise.Proofs.Smooth.Family

/-!
# Three-manifolds are parallelisable

A closed connected oriented three-manifold is the result of a surgery on a link in the three-sphere,
and so has a continuous coframe.

## Main results

* `FurtherProofs.DInvariant.SurgeryFrame.exists_coframe`
-/

open Set Filter Function

open scoped Manifold Topology ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.SurgeryFrame

/-- **Stiefel's theorem.**  A closed connected oriented three-manifold has a coframe.

Route: by the theorem of Lickorish and Wallace the manifold is the result of surgery on a link.  The
exterior of the link has the coframe of the three-sphere, turned along a characteristic sublink; it
extends over the new solid tori (`exists_coframe_of_isSurgeryGluing`). -/
theorem exists_coframe (M : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier] :
    ∃ A : (x : M.carrier) → TangentSpace (𝓡 3) x →ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ x, Bijective (A x)) ∧
        Continuous fun v : TangentBundle (𝓡 3) M.carrier => A v.proj v.2 := by
  obtain ⟨F, N, ⟨L, -, τ, ψ, σ, -, hg⟩, e, he⟩ := Canon.lickorish_wallace_proved M.toOther
  have : ConnectedSpace M.toOther.carrier := ‹ConnectedSpace M.carrier›
  have : ConnectedSpace N.carrier := e.surjective.connectedSpace e.continuous
  obtain ⟨f, -⟩ := Canon.exists_diffeomorph_of_homeomorph _ _ e he
  obtain ⟨A, hA, hAc⟩ := exists_coframe_of_isSurgeryGluing hg
  let B : M.carrier → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun x =>
    (coords.symm : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp ((A (f x)).comp
      (mfderiv (𝓡 3) (𝓡 3) f x))
  have hB : ∀ x, Injective (B x) := fun x => coords.symm.injective.comp
    ((hA _).comp (f.mfderivToContinuousLinearEquiv (by simp) x).injective)
  exact ⟨fun x => (B x).toLinearMap, fun x => ⟨hB x,
    (LinearMap.injective_iff_surjective (f := (B x).toLinearMap)).1 (hB x)⟩,
    coords.symm.continuous.comp (hAc.comp (f.contMDiff.continuous_tangentMap (by simp)))⟩

end FurtherProofs.DInvariant.SurgeryFrame
