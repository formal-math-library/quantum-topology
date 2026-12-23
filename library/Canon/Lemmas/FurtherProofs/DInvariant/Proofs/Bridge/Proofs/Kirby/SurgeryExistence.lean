import Canon.Bordism.Category
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Surgery.Converse
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Kirby.SurgeryExamples

/-!
# Every manifold is a surgery

The theorem of Lickorish and Wallace in the terms of `Kirby.IsSurgery`: a closed connected oriented
3-manifold is the result of surgery on a framed link of space.

## Main results

* `FurtherProofs.DInvariant.Aarhus.exists_isSurgery`
-/

noncomputable section

open scoped Manifold ContDiff

open Metric

namespace FurtherProofs.DInvariant.Aarhus

open FurtherProofs.DInvariant

/-- Every closed connected oriented manifold is the result of surgery on a framed link of
space. -/
theorem exists_isSurgery (M : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier] :
    ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
      Kirby.IsSurgery L.toSphere M.carrier M.orientation := by
  obtain ⟨F, N, hN, hMN⟩ := Canon.lickorish_wallace_proved
    { carrier := M.carrier, orientation := M.orientation.toOther }
  obtain ⟨e, he⟩ := hMN.symm
  have : ConnectedSpace N.carrier := e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨f, hf⟩ := Canon.exists_diffeomorph_of_homeomorph _ _ e he
  refine ⟨F.numComponents, Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _),
    (hN.isSurgery_ofPeriodOne (Equiv.refl _)).of_diffeomorphic
      ⟨f, (Manifold.Orientation.preserves_toOther_iff _ _ f).1 ?_⟩⟩
  rwa [Manifold.Orientation.toOther_ofOther]

end FurtherProofs.DInvariant.Aarhus
