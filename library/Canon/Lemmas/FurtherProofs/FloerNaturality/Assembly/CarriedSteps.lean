/-
The Heegaard moves of one based manifold carried along a based diffeomorphism.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.PushMoves
import Canon.Lemmas.FurtherProofs.FloerNaturality.Conjugation.CarriedMaps
import Canon.StatementNotions.StepMap

/-!
# Moves carried along a diffeomorphism

A based diffeomorphism carries an edge that is no deformation to such an edge.  The maps of the
carried moves are the carried maps.

## Main results

* `FurtherProofs.FloerNaturality.isStepMap_push`: the maps of moves.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis FloerAnalysis.FloerVertex StatementNotions

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X X' : BasedThreeManifold} {d : BasedDiffeomorphism X X'} {f : Flavour}
  {s : X.SpinClass} {s' : X'.SpinClass} {n n' : FloerVertex X f s}

/-- **The map of a move is carried to the map of a move.** -/
theorem isStepMap_push (hs : d.PushesForward s s')
    {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup} (hm : IsStepMap n n' m) :
    IsStepMap (n.push d hs) (n'.push d hs) (pushMap hs m) := by
  induction hm with
  | diffeomorphism φ hφ m hm =>
    obtain ⟨hss, h, ⟨hI, h1, h2, h3⟩, hi⟩ := hm
    exact .diffeomorphism (d.comp (φ.comp d.inv)) (hφ.conj d) _
      ⟨(hs.inv.comp hss).comp hs, h, ⟨hI.conj, h1, h2, h3⟩,
        inducesOnHomology_pushMap hs hi _ fun _ _ _ => rfl⟩
  | @continuation n J hJ m hm =>
    exact .continuation (n := n.push d hs) (J := J) (hJ := hJ) _ (IsContinuationEdgeMap.push hs hm)
  | @perturbation n n' hp h hh m hm =>
    exact .perturbation (n := n.push d hs) (n' := n'.push d hs)
      (areJoinedByRegularChoices_push hs hp) h hh.carried _
      (inducesOnHomology_pushMap hs hm _ fun _ _ _ => rfl)
  | upper σ m hm =>
    refine .upper (σ.push hs) _ ?_
    obtain ⟨G, hG, hG', hGm⟩ := hm
    refine ⟨G, hG, hG', fun J hJ => ?_⟩
    obtain ⟨hθ, hall⟩ := hGm J hJ
    refine ⟨hθ, fun θ hθ' T hT => ?_⟩
    obtain ⟨hex, G', h1, h2, h3⟩ := hall θ hθ' T hT
    exact ⟨hex, G', h1, h2, fun K hK =>
      inducesOnHomology_pushMap hs (h3 K hK) _ fun _ _ _ => rfl⟩
  | lower σ m hm =>
    refine .lower (σ.push hs) _ ?_
    obtain ⟨G, hG, hG', hGm⟩ := hm
    refine ⟨G, hG, hG', fun J hJ => ?_⟩
    obtain ⟨hθ, hall⟩ := hGm J hJ
    refine ⟨hθ, fun θ hθ' T hT => ?_⟩
    obtain ⟨hex, G', h1, h2, h3⟩ := hall θ hθ' T hT
    exact ⟨hex, G', h1, h2, fun K hK =>
      inducesOnHomology_pushMap hs (h3 K hK) _ fun _ _ _ => rfl⟩
  | @stabilisation n n' K hsa hgen ε J' hst hlong m hm =>
    exact .stabilisation (n := n.push d hs) (n' := n'.push d hs) (K.push d)
      (isAdmissibleFor_pushforwardDiagram hsa d.toDiffeomorph d.preserves hs) (hgen.push hs) ε J'
      hst.push (hlong.push hs) _ (IsStabilisationEdgeMap.push hs hm)
  | symm m _ ih =>
    have e : pushMap hs m.toLinearMap = (pushIso hs m).toLinearMap := rfl
    have e' : pushMap hs m.symm.toLinearMap = (pushIso hs m).symm.toLinearMap := rfl
    rw [e] at ih
    rw [e']
    exact .symm _ ih

end FurtherProofs.FloerNaturality

end
