import Canon.Bridge.Proofs.BarNatan.StepData
import Canon.Lemmas.Links3.Proofs.Khovanov.MoveMap
import Canon.Lemmas.Links3.Proofs.Khovanov.ReadingIsotopy
import Canon.Published3.Khovanov.StepMap

/-!
# The chain maps of the steps of a movie

In the proofs a step of a movie comes in a given form, with a chain map for that form.  Between
planar diagrams this chain map is an official one of the same kind of step.  The file `OfficialStep`
shows the converse: up to isotopies of the diagrams and a sign, every official chain map of a step
induces the same map of homology as one of these.

## Main results

* `Published3.Links.StepMap.isStepMap`: the chain maps of the steps of a movie.
-/

noncomputable section

open Canon.LinkHomology KhovanovB Diagram Diagram.PD

namespace Published3.Links

variable {R : Type*} [CommRing R] {D D' : Canon.LinkDiagram}

/-- The directions that an official code takes over from a diagram that it is read as. -/
def CodeReading.orientation {P : PD} (ρ : CodeReading P D.toUnorientedDiagram) : P.Orientation where
  out d := D.isOutgoing (ρ.slot d)
  out_edge d := (congrArg D.isOutgoing (ρ.edge_eq d).symm).trans (D.isOutgoing_edge _)
  out_opp d := D.isOutgoing_opposite (ρ.slot d)
  loopDir _ := true

/-- **The chain maps of the steps of a movie** in the sense of the proofs are official chain maps of
steps of the same kind. -/
theorem StepMap.isStepMap (hD : D.IsPlanar) (hD' : D'.IsPlanar) {step : MovieStep D D'}
    {φ : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R)} (h : step.IsStepMap R φ) :
    Khovanov.IsStepMap R step.codeKind (MarkedMoves.ofPlanar D hD) (MarkedMoves.ofPlanar D' hD')
      (Khovanov.chainsEquiv R D' hD' ∘ₗ φ ∘ₗ (Khovanov.chainsEquiv R D hD).symm) := by
  change Khovanov.IsStepMap R _ ⟨_, ofLinkOrientation D hD⟩ ⟨_, ofLinkOrientation D' hD'⟩
    ((Khovanov.chainsEquiv R D hD).arrowCongr (Khovanov.chainsEquiv R D' hD') φ)
  cases step with
  | relabel M =>
    obtain rfl : φ = relabelChains R M := h
    rw [relabelChains_agreement]
    refine .isotopy _ ⟨fun c i => ?_, fun _ => rfl⟩
    refine (congrArg (fun j : Fin 4 => D'.isOutgoing (M.crossing c, j)) (add_zero i)).trans ?_
    exact congrArg (fun p => (![false, p, true, !p] : Fin 4 → Bool) i) (M.isPositive_eq c)
  | move m => exact .move (MoveMap.isMoveMap hD hD' h)
  | unmove m => exact .inverseMove (MoveMap.isInverseMoveMap hD' hD h)
  | birth =>
    obtain rfl : φ = birthChains R D := h
    have h1 : (Khovanov.chainsEquiv R D hD).arrowCongr (Khovanov.chainsEquiv R D.addCircle hD')
        (birthChains R D) = birthMap R (ofUnoriented D.toUnorientedDiagram hD) := by
      refine LinearMap.ext fun w => ?_
      obtain ⟨v, rfl⟩ := (Khovanov.chainsEquiv R D hD).surjective w
      rw [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply]
      exact birthChains_agreement D hD R v
    rw [h1]
    exact .birth _ _ _ rfl fun _ _ _ => rfl
  | death =>
    obtain rfl : φ = deathChains R D' := h
    have h1 : (Khovanov.chainsEquiv R D'.addCircle hD).arrowCongr (Khovanov.chainsEquiv R D' hD')
        (deathChains R D') = deathMap R (ofUnoriented D'.toUnorientedDiagram hD') := by
      refine LinearMap.ext fun w => ?_
      obtain ⟨v, rfl⟩ := (Khovanov.chainsEquiv R D'.addCircle hD).surjective w
      rw [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_apply_apply]
      exact Khovanov.deathChains_agreement D' hD' R v
    rw [h1]
    exact .death _ (ofLinkOrientation D' hD') (ofLinkOrientation D'.addCircle hD) rfl
      fun _ _ _ => rfl
  | saddle _ b =>
    obtain rfl : φ = saddleChains R 0 0 b := h
    obtain ⟨Q, c, ρ₀, ρ₁, H⟩ := exists_isBandCrossing hD b
    rw [saddleChains_eq_comp H hD hD']
    refine .conj (X := ⟨_, ρ₀.orientation⟩) (Y := ⟨_, ρ₁.orientation⟩) _ _
      ⟨fun c i => ?_, fun _ => rfl⟩ ⟨fun c i => ?_, fun _ => rfl⟩
      (.saddle Q c ρ₀.orientation ρ₁.orientation (fun k i => ?_) fun _ => rfl)
    · refine (congrArg (fun j : Fin 4 => D.isOutgoing (ρ₀.crossing (ρ₀.crossing.symm c), j))
        (add_zero i)).trans ?_
      exact congrArg (fun k => D.isOutgoing (k, i)) (ρ₀.crossing.apply_symm_apply c)
    · exact congrArg (fun j : Fin 4 => (D.saddle b).isOutgoing (ρ₁.crossing c, j)) (add_zero i)
    · exact congrArg (fun k => D.isOutgoing (k, i)) (H.crossing_eq k)

end Published3.Links
