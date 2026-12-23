import Canon.Lemmas.Links3.Khovanov.IsotopyMap
import Canon.Lemmas.Links3.Proofs.Khovanov.BigonIsotopy
import Canon.Lemmas.Links3.Proofs.Khovanov.StandardMoves

/-!
# The second Reidemeister move as an official move

The proofs give the chain map of a second Reidemeister move between planar diagrams by a relation
between chains of the two diagrams.  Up to isotopies of the two diagrams, which are relabellings of
their official codes, the move is an official one in standard position, and chains that correspond
under the official move are in the relation of the proofs.

## Main results

* `Published3.Links.BigonMove.exists_isMove`: the official move.
-/

noncomputable section

namespace Published3.Links.BigonMove

open Canon.LinkHomology KhovanovB Diagram Diagram.PD BigonMap BigonIsotopy IsotopyMap MarkedMoves
open Canon (LinkDiagram)
open Published3.Khovanov (CodeIsotopy IsMove KeepsDirections isotopyMap)

variable {R : Type*} [CommRing R] {D D' : LinkDiagram}

/-- The pairs of crossings in the opposite order, for a bijection that reverses the order. -/
theorem inversions_finCongr {m n : ℕ} (h : m = n) (s : Fin m → Bool) :
    CubeRelabel.inversions ((finCongr h).trans Fin.revPerm) s = (trueSet s).card.choose 2 := by
  subst h
  exact ReversedCode.inversions_revPerm s

/-- A chain carried along an isotopy that reverses the order of the crossings. -/
theorem eq_of_isotopyMap_eq {P : PD} {hD : D.IsPlanar}
    {φ : CodeIsotopy P (ofUnoriented D.toUnorientedDiagram hD)}
    (hφ : ∀ s, CubeRelabel.inversions φ.crossing s = (trueSet s).card.choose 2)
    {z : EnhancedState P → R} {v : KhovanovGenerator D.toUnorientedDiagram → R}
    (h : isotopyMap R φ z = Khovanov.chainsEquiv R D hD v) {S : EnhancedState P}
    {T : EnhancedState (ofUnoriented D.toUnorientedDiagram hD)} (hST : φ.Carries S T) :
    z S = v (generatorEquiv _ hD T) := by
  have hcard : (trueSet S.state).card = (trueSet T.state).card :=
    Finset.card_equiv φ.crossing fun c => by
      rw [EnhancedState.mem_trueSet, EnhancedState.mem_trueSet, hST.1]
  have hsign : CubeRelabel.reorderSign φ.crossing S.state = stateTwist _ hD T := by
    rw [CubeRelabel.reorderSign, hφ, hcard]
    rfl
  have hT := congrFun h T
  rw [isotopyMap_apply hST, Khovanov.chainsEquiv_apply, hsign] at hT
  have := congrArg ((stateTwist _ hD T : R) * ·) hT
  simpa only [← mul_assoc, Khovanov.cast_stateTwist_mul_self, one_mul] using this

variable (M : ReidemeisterTwoData D D') (hD : D.IsPlanar) (hD' : D'.IsPlanar)

/-- The directions of the smaller diagram, on the code with the bigon undone. -/
def directions : (small M hD').Orientation where
  out x := D.isOutgoing (crossing M hD' x.1, x.2)
  out_edge x := by
    rw [← D.isOutgoing_edge]
    exact congrArg D.isOutgoing (edge_eq M hD' x).symm
  out_opp x := D.isOutgoing_opposite (crossing M hD' x.1, x.2)
  loopDir _ := true

include hD in
/-- The negative crossings are those of the smaller diagram. -/
theorem card_sign_directions :
    (Finset.univ.filter fun k => (small M hD').sign (directions M hD') k = -1).card =
      D.numNegative := by
  rw [← card_sign_eq_neg_one_ofLinkOrientation D hD]
  refine Finset.card_equiv (crossing M hD') fun k => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- The chains of the smaller diagram on the code with the bigon undone. -/
theorem isotopyMap_smallGenerators (v : KhovanovGenerator D.toUnorientedDiagram → R) :
    isotopyMap R (isotopy M hD' hD) (fun S => v (smallGenerators M hD' S)) =
      Khovanov.chainsEquiv R D hD v := by
  obtain ⟨z, hz⟩ := (Published3.Khovanov.bijective_isotopyMap (isotopy M hD' hD)).2
    (Khovanov.chainsEquiv R D hD v)
  refine (congrArg _ (funext fun S => ?_)).trans hz
  have hS := (generatorEquiv _ hD).apply_symm_apply (smallGenerators M hD' S)
  exact ((eq_of_isotopyMap_eq (fun s => inversions_finCongr _ s) hz (carries hD hS)).trans
    (congrArg v hS)).symm

omit M hD in
/-- The chains of the larger diagram on the code with the crossings in the opposite order. -/
theorem isotopyMap_generators (w : KhovanovGenerator D'.toUnorientedDiagram → R) :
    isotopyMap R (ofIsIsoVia (ReversedCode.isIsoVia D'.toUnorientedDiagram hD').symm)
      (fun S => w (ReversedCode.generators _ hD' S)) = Khovanov.chainsEquiv R D' hD' w := by
  have h := ReversedCode.isIsoVia D'.toUnorientedDiagram hD'
  obtain ⟨u, hu⟩ := (Published3.Khovanov.bijective_isotopyMap (ofIsIsoVia h.symm)).2
    (Khovanov.chainsEquiv R D' hD' w)
  refine (congrArg _ (funext fun S => ?_)).trans hu
  obtain ⟨T, rfl⟩ := (EnhancedState.isoEquiv h).surjective S
  refine ((eq_of_isotopyMap_eq (fun s => ReversedCode.inversions_revPerm s) hu
    (carries_symm h (carries_isoEquiv h T))).trans (congrArg w ?_)).symm
  exact (congrArg (generatorEquiv _ hD') ((EnhancedState.isoEquiv h).symm_apply_apply T)).symm

/-- **The second Reidemeister move.** -/
theorem exists_isMove : ∃ ρ, IsMove R (ofPlanar D hD) (ofPlanar D' hD') ρ ∧ ∀ v w,
    ρ (Khovanov.chainsEquiv R D hD v) (Khovanov.chainsEquiv R D' hD' w) →
      M.Corresponds R v w := by
  have h := ReversedCode.isIsoVia D'.toUnorientedDiagram hD'
  refine ⟨_, .isotopy (X := ⟨_, directions M hD'⟩)
    (Y := ⟨_, ReversedCode.directions D' hD'⟩) (isotopy M hD' hD) (ofIsIsoVia h.symm)
    ⟨fun c i => ?_, fun _ => rfl⟩ ⟨fun c i => ?_, fun _ => rfl⟩
    (.standard (.bigon (isBigon M hD') _ _ (fun k i => ?_) fun _ _ _ => rfl)), ?_⟩
  · exact congrArg (fun j => D.isOutgoing (crossing M hD' c, j)) (add_zero i)
  · exact congrArg (fun j => D'.isOutgoing (Fin.rev c, j))
      ((congrArg (i + ·) neg_zero).trans (add_zero i))
  · refine Eq.trans (congrArg (fun c => D'.isOutgoing (Fin.rev c, i)) (skip_skip M hD' k)) ?_
    rw [Fin.rev_rev]
    exact (StandardMoves.isOutgoing_congr (M.isPositive_eq _) i).symm
  · rintro v w ⟨z, u, hzu, hz, hu⟩
    rw [← isotopyMap_smallGenerators M hD hD'] at hz
    rw [← isotopyMap_generators hD'] at hu
    rw [corresponds_iff _ (card_sign_directions M hD hD'),
      ← (Published3.Khovanov.bijective_isotopyMap _).1 hz,
      ← (Published3.Khovanov.bijective_isotopyMap _).1 hu]
    exact hzu

end Published3.Links.BigonMove
