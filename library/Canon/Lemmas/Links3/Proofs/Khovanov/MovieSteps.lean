import Canon.Bridge.Proofs.BarNatan.TriangleReadings
import Canon.Lemmas.BarNatan.Union.StepUnion
import Canon.Lemmas.Links3.Proofs.Khovanov.OrderedMoves
import Canon.Lemmas.Links3.Proofs.Khovanov.SaddleStep
import Canon.Lemmas.Links3.Proofs.Khovanov.TriangleRecord

/-!
# Steps of movies between codes and between records

The movies of the proofs lead from one link code to another: each step renumbers the crossings,
makes a Reidemeister move in standard form or undoes it, adds or removes a free circle, or rejoins
the code along a band. The official steps act inside a small disk of a record of the diagram. For
planar codes the two describe the same steps.

## Main results

* `Published3.Links.MovieSteps.exists_codeStep`: steps between records give steps between codes;
* `Published3.Links.MovieSteps.exists_movieStep_iff`: the two kinds of steps agree.
-/

open BarNatan OrientedTangleDiagram
open Canon (LinkDiagram)

namespace Published3.Links.MovieSteps

/-- A step between records is a step between their codes, up to renumbering. -/
theorem exists_codeStep {X Y : OrientedTangleDiagram []} (σ : BarNatan.MovieStep X Y) :
    ∃ (E E' : LinkDiagram) (step : Canon.LinkHomology.MovieStep E E'),
      X.linkCode.IsIso E ∧ Y.linkCode.IsIso E' ∧ step.codeKind = σ.toKnot.kind := by
  have hplanar : ∀ X : OrientedTangleDiagram [], X.linkTangle.IsPlanar := fun X =>
    (Canon.UnorientedVirtualTangleDiagram.isPlanar_toUnorientedDiagram
      (C := (Canon.VirtualTangleDiagram.ofLinkDiagram
        X.linkCode).toUnorientedVirtualTangleDiagram)).1 (Diagram.PD.toLinkDiagram_isPlanar _ _)
  classical
  obtain ⟨μ, hμ, -⟩ := hasReadings σ (hplanar X) (hplanar Y)
    (LinearOrder.lift' _ (Fintype.equivFin X.State).injective)
    (LinearOrder.lift' _ (Fintype.equivFin Y.State).injective)
  exact ⟨_, _, μ.step, isIso_of_relabelling μ.pre, (isIso_of_relabelling μ.post).symm, hμ.1⟩

variable {D D' : LinkDiagram}

/-- Adding a circle carries renumberings along. -/
theorem isIso_addCircle (h : D.IsIso D') : D.addCircle.IsIso D'.addCircle := by
  obtain ⟨hl, e, hp, he⟩ := h
  exact ⟨congrArg (· + 1) hl, e, hp, he⟩

/-- A circle can be born or die in a record. -/
theorem isRecordStep_addCircle (hD : D.IsPlanar) :
    IsRecordStep .birth D D.addCircle ∧ IsRecordStep .death D.addCircle D := by
  obtain ⟨U, hU⟩ := exists_record hD
  have hrel : ∀ x : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0,
      TangleDiagram.relabel (Equiv.refl _) (fun _ => 0) x = x := by
    rintro (q | ⟨c, p⟩)
    · exact q.elim0
    · exact congrArg (fun p : Fin 4 => (Sum.inr ⟨c, p⟩ :
        ArcEnd (Fin U.numCrossings) (fun _ => 4) 0)) (add_zero p)
  have hM : D.IsIso (U.holeRecord (U.base none) 0 Fin.elim0).linkCode :=
    hU.trans (isIso_of_relabelling (IsRelabelling.relabelling (U.isRelabelling_holeRecord
      (U.base none) 0 Fin.elim0 (Equiv.refl _) (fun _ => 0) (Equiv.sumEmpty _ _)
      (fun x => by rw [hrel, hrel]) (fun c => (Bool.bne_false _).symm) (fun x => by rw [hrel])
      id Fin.elim0 (fun x => by rw [hrel]; rfl) rfl (fun l => (congrFun Sym2.map_id _).symm)
      (fun l => rfl) (fun c => c.elim0) fun c => c.elim0))).symm
  obtain ⟨E, E', step, hE, hE', hk⟩ := exists_codeStep (U.holeBirth (U.base none) true)
  cases step with
  | birth E =>
    have h : D.addCircle.IsIso (U.holeRecord (U.base none) 1 fun _ => true).linkCode :=
      (isIso_addCircle (hM.trans hE)).trans hE'.symm
    exact ⟨⟨_, _, U.holeBirth (U.base none) true, hM, h, rfl⟩,
      ⟨_, _, U.holeDeath (U.base none) true, h, hM, rfl⟩⟩
  | _ => cases hk

/-- A move in standard form is a step between records, in both directions. -/
theorem isRecordStep_of_reidemeisterMove {E E' : LinkDiagram} (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (hE : D.IsIso E) (hE' : D'.IsIso E') (m : Canon.LinkHomology.ReidemeisterMove E E') :
    IsRecordStep .reidemeister D D' ∧ IsRecordStep .reidemeister D' D := by
  rcases OrderedMoves.exists_reidemeisterMove_iff.1 ⟨E, E', hE, hE', ⟨m⟩⟩ with h | h | h
  exacts [(isRecordStep_of_isReidemeisterOne hD' h).symm,
    (isRecordStep_of_isReidemeisterTwo hD' h).symm, isRecordStep_of_isReidemeisterThree hD h]

/-- **Steps of movies.** One planar code leads to another by a step between codes, up to the
numbering of the crossings, exactly when records of the two diagrams are joined by an official step
of the same kind. -/
theorem exists_movieStep_iff {κ : Knot.MoveKind} (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    (∃ (E E' : LinkDiagram) (step : Canon.LinkHomology.MovieStep E E'),
      D.IsIso E ∧ D'.IsIso E' ∧ step.codeKind = κ) ↔
    ∃ (X Y : OrientedTangleDiagram []) (σ : BarNatan.MovieStep X Y),
      D.IsIso X.linkCode ∧ D'.IsIso Y.linkCode ∧ σ.toKnot.kind = κ := by
  constructor
  · rintro ⟨E, E', step, hE, hE', rfl⟩
    have hP := hE.toUnoriented.isPlanar_iff.1 hD
    cases step with
    | relabel M =>
      obtain ⟨U, hU⟩ := exists_record hD
      exact ⟨U, U, .relabel _ _ _ U.isRelabelling_id, hU,
        (hE'.trans (isIso_of_relabelling M).symm).trans (hE.symm.trans hU), rfl⟩
    | move m => exact (isRecordStep_of_reidemeisterMove hD hD' hE hE' m).1
    | unmove m => exact (isRecordStep_of_reidemeisterMove hD' hD hE' hE m).2
    | birth => exact (isRecordStep_addCircle hP).1.congr hE hE'
    | death => exact (isRecordStep_addCircle (hE'.toUnoriented.isPlanar_iff.1 hD')).2.congr hE hE'
    | saddle _ b => exact (isRecordStep_saddle hP (hE'.toUnoriented.isPlanar_iff.1 hD')
        ⟨b, LinkDiagram.isIso_refl _⟩).congr hE hE'
  · rintro ⟨X, Y, σ, hX, hY, rfl⟩
    obtain ⟨E, E', step, hE, hE', h⟩ := exists_codeStep σ
    exact ⟨E, E', step, hX.trans hE, hY.trans hE', h⟩

end Published3.Links.MovieSteps
