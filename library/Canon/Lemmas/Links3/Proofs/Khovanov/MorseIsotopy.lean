import Canon.Lemmas.Links3.Khovanov.IsotopyNaturality
import Canon.Lemmas.Links3.Proofs.Khovanov.ReadingIsotopy

/-!
# Births, deaths and saddles commute with isotopies

An isotopy of link diagrams is also one of the diagrams with a further circle, and of the smoothings
of corresponding crossings.  The chain maps of the birth and of the death of a circle and of a
saddle commute with the chain maps of these isotopies.

## Main definitions

* `Published3.Khovanov.CodeIsotopy.addLoop`: the isotopy of the diagrams with a further circle.

## Main results

* `Published3.Khovanov.birthMap_isotopyMap`, `Published3.Khovanov.deathMap_isotopyMap`,
  `Published3.Khovanov.exists_saddleMap_isotopyMap`: the chain maps commute.
-/

namespace Published3.Khovanov

open Diagram Diagram.PD KhovanovB CubeRelabel EnhancedState

universe u

variable {R : Type u} [CommRing R] {D D' : PD} (φ : CodeIsotopy D D')

/-- An isotopy of diagrams with a circle added to both. -/
def CodeIsotopy.addLoop : CodeIsotopy D.addLoop D'.addLoop where
  crossing := φ.crossing
  turn := φ.turn
  loop := finSuccEquivLast.trans (φ.loop.optionCongr.trans finSuccEquivLast.symm)
  edge_eq := φ.edge_eq
  isOver_eq := φ.isOver_eq

/-- It carries the labels of the added circle along. -/
theorem CodeIsotopy.carry_addLoop (S : EnhancedState D) (b : Bool) :
    φ.addLoop.carry (S.addLoop b) = (φ.carry S).addLoop b := by
  have h := φ.carries_carry S
  have hlast : ∀ {P : PD} (T : EnhancedState P), (T.addLoop b).labelAt (.inr (Fin.last _)) = b :=
    fun T => T.loopLabel_addLoop b
  have hcast : ∀ {P : PD} (T : EnhancedState P) (l : Fin P.loops),
      (T.addLoop b).labelAt (.inr l.castSucc) = T.labelAt (.inr l) := fun T l =>
    congrArg (fun T => T.labelAt (.inr l)) (T.removeLoop_addLoop b)
  have hdart : ∀ {P : PD} (T : EnhancedState P) (d : P.Dart),
      (T.addLoop b).labelAt (.inl d) = T.labelAt (.inl d) := fun T d =>
    ((T.addLoop b).removeLoop_label_dartCircle d).symm.trans
      (congrArg (fun T => T.labelAt (.inl d)) (T.removeLoop_addLoop b))
  have hloop : ∀ {n m : ℕ} (σ : Fin n ≃ Fin m),
      (finSuccEquivLast.trans (σ.optionCongr.trans finSuccEquivLast.symm)) (Fin.last n) =
        Fin.last m ∧ ∀ l : Fin n, (finSuccEquivLast.trans (σ.optionCongr.trans
          finSuccEquivLast.symm)) l.castSucc = (σ l).castSucc := fun σ => ⟨by simp, by simp⟩
  refine φ.addLoop.carries_iff.1 ⟨φ.state_carry_apply S, fun c i => ?_, fun l => ?_⟩
  · exact (hdart _ _).trans ((h.2.1 c i).trans (hdart S (c, i)).symm)
  · induction l using Fin.lastCases with
    | last =>
      exact (congrArg (fun l => ((φ.carry S).addLoop b).labelAt (.inr l)) (hloop φ.loop).1).trans
        ((hlast _).trans (hlast S).symm)
    | cast l =>
      exact (congrArg (fun l => ((φ.carry S).addLoop b).labelAt (.inr l))
        ((hloop φ.loop).2 l)).trans ((hcast _ _).trans ((h.2.2 l).trans (hcast S l).symm))

/-- **The birth of a circle** commutes with isotopies. -/
theorem birthMap_isotopyMap (z : EnhancedState D → R) :
    birthMap R D' (isotopyMap R φ z) = isotopyMap R φ.addLoop (birthMap R D z) := by
  funext T
  obtain ⟨S, b, rfl⟩ : ∃ (S : EnhancedState D) (b : Bool), φ.addLoop.carry (S.addLoop b) = T := by
    obtain ⟨S, hS⟩ := φ.carry.surjective T.removeLoop
    exact ⟨S, T.loopLabel, by rw [φ.carry_addLoop, hS, T.addLoop_removeLoop]⟩
  rw [isotopyMap_apply_carry, φ.carry_addLoop, Published3.Links.StepMap.birthMap_apply,
    Published3.Links.StepMap.birthMap_apply, loopLabel_addLoop, loopLabel_addLoop,
    removeLoop_addLoop, removeLoop_addLoop, isotopyMap_apply_carry, ite_mul, zero_mul]
  rfl

/-- **The death of a circle** commutes with isotopies. -/
theorem deathMap_isotopyMap (z : EnhancedState D.addLoop → R) :
    deathMap R D' (isotopyMap R φ.addLoop z) = isotopyMap R φ (deathMap R D z) := by
  funext T
  obtain ⟨S, rfl⟩ := φ.carry.surjective T
  rw [isotopyMap_apply_carry, Published3.Links.Khovanov.deathMap_apply,
    Published3.Links.Khovanov.deathMap_apply, ← φ.carry_addLoop, isotopyMap_apply_carry]
  rfl

/-- **A saddle** commutes with the isotopies of the two smoothings of its crossing. -/
theorem exists_saddleMap_isotopyMap (c : D.Crossing) :
    ∃ ψ : ∀ b, CodeIsotopy (D.resolve c b) (D'.resolve (φ.crossing c) b),
      (∀ b, (ψ b).crossing = skipEquiv φ.crossing c ∧ (ψ b).turn = fun k => φ.turn (skip c k)) ∧
      ∀ z : EnhancedState (D.resolve c false) → R,
        saddleMap R D' (φ.crossing c) (isotopyMap R (ψ false) z) =
          isotopyMap R (ψ true) (saddleMap R D c z) := by
  choose ψ h₁ h₂ h₃ using φ.exists_resolve c
  refine ⟨ψ, fun b => ⟨h₁ b, h₂ b⟩, fun z => ?_⟩
  have hl : ∀ b S, ((ψ b).carry S).lift = φ.carry S.lift := fun b S => by
    rw [← S.restrict_lift, h₃ _ _ S.lift_state_self, S.restrict_lift]
    exact EnhancedState.lift_restrict _ ((φ.state_carry_apply _ _).trans S.lift_state_self)
  funext T
  obtain ⟨T, rfl⟩ := (ψ true).carry.surjective T
  rw [isotopyMap_apply_carry, h₁, mul_comm]
  refine Eq.trans ?_ (Published3.Links.StepMap.saddleMap_mul
    (fun s => (reorderSign (skipEquiv φ.crossing c) s : R)) z T)
  rw [saddleMap_apply, saddleMap_apply, ← (ψ false).carry.sum_comp]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [isotopyMap_apply_carry, hl, hl, φ.edgeIncidence_carry, h₁, mul_comm (z S)]
  rfl

end Published3.Khovanov
