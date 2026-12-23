/-
Steps between local choices and the state spaces of equal states.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdPairs
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdCube

/-!
# Local choices and equal states

With the crossings split into outer and local ones, local choices that differ at one positive
crossing are a step.  Equal states have the same state space, and the identifications commute
with steps and with turns.

* `GlFoam.DrawnDiagram.isStepAt_local`: a step between local choices.
* `GlFoam.DrawnDiagram.stateCast`: equal states have the same state space.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ} {k : Type} [CommRing k]

/-- Equal states have the same state space. -/
noncomputable abbrev stateCast (N : ℕ) (k : Type) [CommRing k] {z z' : D.State} (h : z = z') :
    StateModule D N k z ≃ₗ[SymPoly N k] StateModule D N k z' :=
  LinearEquiv.cast (M := StateModule D N k) h

/-- The identification keeps the degrees. -/
theorem stateCast_mem_part_iff {z z' : D.State} (h : z = z') {j : ℤ} {x : StateModule D N k z} :
    stateCast N k h x ∈ StateSpace.part N k (D.resolution z') (j - D.stateShift N z') ↔
      x ∈ StateSpace.part N k (D.resolution z) (j - D.stateShift N z) := by
  subst h
  rfl

/-- The identifications commute with the steps. -/
theorem foamMap_stateCast {d : Fin D.numCrossings} {z z' w w' : D.State} (hz : z = z')
    (hw : w = w') (h : D.IsStepAt d z w) (h' : D.IsStepAt d z' w') (x : StateModule D N k z) :
    StateSpace.foamMap N k (D.stepFoam h') (stateCast N k hz x) =
      stateCast N k hw (StateSpace.foamMap N k (D.stepFoam h) x) := by
  subst hz hw
  rfl

/-- Steps to equal states differ by the identification. -/
theorem foamMap_eq_stateCast {d : Fin D.numCrossings} {z w w' : D.State} (hw : w = w')
    (h : D.IsStepAt d z w) (h' : D.IsStepAt d z w') (x : StateModule D N k z) :
    StateSpace.foamMap N k (D.stepFoam h') x =
      stateCast N k hw (StateSpace.foamMap N k (D.stepFoam h) x) := by
  subst hw
  rfl

/-- The identifications commute with turns. -/
theorem NaturalSection.turn_stateCast {a b c : Fin D.numCrossings}
    (S : NaturalSection D N k a b c) {z w z' w' z'' w'' : D.State} (e : z = w) (e' : z' = w')
    (e'' : z'' = w'') (h : D.IsStepAt c z z') (h' : D.IsStepAt a z z'') (ha : (z a : ℕ) = 1)
    (hb : (z b : ℕ) = 0) (g : D.IsStepAt c w w') (g' : D.IsStepAt a w w'')
    (ga : (w a : ℕ) = 1) (gb : (w b : ℕ) = 0) (x : StateModule D N k z') :
    S.turn g g' ga gb (stateCast N k e' x) = stateCast N k e'' (S.turn h h' ha hb x) := by
  subst e e' e''
  rfl

variable {p q : ℕ} {hD : ∀ x, D.colour x = 1} {e : Fin p ⊕ Fin q ≃ Fin D.numCrossings}

/-- A step between two local choices at a positive crossing. -/
theorem isStepAt_local (o : Fin p → Fin 2) {l l' : Fin q → Fin 2} {A : Fin q}
    (hA : D.IsPositive (e (.inr A))) (h₁ : l A = 1) (h₀ : l' A = 0)
    (h : ∀ B, B ≠ A → l' B = l B) :
    D.IsStepAt (e (.inr A)) (splitState hD e (o, l)) (splitState hD e (o, l')) := by
  refine ⟨fun d hd => Fin.ext ?_, ?_⟩
  · obtain ⟨B | B, rfl⟩ := e.surjective d <;> rw [val_splitState, val_splitState]
    · rfl
    · exact congrArg Fin.val (h B fun hh => hd (by rw [hh]))
  · rw [if_pos hA, val_splitState, val_splitState]
    simp [h₁, h₀]

/-- The value of a choice at a local crossing. -/
theorem val_local (o : Fin p → Fin 2) {l : Fin q → Fin 2} {A : Fin q} {v : Fin 2}
    (h : l A = v) :
    (splitState hD e (o, l) (e (.inr A)) : ℕ) = (v : ℕ) := by
  rw [val_splitState]
  exact congrArg Fin.val h

end DrawnDiagram

end GlFoam
