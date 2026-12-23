/-
The relations between the chains of the third move in the local model.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelPrograms

/-!
# The relations of the third move

Up at the last crossing of a triangle, round its digon and back is a chain equal to itself after
itself and the step down.  What comes up from a triple edge goes down into the image of that
chain, and the steps from the two tops agree through the edges between them.

* `GlFoam.BraidModel.sectionSteps`: the section of a middle corner.
* `GlFoam.BraidModel.sectionSteps_spec`: its equation.
* `GlFoam.BraidModel.tripleStep_spec`: up from a triple edge and down.
* `GlFoam.BraidModel.edgeStep_spec`: the steps from the two tops.
-/

namespace GlFoam.BraidModel

/-- The last crossing of a triangle. -/
abbrev lastCrossing (l : Bool) : Fin 4 :=
  if l then 2 else 3

/-- The step down at a crossing. -/
abbrev dropStep (i : Fin 4) : Step :=
  ⟨squareWalk i, 1, true⟩

/-- Up at the last crossing of a triangle, round its digon and round it back. -/
abbrev sectionSteps (l : Bool) : List Step :=
  [⟨riseWalk (lastCrossing l), 1, false⟩, digonStep l, (digonStep l).back]

/-- The states at which the sections of a triangle are used. -/
abbrev sectionStates (l : Bool) : List ℕ :=
  if l then [1, 9] else [2, 3]

/-- The state above a state at the last crossing of a triangle. -/
abbrev riseState (l : Bool) (s : ℕ) : ℕ :=
  s + 2 ^ (lastCrossing l).val

/-- **The section after itself and the step down** is the section. -/
theorem sectionSteps_spec : ∀ l, ∀ s ∈ sectionStates l,
    chainFits (sectionSteps l) (stateWeb s) = true ∧
      (⟨riseWalk (lastCrossing l), 1, false⟩ : Step).web (stateWeb s) =
        stateWeb (riseState l s) ∧
      lastWeb (sectionSteps l) (stateWeb s) = stateWeb (riseState l s) ∧
      chainFits (sectionSteps l ++ dropStep (lastCrossing l) :: sectionSteps l) (stateWeb s) =
        true ∧
      lastWeb (sectionSteps l ++ [dropStep (lastCrossing l)]) (stateWeb s) = stateWeb s ∧
      agree (stateWeb s) (sectionSteps l ++ dropStep (lastCrossing l) :: sectionSteps l)
        (sectionSteps l) = true := by
  have h : ∀ l, ∀ s ∈ sectionStates l, s < 16 ∧ riseState l s < 16 ∧
      leadsTo [⟨riseWalk (lastCrossing l), 1, false⟩] (packedState s)
        (packedState (riseState l s)) = true ∧
      leadsTo (sectionSteps l) (packedState s) (packedState (riseState l s)) = true ∧
      leadsTo (sectionSteps l ++ dropStep (lastCrossing l) :: sectionSteps l) (packedState s)
        (packedState (riseState l s)) = true ∧
      leadsTo (sectionSteps l ++ [dropStep (lastCrossing l)]) (packedState s) (packedState s) =
        true ∧
      agreeHalf (packedState s) (sectionSteps l ++ dropStep (lastCrossing l) :: sectionSteps l)
        (sectionSteps l) = true := by
    decide +kernel
  intro l s hs
  obtain ⟨h₀, h₀', h₁, h₂, h₃, h₄, h₅⟩ := h l s hs
  have S := unpack_packedState s h₀
  have S' := unpack_packedState _ h₀'
  have C := leads_of_unpack S S' h₂
  exact ⟨C.1, (leads_of_unpack S S' h₁).2, C.2, (leads_of_unpack S S' h₃).1,
    (leads_of_unpack S S h₄).2, S ▸ agree_of_agreeHalf h₅⟩

/-- **Up from a triple edge and down at the middle crossing** lies in the image of the section. -/
theorem tripleStep_spec : ∀ l,
    chainFits ([(tripleStep l).back, dropStep (if l then 1 else 2),
        dropStep (lastCrossing l)] ++ sectionSteps l) (tripleWeb l) = true ∧
      agree (tripleWeb l) [(tripleStep l).back, dropStep (if l then 1 else 2)]
        ([(tripleStep l).back, dropStep (if l then 1 else 2), dropStep (lastCrossing l)] ++
          sectionSteps l) = true := by
  have h : ∀ l, leadsTo ([(tripleStep l).back, dropStep (if l then 1 else 2),
        dropStep (lastCrossing l)] ++ sectionSteps l) (packedTriple l)
        (packedState (if l then 5 else 10)) = true ∧
      agreeHalf (packedTriple l) [(tripleStep l).back, dropStep (if l then 1 else 2)]
        ([(tripleStep l).back, dropStep (if l then 1 else 2), dropStep (lastCrossing l)] ++
          sectionSteps l) = true := by
    decide +kernel
  exact fun l => ⟨(leads_of_unpack (unpack_packedTriple l) rfl (h l).1).1,
    unpack_packedTriple l ▸ agree_of_agreeHalf (h l).2⟩

/-- **The steps from the two tops agree** through the edges between the triple edges. -/
theorem edgeStep_spec :
    (chainFits [edgeStep 0, edgeStep 1, edgeStep 2, (tripleStep false).back, dropStep 3]
        (tripleWeb true) = true ∧
      agree (tripleWeb true)
        [edgeStep 0, edgeStep 1, edgeStep 2, (tripleStep false).back, dropStep 3]
        [(tripleStep true).back, dropStep 0] = true) ∧
    chainFits [edgeStep 0, edgeStep 1, edgeStep 2, (tripleStep false).back, dropStep 1]
        (tripleWeb true) = true ∧
      chainFits ([(tripleStep true).back, dropStep 2] ++ sectionSteps false ++ [dropStep 1] ++
        sectionSteps true ++ [dropStep 0]) (tripleWeb true) = true ∧
      agree (tripleWeb true)
        [edgeStep 0, edgeStep 1, edgeStep 2, (tripleStep false).back, dropStep 1]
        ([(tripleStep true).back, dropStep 2] ++ sectionSteps false ++ [dropStep 1] ++
          sectionSteps true ++ [dropStep 0]) = true := by
  have T := unpack_packedTriple true
  exact ⟨⟨(leads_of_unpack T rfl (v := packedState 6) (by decide +kernel)).1,
      T ▸ agree_of_agreeHalf (by decide +kernel)⟩,
    (leads_of_unpack T rfl (v := packedState 12) (by decide +kernel)).1,
    (leads_of_unpack T rfl (v := packedState 12) (by decide +kernel)).1,
    T ▸ agree_of_agreeHalf (by decide +kernel)⟩

end GlFoam.BraidModel
