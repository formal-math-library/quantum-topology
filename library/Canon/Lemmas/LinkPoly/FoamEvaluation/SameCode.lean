/-
Diagrams with one code have equivalent complexes.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeMatchComplex
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexAssembly
import Canon.Lemmas.LinkPoly.FoamEvaluation.CutFrame
import Canon.Lemmas.LinkPoly.FoamEvaluation.SmoothCutMatch

/-!
# One code, one complex

The code of an uncoloured drawn diagram forgets how it is drawn: the lengths of its arcs, which
way its loops turn, which of its faces is outside.  The frame of the cut diagrams with nothing
smoothed shows that the complex forgets it too.

* `GlFoam.DrawnDiagram.CodeMatch.gradedHomotopyEquivalent_of_one`: the equivalence along a match.
* `GlFoam.gradedHomotopyEquivalent_of_isoCarrying`: two diagrams with isomorphic codes.
-/

open Diagram

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace DrawnDiagram

variable {D D' : DrawnDiagram}

/-- **One code.**  Matched diagrams with colours one have equivalent complexes. -/
theorem CodeMatch.gradedHomotopyEquivalent_of_one (m : CodeMatch D D')
    (hD : ∀ e, D.colour e = 1) (hD' : ∀ e, D'.colour e = 1) (N : ℕ) :
    GradedHomotopyEquivalent N ℤ D D' := by
  obtain ⟨M, hM⟩ := m.toSmoothMatch.exists_cutMatch
  obtain ⟨π, hπ⟩ := M.exists_carries
  have hc : ∀ c, (M.crossing c).1 = m.crossing c := fun c => by rw [hM]; rfl
  have hr : ∀ r, M.Agrees r (m.stateEquiv hD hD' r) := fun r =>
    ⟨fun c => by rw [hc, m.val_stateEquiv], fun c h => absurd h (Set.notMem_empty c)⟩
  refine m.gradedHomotopyEquivalent hD hD' (φ := fun r => M.stateSpaceIso hD hD' hπ (hr r))
    (fun c r r' h => ?_) (fun r j => M.map_part_stateSpaceIso hD hD' hπ (hr r) j)
  have key : ∀ c', (M.crossing c).1 = c' →
      ∀ h' : D'.IsStepAt c' (m.stateEquiv hD hD' r) (m.stateEquiv hD hD' r'),
        (StateSpace.foamMap N ℤ (D'.stepFoam h')).comp
            (M.stateSpaceIso (N := N) hD hD' hπ (hr r)).toLinearMap =
          (M.stateSpaceIso (N := N) hD hD' hπ (hr r')).toLinearMap.comp
            (StateSpace.foamMap N ℤ (D.stepFoam h)) := by
    rintro _ rfl h'
    exact M.foamMap_stepFoam_stateSpaceIso hD hD' hπ (hr r) (hr r')
      (fun c => by rw [hc]; exact m.positive_iff c) h h'
  exact key _ (hc c) _

end DrawnDiagram

/-- **Isomorphic codes.**  Uncoloured diagrams whose codes are isomorphic have homotopy equivalent
complexes over the integers. -/
theorem gradedHomotopyEquivalent_of_isoCarrying (N : ℕ) {D D' : DrawnDiagram} {P P' : PD}
    {o : P.Orientation} {o' : P'.Orientation} (hD : ∀ e, D.colour e = 1)
    (hD' : ∀ e, D'.colour e = 1) (h : D.IsCodedBy P o) (h' : D'.IsCodedBy P' o')
    (hi : PD.IsoCarrying P P' o.out o'.out) :
    DrawnDiagram.GradedHomotopyEquivalent N ℤ D D' := by
  obtain ⟨m⟩ := h.exists_codeMatch h' hi
  exact m.gradedHomotopyEquivalent_of_one hD hD' N

end GlFoam
