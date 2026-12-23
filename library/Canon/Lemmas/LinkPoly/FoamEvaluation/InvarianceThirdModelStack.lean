/-
Slab foams of chains of steps in the local model.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelSteps
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepColouring

/-!
# Chains of the model as slab foams

A chain of steps that fits a web of the local model is a stack of cycle steps without decorations,
the first step lowest, between the webs on the pieces at its ends.

* `GlFoam.DrawnDiagram.IsBraidWord.modelStep`: one step.
* `GlFoam.DrawnDiagram.IsBraidWord.modelStack`: a chain.
-/

namespace GlFoam

open BraidModel

namespace BraidModel

variable {P : List Step} {s : Step} {g : List ℕ}

/-- A chain starts at a web. -/
theorem isWeb_of_chainFits (hP : chainFits P g = true) : isWeb g = true := by
  cases P with
  | nil => exact hP
  | cons s P =>
    simp only [chainFits, Bool.and_eq_true] at hP
    exact hP.1.1

/-- The first step of a chain fits. -/
theorem fits_of_chainFits (hP : chainFits (s :: P) g = true) : s.fits g = true := by
  simp only [chainFits, Bool.and_eq_true] at hP
  exact hP.1.2

/-- The rest of a chain fits the web after its first step. -/
theorem chainFits_tail (hP : chainFits (s :: P) g = true) : chainFits P (s.web g) = true := by
  simp only [chainFits, Bool.and_eq_true] at hP
  exact hP.2

/-- A chain ends at a web. -/
theorem isWeb_lastWeb (hP : chainFits P g = true) : isWeb (lastWeb P g) = true := by
  induction P generalizing g with
  | nil => exact hP
  | cons s P ih => exact ih (chainFits_tail hP)

end BraidModel

namespace DrawnDiagram

variable {D : DrawnDiagram} {c : Fin 4 → Fin D.numCrossings}

namespace IsBraidWord

variable (h : D.IsBraidWord c) (hD : D.IsUncoloured) (r : D.State)

include h in
/-- A step that fits has a walk with pieces. -/
theorem neZero_edgeWalk {s : Step} {g : List ℕ} (hs : s.fits g = true) :
    NeZero (D.edgeWalk c s.walk).length :=
  ⟨fun e => h.edgeWalk_ne_nil (IsBraidWord.fits_spec hs).1
    (fun x hx => ((IsBraidWord.fits_spec hs).2.2.2.1 x hx).1) (List.length_eq_zero_iff.1 e)⟩

/-- The slab foam of a step that fits. -/
noncomputable def modelStep {s : Step} {g : List ℕ} (hg : isWeb g = true) (hs : s.fits g = true)
    (hg' : isWeb (s.web g) = true) : SlabFoam (h.modelWeb hD r hg) (h.modelWeb hD r hg') :=
  haveI := h.neZero_edgeWalk hs
  (h.isCycleStep hD r hg hs hg').slab 1

/-- **The slab foam of a chain**, the first step lowest. -/
noncomputable def modelStack : ∀ (s : Step) (P : List Step) {g : List ℕ}
    (hP : chainFits (s :: P) g = true),
    SlabFoam (h.modelWeb hD r (isWeb_of_chainFits hP))
      (h.modelWeb hD r (isWeb_lastWeb hP))
  | _, [], _, hP => h.modelStep hD r (isWeb_of_chainFits hP) (fits_of_chainFits hP)
      (isWeb_lastWeb hP)
  | _, t :: P, _, hP => (h.modelStep hD r (isWeb_of_chainFits hP) (fits_of_chainFits hP)
      (isWeb_of_chainFits (chainFits_tail hP))).stack (modelStack t P (chainFits_tail hP))

end IsBraidWord

end DrawnDiagram

end GlFoam
