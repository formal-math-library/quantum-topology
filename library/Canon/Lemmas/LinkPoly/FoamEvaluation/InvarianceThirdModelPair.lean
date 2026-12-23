/-
The cubes of a third move match through their triple edges.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelTriple
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdPairing

/-!
# The pairing of the cubes

The cubes of two overlapping triangles split and match as soon as their tops pair through triple
edges.  So they do at a braid word `1 2 1 2` of positive crossings.

* `GlFoam.DrawnDiagram.hasMatchedCubes_of_topPair`: two overlapping triangles.
* `GlFoam.DrawnDiagram.IsBraidWord.hasMatchedCubes`: a braid word.
-/

namespace GlFoam

open BraidModel

set_option maxSynthPendingDepth 3

namespace DrawnDiagram

section Triangles

variable {p : ℕ} {D : DrawnDiagram} {hD : ∀ x, D.colour x = 1}
  {g : Fin p ⊕ Fin 5 ≃ Fin D.numCrossings} {N : ℕ} {l l' : Bool}
  (hlo : ∀ i, D.IsPositive (g (.inr (lowerThree i))))
  (hup : ∀ i, D.IsPositive (g (.inr (upperThree i))))
  (hl : D.IsBraidTriangle l fun i => g (.inr (lowerThree i)))
  (hu : D.IsBraidTriangle l' fun i => g (.inr (upperThree i)))

/-- **The cubes of two overlapping triangles split and match** when their tops pair through
triple edges and the steps from there agree with the turns. -/
theorem hasMatchedCubes_of_topPair {E E' : (Fin p → Fin 2) → Type} [∀ o, AddCommGroup (E o)]
    [∀ o, Module (SymPoly N ℤ) (E o)] [∀ o, AddCommGroup (E' o)]
    [∀ o, Module (SymPoly N ℤ) (E' o)]
    (T : BraidCube.TopPair (cubeFamily hD g lowerThree N ℤ) (cubeFamily hD g upperThree N ℤ)
      (cubeStep hD g lowerThree N ℤ) (cubeStep hD g upperThree N ℤ)
      (IsBraidTriangle.cubeSplitting N hD g lowerThree hlo hl).cube
      (IsBraidTriangle.cubeSplitting N hD g upperThree hup hu).cube E E')
    (hT : T.StepsAgree (pairTurns hD g N hlo hup hl hu).ab (PairTurns.bc hD g N ℤ)) :
    HasMatchedCubes hD g N hlo hup :=
  (pairTurns hD g N hlo hup hl hu).hasMatchedCubes (fun o => cubeSplitting_G hlo hl o)
    (fun o => cubeSplitting_G hup hu o) T hT

end Triangles

namespace IsBraidWord

variable {p : ℕ} {D : DrawnDiagram} {g : Fin p ⊕ Fin 5 ≃ Fin D.numCrossings}
  (h : D.IsBraidWord fun i => g (.inr i.castSucc)) (hD : ∀ x, D.colour x = 1) (N : ℕ)

include h hD

variable (hpos : ∀ l i, D.IsPositive (g (.inr (braidThree l i))))
include hpos

set_option maxRecDepth 4000 in
/-- **The cubes at a braid word of positive crossings split and match.** -/
theorem hasMatchedCubes :
    HasMatchedCubes hD g N (hpos true) (hpos false) :=
  hasMatchedCubes_of_topPair (hpos true) (hpos false) (h.triangle true) (h.triangle false)
    (h.topPair hD N hpos) (h.stepsAgree_topPair hD N hpos)

end IsBraidWord

end DrawnDiagram

end GlFoam
