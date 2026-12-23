/-
The turns of two overlapping triangles.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdPairsMatch
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdTurnMaps

/-!
# Two overlapping triangles

When the lowest three and the second to the fourth of five local crossings are triangles of
positive crossings, the natural sections of their middle corners turn by isomorphisms, and they
are the sections of the splittings of the two cubes.

* `GlFoam.DrawnDiagram.pairTurns`: the turns.
* `GlFoam.DrawnDiagram.cubeSplitting_G`: the sections of the splittings.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace DrawnDiagram

variable {p : ℕ} {D : DrawnDiagram} (hD : ∀ x, D.colour x = 1)
  (g : Fin p ⊕ Fin 5 ≃ Fin D.numCrossings) (N : ℕ) {l l' : Bool}
  (hlo : ∀ i, D.IsPositive (g (.inr (lowerThree i))))
  (hup : ∀ i, D.IsPositive (g (.inr (upperThree i))))
  (hl : D.IsBraidTriangle l fun i => g (.inr (lowerThree i)))
  (hu : D.IsBraidTriangle l' fun i => g (.inr (upperThree i)))

/-- The turns of two overlapping triangles. -/
noncomputable def pairTurns : PairTurns g N ℤ where
  positive A hA := by
    fin_cases A
    exacts [hlo 0, hlo 1, hlo 2, hup 2, absurd rfl hA]
  upper := hu.naturalSection N hD (hup 2)
  upperBack := hu.turnBack N hD hup
  lower := hl.naturalSection N hD (hlo 2)
  lowerBack := hl.turnBack N hD hlo

variable {hD g N}

/-- The section of a cube is the natural section at its middle corner. -/
theorem cubeSplitting_G {q : ℕ} {e : Fin p ⊕ Fin q ≃ Fin D.numCrossings} {ι : Fin 3 ↪ Fin q}
    (hp : ∀ i, D.IsPositive (e (.inr (ι i)))) (h : D.IsBraidTriangle l fun i => e (.inr (ι i)))
    (o : Fin p → Fin 2) :
    ∀ hs ha hb, (IsBraidTriangle.cubeSplitting N hD e ι hp h).G o =
      (h.naturalSection N hD (hp 2)).G (z := splitState hD e (o, BraidCorner.ac.choice ι))
        (z' := splitState hD e (o, BraidCorner.a.choice ι)) hs ha hb := by
  intro hs ha hb
  rfl

end DrawnDiagram

end GlFoam
