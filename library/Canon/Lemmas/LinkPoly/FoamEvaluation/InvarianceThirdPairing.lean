/-
The two cubes of a braid-like third move match.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdMove
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdPairsMatch
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdTop

/-!
# The pairing of the two cubes

The turns match the upper pairs and the lower corners of the two cubes, and the ways through the
triple edges match their tops, so the cubes split and match.

* `GlFoam.DrawnDiagram.PairTurns.hasMatchedCubes`: the pairing.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace DrawnDiagram

variable {p : ℕ} {D : DrawnDiagram} {hD : ∀ x, D.colour x = 1}
  {g : Fin p ⊕ Fin 5 ≃ Fin D.numCrossings} {N : ℕ}
  {hlo : ∀ i, D.IsPositive (g (.inr (lowerThree i)))}
  {hup : ∀ i, D.IsPositive (g (.inr (upperThree i)))}
  {S : CubeSplitting (hD := hD) (e := g) (ι := lowerThree) N ℤ hlo}
  {S' : CubeSplitting (hD := hD) (e := g) (ι := upperThree) N ℤ hup}
  {E E' : (Fin p → Fin 2) → Type} [∀ o, AddCommGroup (E o)]
  [∀ o, Module (SymPoly N ℤ) (E o)]
  [∀ o, AddCommGroup (E' o)] [∀ o, Module (SymPoly N ℤ) (E' o)]

/-- **The pairing.**  Turns whose sections are those of the splittings, and natural ways through
the triple edges whose steps agree with the turns, give cubes that split and match. -/
theorem PairTurns.hasMatchedCubes (P : PairTurns g N ℤ)
    (hG : ∀ o h ha hb, S.G o = P.lower.G
      (z := localState hD g o (BraidCorner.ac.choice lowerThree))
      (z' := localState hD g o (BraidCorner.a.choice lowerThree)) h ha hb)
    (hG' : ∀ o h ha hb, S'.G o = P.upper.G
      (z := localState hD g o (BraidCorner.ac.choice upperThree))
      (z' := localState hD g o (BraidCorner.a.choice upperThree)) h ha hb)
    (T : BraidCube.TopPair (cubeFamily hD g lowerThree N ℤ) (cubeFamily hD g upperThree N ℤ)
      (cubeStep hD g lowerThree N ℤ) (cubeStep hD g upperThree N ℤ) S.cube S'.cube E E')
    (hT : T.StepsAgree P.ab (PairTurns.bc hD g N ℤ)) :
    HasMatchedCubes hD g N hlo hup :=
  ⟨S, S', T.exists_match (isNaturalPart_cubeMap N ℤ hlo (by decide)) S.natural.2
    (isNaturalPart_cubeMap N ℤ hup (by decide)) S'.natural.2 hT
    (fun o => P.ab_step o S S' (hG o)) (fun o => P.bc_step o S S' (hG' o))
    (fun o => P.bot_step o S S') P.isNatural_pairs P.isNatural_singles P.symm_part⟩

end DrawnDiagram

end GlFoam
