/-
Shifted maps between local choices as natural maps of families.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CancellationDiagram
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstBlocks

/-!
# Shifted maps between local choices

Maps between the state spaces at one local choice of each of two diagrams that commute with the
outer steps and shift the degree by the difference of the powers of `q` are natural maps of the
families of local complexes.

* `GlFoam.DrawnDiagram.isNaturalMap_of_isShiftedFamily`: this.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace DrawnDiagram

variable {p q q' : ℕ} {D D' : DrawnDiagram} (hD : ∀ x, D.colour x = 1)
  (e : Fin p ⊕ Fin q ≃ Fin D.numCrossings) (hD' : ∀ x, D'.colour x = 1)
  (e' : Fin p ⊕ Fin q' ≃ Fin D'.numCrossings) {N : ℕ}

/-- A family that commutes with the outer steps of two local choices and shifts as the powers of
`q` differ is a natural map. -/
theorem isNaturalMap_of_isShiftedFamily {n d : ℤ} {a : Fin q → Fin 2} {b : Fin q' → Fin 2}
    {φ : ∀ o, StateSpace N ℤ (D.resolution (splitState hD e (o, a))) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D'.resolution (splitState hD' e' (o, b)))}
    (hdeg : (localFamily hD' e' N ℤ).deg b = (localFamily hD e N ℤ).deg a + n)
    (hshift : ∀ o, D.stateShift N (splitState hD e (o, a)) =
      D'.stateShift N (splitState hD' e' (o, b)) + d)
    (h : IsShiftedFamily (fun o o' => splitTransition hD e N ℤ (o, a) (o', a))
      (fun o o' => splitTransition hD' e' N ℤ (o, b) (o', b)) d φ) :
    StateFamily.IsNaturalMap (localFamily hD e N ℤ) (localFamily hD' e' N ℤ) n fun o =>
      (LinearMap.single (SymPoly N ℤ)
        (fun l => StateSpace N ℤ (D'.resolution (splitState hD' e' (o, l)))) b).comp
        ((φ o).comp (LinearMap.proj a)) := by
  unfold localFamily at hdeg ⊢
  refine StateFamily.isNaturalMap_component
    (M := fun o l => StateSpace N ℤ (D.resolution (splitState hD e (o, l))))
    (M' := fun o l => StateSpace N ℤ (D'.resolution (splitState hD' e' (o, l))))
    φ hdeg (fun o j x hx => ?_) fun o o' x => (h.2 o o' x).symm
  have := h.1 o _ x hx
  rwa [show j - D.stateShift N (splitState hD e (o, a)) + d =
    j - D'.stateShift N (splitState hD' e' (o, b)) by rw [hshift]; ring] at this

end DrawnDiagram

end GlFoam
