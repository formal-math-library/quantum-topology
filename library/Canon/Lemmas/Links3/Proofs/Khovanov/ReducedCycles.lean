import Canon.Lemmas.Links3.Proofs.Khovanov.ReducedHomology
import Canon.Published3.Khovanov.ReducedCycles

/-!
# Cycles of the reduced Khovanov complex of the two codes of link diagrams

For a planar code with a marked point, the cycles of the reduced Khovanov complex are the cycles of
the official reduced complex, in the same bidegrees; the coefficients of corresponding cycles differ
by a sign of each state.

## Main results

* `Published3.Links.ReducedKhovanov.map_extend_reducedCycles`: the submodules correspond.
* `Published3.Links.ReducedKhovanov.cyclesEquiv`: the isomorphism.
-/

universe u

noncomputable section

namespace Published3.Links.ReducedKhovanov

open Diagram Diagram.PD Canon.LinkHomology KhovanovB

variable (D : Canon.LinkDiagram) (h : D.IsPlanar) (R : Type u) [CommRing R]
  (p : MarkedPoint D.toUnorientedDiagram) (i j : ℤ)

/-- Different chains of the official reduced complex are different as chains on all generators. -/
theorem extend_injective : Function.Injective (extend D h R p) :=
  Subtype.val_injective.comp (markedEquiv D h R p).symm.injective

/-- **The cycles of the reduced complexes agree** in every bidegree. -/
theorem map_extend_reducedCycles :
    (Published3.Khovanov.reducedCycles R _ (ofLinkOrientation D h) (pointEdge D h p) i j).map
      (extend D h R p) = reducedKhovanovCycles R D p i j := by
  rw [Published3.Khovanov.reducedCycles, card_sign_eq_neg_one_ofLinkOrientation,
    card_sign_eq_one_ofLinkOrientation, reducedKhovanovCycles,
    ← map_extend_reducedPiece D h R p i j]
  refine Submodule.ext fun v => ⟨?_, ?_⟩
  · rintro ⟨w, ⟨hw, hwP⟩, rfl⟩
    exact ⟨⟨w, hwP, rfl⟩, (extend_reducedDifferential D h R p w).symm.trans
      ((congrArg _ hw).trans (map_zero _))⟩
  · rintro ⟨⟨w, hwP, rfl⟩, hw⟩
    exact ⟨w, ⟨extend_injective D h R p (((extend_reducedDifferential D h R p w).trans hw).trans
      (map_zero _).symm), hwP⟩, rfl⟩

/-- The isomorphism of the modules of cycles. -/
def cyclesEquiv :
    Published3.Khovanov.reducedCycles R _ (ofLinkOrientation D h) (pointEdge D h p) i j ≃ₗ[R]
      reducedKhovanovCycles R D p i j :=
  (Submodule.equivMapOfInjective _ (extend_injective D h R p) _).trans
    (LinearEquiv.ofEq _ _ (map_extend_reducedCycles D h R p i j))

end Published3.Links.ReducedKhovanov
