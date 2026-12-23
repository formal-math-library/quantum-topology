/-
The tangle code of two upward strands and the official code of two vertical segments.
-/
import Canon.Bridge.Proofs.Diagram.TangleCode
import Canon.Khovanov.ArcAlgebra.Closure
import Canon.Other.Proofs.Lemmas.Knot.Tangle.KinkCodes

/-!
# The code of two vertical strands

The code `Canon.VirtualTangleDiagram.twoStrands` of two strands that run upwards side by side is
the official code `KhovanovArc.vertical 1` of two vertical segments, both directed from the bottom
to the top.

## Main results

* `Published2.Links.VirtualTangle.toUnoriented_vertical_one`: the codes without directions.
* `Published2.Links.VirtualTangle.existsUnique_orientation_vertical_one`: the directions.
-/

namespace Published2.Links.VirtualTangle

open Canon.VirtualTangleDiagram (twoStrands)

/-- Without the directions the code of two upward strands is the official code of two vertical
segments. -/
theorem toUnoriented_vertical_one :
    (KhovanovArc.vertical 1).toUnoriented = twoStrands.toUnorientedVirtualTangleDiagram := by
  have he : (KhovanovArc.vertical 1).toUnoriented.edge = twoStrands.edge := Equiv.ext (by decide)
  have key : ∀ {E E' : Equiv.Perm ((Fin 0 × Fin 4) ⊕ Fin 4)} (h₁ h₂ h₃ h₄), E = E' →
      (⟨0, 0, E, h₁, h₂⟩ : Canon.UnorientedVirtualTangleDiagram 4) = ⟨0, 0, E', h₃, h₄⟩ := by
    rintro E _ h₁ h₂ h₃ h₄ rfl
    rfl
  exact key _ _ twoStrands.edge_edge twoStrands.edge_ne he

/-- Exactly one official orientation of the two vertical segments directs them as the two upward
strands: a strand enters the picture at an end point exactly when it does so there. -/
theorem existsUnique_orientation_vertical_one :
    ∃! o : (KhovanovArc.vertical 1).Orientation,
      ∀ i, o.out ((KhovanovArc.vertical 1).placeMap (Sum.inr i)) = twoStrands.isInward i := by
  refine ⟨⟨Sum.elim (fun x => x.1.elim0) Sum.isLeft, by decide, fun x => x.1.elim0, Fin.elim0⟩,
    by decide, fun o ho => ?_⟩
  obtain ⟨f, h₁, h₂, l⟩ := o
  congr
  · funext d
    obtain ⟨x | i, rfl⟩ := (KhovanovArc.vertical 1).placeMap.surjective d
    · exact x.1.elim0
    · refine (ho i).trans ?_
      clear ho
      revert i
      decide
  · exact funext fun i => i.elim0

end Published2.Links.VirtualTangle
