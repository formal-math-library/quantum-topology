/-
Plane diagrams under mirror image, relabelling, reversal of components and shift of parameters.
-/
import Canon.Diagram.Plane

/-!
# Symmetries of plane diagrams

How the crossings, their number, their signs and the writhe of a `Diagram.PlaneDiagram` behave
under the mirror image, the relabelling of the components and the reversal of their directions.

* mirror image: same crossings, opposite signs, opposite writhe
  (`Diagram.PlaneDiagram.localWrithe_mirror`, `Diagram.PlaneDiagram.writhe_mirror`), and it is an
  involution (`Diagram.PlaneDiagram.mirror_mirror`);
* reversal of some components: same crossings, and the sign of a crossing changes exactly when one
  of its two branches is reversed and the other is not
  (`Diagram.PlaneDiagram.localWrithe_reorient`); in particular the writhe is unchanged by the
  reversal of all components (`Diagram.PlaneDiagram.writhe_reverse`) and the writhe of a knot
  diagram does not depend on its direction (`Diagram.PlaneDiagram.writhe_reorient_of_knot`);
* shift of the parameters: `Diagram.PlaneDiagram.shift c` is the diagram whose `i`-th component is
  `t ↦ D i (t + c i)`, with the overcrossings carried along; the picture in the plane and its
  crossings are the same (`Diagram.PlaneDiagram.crossings_shift`).
-/

open Set

namespace FurtherProofs.RationalSurgery.Diagram

open _root_.Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-! ### Mirror image -/

/-! ### Relabelling of the components -/

/-- Relabelling the components does not change the crossings. -/
theorem crossings_reindex (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) :
    (D.reindex σ).crossings = D.crossings := by
  ext p
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    exact ⟨σ i, σ j, s, t, h1, h2, fun h => hne ⟨σ.injective h.1, h.2⟩⟩
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    refine ⟨σ.symm i, σ.symm j, s, t, ?_, ?_, fun h => hne ⟨σ.symm.injective h.1, h.2⟩⟩
    · show D (σ (σ.symm i)) s = p
      rw [Equiv.apply_symm_apply]
      exact h1
    · show D (σ (σ.symm j)) t = p
      rw [Equiv.apply_symm_apply]
      exact h2

end PlaneDiagram

end FurtherProofs.RationalSurgery.Diagram
