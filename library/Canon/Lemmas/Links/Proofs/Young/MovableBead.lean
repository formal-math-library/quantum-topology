import Canon.Lemmas.Hecke.Bead.Path
import Canon.Published.Young.MovableBead

/-!
# Movable beads on a circle

The paths of bead configurations on a circle use the condition `HeckeAlgebraB.Bead.Movable` for a
finite set of residues modulo `l`. It is the condition `Published.Young.IsMovableBead` for the set
of these residues.

## Main results

* `Published.Links.MovableBead.movable_iff`: the two conditions are equivalent.
-/

namespace Published.Links.MovableBead

/-- **Movable beads.** For beads on the residues modulo `l`, the condition
`HeckeAlgebraB.Bead.Movable` on the bead at a position is `Published.Young.IsMovableBead`. -/
theorem movable_iff {l : ℕ} {B : Finset (ZMod l)} {a : ZMod l} :
    HeckeAlgebraB.Bead.Movable B a ↔ Young.IsMovableBead (B : Set (ZMod l)) a := Iff.rfl

end Published.Links.MovableBead
