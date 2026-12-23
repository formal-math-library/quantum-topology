/-
The dumbbell graph with no plaquette.
-/
import Canon.LatticeConjectures.PlaquetteCurves
import Canon.Lemmas.CombinatorialMap.DumbbellPlaquette

/-!
# The dumbbell graph with no plaquette

* `LatticeConjectures.bareDumbbell`: the empty family of curves on the dumbbell, for which the
  ground space is cut out by the vertices alone.
-/

namespace LatticeConjectures

open CombinatorialMapB Dumbbell

/-- No curve at all on the dumbbell. -/
def bareDumbbell : PlaquetteCurves dumbbell Empty where
  trivalent := by decide +kernel
  mid _ _ := 0
  corner _ := 0
  chord := Equiv.refl _
  start := Empty.elim
  chord_chord _ := rfl
  chord_ne x := by obtain ⟨d, c, top, i⟩ := x; cases c <;> exact i.elim0
  chord_vert _ := rfl
  chord_sheet _ := rfl
  noncrossing x := by obtain ⟨d, c, top, i⟩ := x; cases c <;> exact i.elim0
  start_mid p := p.elim
  cover x := by obtain ⟨d, c, top, i⟩ := x; cases c <;> exact i.elim0

end LatticeConjectures
