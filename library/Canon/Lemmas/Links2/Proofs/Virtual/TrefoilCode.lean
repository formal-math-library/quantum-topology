/-
The raw code of the virtual trefoil.
-/
import Canon.Lemmas.Diagram.Raw.Examples
import Canon.Lemmas.GaussDiagram.RawCode
import Canon.Published2.VirtualLink.Trefoil

/-!
# The raw code of the virtual trefoil

The proofs record the virtual trefoil as a raw code, `Diagram.RawPD.virtualTrefoil`.  The official
datum is its Gauss diagram `Published2.VirtualLink.virtualTrefoilDiagram s`, which has a raw code as
every Gauss diagram does.  For the positive virtual trefoil the two codes are the same, except that
the ends at the crossings are counted from different strands.

## Main result

* `Published2.Links.Virtual.rawCode_virtualTrefoilDiagram`: the relabelling of the one code to the
  other.
-/

open Diagram

namespace Published2.Links.Virtual

/-- The renaming of the ends at the two crossings: the end `i` becomes the end `i + 1`. -/
def turn (d : Fin 2 × ZMod 4) : Fin 2 × ZMod 4 := (d.1, d.2 + 1)

/-- **The virtual trefoil.**  The raw code of the Gauss diagram of the positive virtual trefoil is
the raw code of the proofs, with the ends at the crossings renamed: the renaming takes arcs to arcs
and upper strands to upper strands, and both codes have no circle without crossings. -/
theorem rawCode_virtualTrefoilDiagram :
    (VirtualLink.virtualTrefoilDiagram 1).rawCode.edge ∘ turn = turn ∘ RawPD.virtualTrefoil.edge ∧
      (VirtualLink.virtualTrefoilDiagram 1).rawCode.isOver ∘ turn = RawPD.virtualTrefoil.isOver ∧
      (VirtualLink.virtualTrefoilDiagram 1).rawCode.loops = 0 ∧ RawPD.virtualTrefoil.loops = 0 := by
  refine ⟨funext fun ⟨c, i⟩ => ?_, funext fun ⟨c, i⟩ => ?_, by decide, rfl⟩ <;>
    fin_cases c <;> fin_cases i <;> rfl

end Published2.Links.Virtual
