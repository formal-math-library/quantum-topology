/-
Mirror images of linear chord diagrams: the notion of the proofs and the official one.
-/
import Canon.Lemmas.FiniteTypeBound.RegularSpanning
import Canon.Published2.LinearChord.Mirror

/-!
# Mirror images of linear chord diagrams

The proofs obtain the mirror image of a linear chord diagram by renumbering its endpoints backwards.
The official mirror image reverses the orientation of the line.

## Main results

* `Published2.Links.LinearChord.mirrored_eq_mirror`: the two mirror images are equal.
-/

namespace Published2.Links.LinearChord

/-- For every linear chord diagram the mirror image of the proofs is the official one. -/
theorem mirrored_eq_mirror (D : LinearChordDiagram) :
    D.mirrored = Published2.LinearChord.mirror D := by
  refine LinearChordDiagram.ext rfl (funext fun i => ?_)
  show _ = if i < 2 * D.degree then 2 * D.degree - 1 - D.pair (2 * D.degree - 1 - i) else i
  split_ifs with h
  · exact D.pair_mirrored h
  · exact (D.mirrored.pair_eq_self i).2 (not_lt.1 h)

end Published2.Links.LinearChord
