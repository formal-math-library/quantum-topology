import Canon.Braid.Band
import Canon.Lemmas.BraidGroup.BandGenerator
import Canon.Lemmas.Links.Proofs.Braid.Words
import Canon.Other.Proofs.Braid.GarsideElement

/-!
# The dual Garside element of the braid group

The dual Garside element `δ`, the product of all Artin generators in decreasing order, is defined
in each of the three presentations of the braid group that the library holds: as
`Braid.dualGarside`, `BraidGroup.dualGarside` and `Canon.BraidGroup.dualGarsideElement`. The
isomorphisms of the braid groups that keep the generators carry these elements to each other.

## Main results

* `Published.Links.Braid.groupEquiv_dualGarside`: `Braid.dualGarside` corresponds to
  `Canon.BraidGroup.dualGarsideElement`.
* `Published.Links.Braid.coxeterEquiv_dualGarside`: so does `BraidGroup.dualGarside`.
-/

namespace Published.Links.Braid

/-- **The dual Garside elements agree**: the isomorphism `Bridge.Braid.groupEquiv` of the two braid
groups on `n` strands, which keeps the Artin generators, sends `Braid.dualGarside n` to
`Canon.BraidGroup.dualGarsideElement n`. -/
theorem groupEquiv_dualGarside (n : ℕ) :
    Bridge.Braid.groupEquiv n (_root_.Braid.dualGarside n) =
      Canon.BraidGroup.dualGarsideElement n := by
  have hf : (List.finRange (n - 1)).filter (fun k => 0 ≤ k.val ∧ k.val < n - 1) =
      List.finRange (n - 1) := List.filter_eq_self.2 fun k _ => by simp
  rw [_root_.Braid.dualGarside, _root_.Braid.descendingSegment, hf, map_list_prod, List.map_map,
    Canon.BraidGroup.dualGarsideElement]
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.length_ofFn] at h₂
  simp [show n - 1 - 1 - i = n - 2 - i by omega]

/-- The isomorphism `coxeterEquiv` of the two braid groups on `n` strands, which keeps the
generators, sends the dual Garside element `BraidGroup.dualGarside n` to
`Canon.BraidGroup.dualGarsideElement n`. -/
theorem coxeterEquiv_dualGarside (n : ℕ) :
    coxeterEquiv n (_root_.BraidGroup.dualGarside n) =
      Canon.BraidGroup.dualGarsideElement n := by
  rw [_root_.BraidGroup.dualGarside, map_list_prod, List.map_map,
    Canon.BraidGroup.dualGarsideElement]
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.length_ofFn] at h₂
  simp [_root_.BraidGroup.bandGenerator_adjacentLetter, Fin.rev,
    show n - 1 - (i + 1) = n - 2 - i by omega]

end Published.Links.Braid
