import Canon.Lemmas.Dowlin.DesignedBase
import Canon.Lemmas.Dowlin.DesignedModel
import Canon.Lemmas.Khovanov.Transverse.OrientedCycle
import Canon.Published3.Braid.SwitchCrossings

/-!
# The word and the oriented smoothing of a designed grid

The designed grid of a braid word `w` lies over the cube of resolutions of the closure of the word
`Grid.BraidGrid.flipWord w` with all signs changed. This word comes from `w` by switching all
crossings. At every letter of `w` the grid has a block with two fillings, one for the crossing and
one for its oriented smoothing; the choice `Grid.BraidGrid.orientedChoice w` of the oriented
smoothing at every block is the Seifert resolution of the closure of `w`.

## Main results

* `Published3.Links.DesignedWord.flipWord_eq_switchCrossings`: the word with all signs changed is
  the word with all crossings switched.
* `Published3.Links.DesignedWord.orientedChoice_eq_seifertResolution`: the choice of the oriented
  smoothing is the Seifert resolution of the closure.
* `Published3.Links.DesignedWord.seifertResolution_flipWord`: the Seifert resolution of the closure
  of the word with all signs changed is the opposite choice.
-/

open Grid.BraidGrid

namespace Published3.Links.DesignedWord

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- Changing all signs of a braid word switches all crossings. -/
theorem flipWord_eq_switchCrossings : flipWord w = switchBraidCrossings w Finset.univ := by
  refine List.ext_getElem (by simp [switchBraidCrossings]) fun i h₁ h₂ => ?_
  simp [switchBraidCrossings]

/-- The choice of the oriented smoothing at every block of the designed grid is the Seifert
resolution of the closure of the word. -/
theorem orientedChoice_eq_seifertResolution :
    orientedChoice w = (Braid.closureDiagram w).seifertResolution (Braid.closureOrientation w) :=
  (KhovanovB.seifertResolution_closureDiagram w).symm

/-- The Seifert resolution of the closure of the word with all signs changed is opposite, at every
crossing, to the choice of the oriented smoothing. -/
theorem seifertResolution_flipWord (t : Fin w.length) :
    (Braid.closureDiagram (flipWord w)).seifertResolution (Braid.closureOrientation (flipWord w))
      (t.cast (length_flipWord w).symm) = !orientedChoice w t := by
  have h : ((flipWord w).get (t.cast (length_flipWord w).symm)).2 = !(w.get t).2 := by simp
  rw [KhovanovB.seifertResolution_closureDiagram]
  exact congrArg not h

end Published3.Links.DesignedWord
