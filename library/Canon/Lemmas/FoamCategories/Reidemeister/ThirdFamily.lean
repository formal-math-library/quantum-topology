/-
Differences of two maps of a third move, in all placed diagrams.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.PlacedMaps

/-!
# Differences of maps of a third move

Two maps of a third move exist whatever lies outside the disc.  Their difference, read among the
five crossings of a placed diagram, is a family of maps between the corners of two cubes: one list
of pieces in the disc gives it in all diagrams, it is a chain map that keeps both degrees, it
vanishes between the corners without thick edges, and it is filtered by the degree at the crossing
passed.

* `KhovanovStudies.LasagnaBraid.IsThirdDifference`: these families.

This file contains a helper definition only.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.BraidModel GlFoam.BraidCorner FloerLinks.ThirdMove

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

/-- The family has the properties of the difference of two maps of a third move, between the cubes
of the sides `l` and `!l`, switched at the crossings `w` and `w'`, where the crossing passed is `i`,
and `j` after the move. -/
structure IsThirdDifference (l : Bool) (w w' : Fin 3 → Bool) (i j : Fin 3)
    (d : ∀ (P : Placed) o x y, PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N (!l) o y) :
    Prop where
  /-- One list of pieces gives each component in all placed diagrams. -/
  terms : ∀ x y, HasTerms fun P o => d P o x y
  /-- The components keep the degree of foams. -/
  mem_part : ∀ P o x y k v, v ∈ StateSpace.part N ℤ _ k → d P o x y v ∈ StateSpace.part N ℤ _ k
  /-- It is a chain map. -/
  comm : ∀ P o v, crossMap (d P o) ((placedCube P N l o).switchedDiff w v) =
    (placedCube P N (!l) o).switchedDiff w' (crossMap (d P o) v)
  /-- It vanishes between the corners without thick edges. -/
  none : ∀ P o, d P o .none .none = 0
  /-- It does not lower the degree at the crossing passed. -/
  filter : ∀ P o x y, x.mask i = (if w i then 1 else 0) → y.mask j = (if w' j then 0 else 1) →
    d P o x y = 0
  /-- It keeps the homological degree. -/
  height : ∀ P o x y, switchedHeight w x ≠ switchedHeight w' y → d P o x y = 0

end KhovanovStudies.LasagnaBraid
