/-
The signs of the squares between the two sides of a set of cubes.
-/
import Canon.Lemmas.FloerLinks.Detection.LabelChains.Coboundary

/-!
# The sign of a sampled square

A sampled sheet consists of squares between two cubes on different sides of a set of cubes.  Such
a square gets the sign with which its negative side is the one outside the set.

## Main definitions

* `FloerLinks.Detection.sideSign`: the sign with negative side outside a set of cubes.
-/

open Grid.Cubical

namespace FloerLinks.Detection

/-- The sign of a square with which its negative side is the one outside the set. -/
def sideSign (A : Vertex → Bool) (s : Square) : ℤˣ :=
  if A (s.cubeOn true) then
    if s.plane.orientation = 1 then 1 else -1
  else if s.plane.orientation = 1 then -1 else 1

/-- With this sign a square between the two sides has the set on its positive side. -/
theorem side_sideSign {A : Vertex → Bool} {s : Square}
    (h : A (s.cubeOn true) ≠ A (s.cubeOn false)) :
    A (s.cubeOn (s.negSide (sideSign A s))) = false ∧
      A (s.cubeOn !(s.negSide (sideSign A s))) = true := by
  have ho : s.plane.orientation = 1 ∨ s.plane.orientation = -1 := by
    cases s.plane <;> simp [Plane.orientation]
  rcases ho with e | e <;> cases ht : A (s.cubeOn true) <;> cases hf : A (s.cubeOn false) <;>
    simp [ht, hf, sideSign, Square.negSide, e] at h ⊢

end FloerLinks.Detection
