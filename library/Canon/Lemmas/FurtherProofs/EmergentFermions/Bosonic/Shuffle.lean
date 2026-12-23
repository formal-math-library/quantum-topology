import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Cochains
import Mathlib.Tactic.Abel

/-!
# Cochains on a product of two sets of vertices

The values of a cochain on the shuffles of two simplices are maps of complexes, and a cocycle on
simplices of a product is the sum of its values on the shuffles of the faces of the two factors up
to the coboundary of an explicit homotopy.
-/

namespace FurtherProofs.EmergentFermions

variable {ι V A : Type} [AddCommGroup A]

section Three

variable (f : ι × V → ι × V → ι × V → ι × V → A)

/-- The value of a cochain of degree three on the product of a triangle and an edge. -/
def shuffleTwoOne (i j k : ι) (x y : V) : A :=
  f (i, x) (j, x) (k, x) (k, y) - f (i, x) (j, x) (j, y) (k, y) + f (i, x) (i, y) (j, y) (k, y)

/-- The value of a cochain of degree three on the product of an edge and a triangle. -/
def shuffleOneTwo (i j : ι) (x y z : V) : A :=
  f (i, x) (j, x) (j, y) (j, z) - f (i, x) (i, y) (j, y) (j, z) + f (i, x) (i, y) (i, z) (j, z)

/-- The homotopy between a cochain of degree three and its values on products. -/
def homotopyTwo (a b c : ι × V) : A :=
  f a b (b.1, c.2) c - f a (a.1, c.2) (b.1, c.2) c - f a (a.1, b.2) b (b.1, c.2) +
    f a (a.1, b.2) (a.1, c.2) (b.1, c.2)

theorem shuffle_deltaThree (i j k : ι) (x y z : V) :
    deltaThree f (i, x) (j, x) (k, x) (k, y) (k, z) -
      deltaThree f (i, x) (j, x) (j, y) (k, y) (k, z) +
      deltaThree f (i, x) (j, x) (j, y) (j, z) (k, z) +
      deltaThree f (i, x) (i, y) (j, y) (k, y) (k, z) -
      deltaThree f (i, x) (i, y) (j, y) (j, z) (k, z) +
      deltaThree f (i, x) (i, y) (i, z) (j, z) (k, z) =
      shuffleOneTwo f j k x y z - shuffleOneTwo f i k x y z + shuffleOneTwo f i j x y z +
        (shuffleTwoOne f i j k y z - shuffleTwoOne f i j k x z + shuffleTwoOne f i j k x y) := by
  simp only [deltaThree, shuffleOneTwo, shuffleTwoOne]
  abel

variable {f} in
/-- A cocycle of degree three is the sum of its values on products up to a coboundary. -/
theorem eq_deltaTwo_homotopyTwo (hf : ∀ a b c d e, deltaThree f a b c d e = 0) (i j k l : ι)
    (x y z u : V) : f (i, x) (j, y) (k, z) (l, u) =
      deltaTwo (homotopyTwo f) (i, x) (j, y) (k, z) (l, u) + f (i, x) (i, y) (i, z) (i, u) +
        shuffleOneTwo f i j y z u + shuffleTwoOne f i j k z u + f (i, u) (j, u) (k, u) (l, u) := by
  simp only [deltaThree, deltaTwo, homotopyTwo, shuffleOneTwo, shuffleTwoOne] at hf ⊢
  linear_combination (norm := abel)
    -hf (i, x) (j, y) (k, z) (k, u) (l, u) + hf (i, x) (j, y) (j, u) (k, u) (l, u) -
      hf (i, x) (i, u) (j, u) (k, u) (l, u) + hf (i, x) (j, y) (j, z) (k, z) (k, u) -
      hf (i, x) (j, y) (j, z) (j, u) (k, u) - hf (i, x) (i, z) (j, z) (k, z) (k, u) +
      hf (i, x) (i, z) (j, z) (j, u) (k, u) - hf (i, x) (i, z) (i, u) (j, u) (k, u) -
      hf (i, x) (i, y) (j, y) (j, z) (j, u) + hf (i, x) (i, y) (i, z) (j, z) (j, u) -
      hf (i, x) (i, y) (i, z) (i, u) (j, u)

end Three

section Four

variable (f : ι × V → ι × V → ι × V → ι × V → ι × V → A)

/-- The value of a cochain of degree four on the product of two triangles. -/
def shuffleTwoTwo (i j k : ι) (x y z : V) : A :=
  f (i, x) (j, x) (k, x) (k, y) (k, z) - f (i, x) (j, x) (j, y) (k, y) (k, z) +
    f (i, x) (j, x) (j, y) (j, z) (k, z) + f (i, x) (i, y) (j, y) (k, y) (k, z) -
    f (i, x) (i, y) (j, y) (j, z) (k, z) + f (i, x) (i, y) (i, z) (j, z) (k, z)

/-- The value of a cochain of degree four on the product of a tetrahedron and an edge. -/
def shuffleThreeOne (i j k l : ι) (x y : V) : A :=
  f (i, x) (j, x) (k, x) (l, x) (l, y) - f (i, x) (j, x) (k, x) (k, y) (l, y) +
    f (i, x) (j, x) (j, y) (k, y) (l, y) - f (i, x) (i, y) (j, y) (k, y) (l, y)

/-- The value of a cochain of degree four on the product of an edge and a tetrahedron. -/
def shuffleOneThree (i j : ι) (x y z u : V) : A :=
  f (i, x) (j, x) (j, y) (j, z) (j, u) - f (i, x) (i, y) (j, y) (j, z) (j, u) +
    f (i, x) (i, y) (i, z) (j, z) (j, u) - f (i, x) (i, y) (i, z) (i, u) (j, u)

/-- The homotopy between a cochain of degree four and its values on products. -/
def homotopyThree (a b c d : ι × V) : A :=
  -f a b c (c.1, d.2) d + f a b (b.1, d.2) (c.1, d.2) d - f a (a.1, d.2) (b.1, d.2) (c.1, d.2) d +
    f a b (b.1, c.2) c (c.1, d.2) - f a b (b.1, c.2) (b.1, d.2) (c.1, d.2) -
    f a (a.1, c.2) (b.1, c.2) c (c.1, d.2) + f a (a.1, c.2) (b.1, c.2) (b.1, d.2) (c.1, d.2) -
    f a (a.1, c.2) (a.1, d.2) (b.1, d.2) (c.1, d.2) - f a (a.1, b.2) b (b.1, c.2) (b.1, d.2) +
    f a (a.1, b.2) (a.1, c.2) (b.1, c.2) (b.1, d.2) -
    f a (a.1, b.2) (a.1, c.2) (a.1, d.2) (b.1, d.2)

theorem shuffleTwoThree_deltaFour (i j k : ι) (x y z u : V) :
    deltaFour f (i, x) (j, x) (k, x) (k, y) (k, z) (k, u) -
      deltaFour f (i, x) (j, x) (j, y) (k, y) (k, z) (k, u) +
      deltaFour f (i, x) (j, x) (j, y) (j, z) (k, z) (k, u) -
      deltaFour f (i, x) (j, x) (j, y) (j, z) (j, u) (k, u) +
      deltaFour f (i, x) (i, y) (j, y) (k, y) (k, z) (k, u) -
      deltaFour f (i, x) (i, y) (j, y) (j, z) (k, z) (k, u) +
      deltaFour f (i, x) (i, y) (j, y) (j, z) (j, u) (k, u) +
      deltaFour f (i, x) (i, y) (i, z) (j, z) (k, z) (k, u) -
      deltaFour f (i, x) (i, y) (i, z) (j, z) (j, u) (k, u) +
      deltaFour f (i, x) (i, y) (i, z) (i, u) (j, u) (k, u) =
      shuffleOneThree f j k x y z u - shuffleOneThree f i k x y z u +
        shuffleOneThree f i j x y z u +
        (shuffleTwoTwo f i j k y z u - shuffleTwoTwo f i j k x z u + shuffleTwoTwo f i j k x y u -
          shuffleTwoTwo f i j k x y z) := by
  simp only [deltaFour, shuffleOneThree, shuffleTwoTwo]
  abel

theorem shuffleThreeTwo_deltaFour (i j k l : ι) (x y z : V) :
    deltaFour f (i, x) (j, x) (k, x) (l, x) (l, y) (l, z) -
      deltaFour f (i, x) (j, x) (k, x) (k, y) (l, y) (l, z) +
      deltaFour f (i, x) (j, x) (k, x) (k, y) (k, z) (l, z) +
      deltaFour f (i, x) (j, x) (j, y) (k, y) (l, y) (l, z) -
      deltaFour f (i, x) (j, x) (j, y) (k, y) (k, z) (l, z) +
      deltaFour f (i, x) (j, x) (j, y) (j, z) (k, z) (l, z) -
      deltaFour f (i, x) (i, y) (j, y) (k, y) (l, y) (l, z) +
      deltaFour f (i, x) (i, y) (j, y) (k, y) (k, z) (l, z) -
      deltaFour f (i, x) (i, y) (j, y) (j, z) (k, z) (l, z) +
      deltaFour f (i, x) (i, y) (i, z) (j, z) (k, z) (l, z) =
      shuffleTwoTwo f j k l x y z - shuffleTwoTwo f i k l x y z + shuffleTwoTwo f i j l x y z -
        shuffleTwoTwo f i j k x y z -
        (shuffleThreeOne f i j k l y z - shuffleThreeOne f i j k l x z +
          shuffleThreeOne f i j k l x y) := by
  simp only [deltaFour, shuffleThreeOne, shuffleTwoTwo]
  abel

theorem shuffleFourOne_deltaFour (i j k l m : ι) (x y : V) :
    deltaFour f (i, x) (j, x) (k, x) (l, x) (m, x) (m, y) -
      deltaFour f (i, x) (j, x) (k, x) (l, x) (l, y) (m, y) +
      deltaFour f (i, x) (j, x) (k, x) (k, y) (l, y) (m, y) -
      deltaFour f (i, x) (j, x) (j, y) (k, y) (l, y) (m, y) +
      deltaFour f (i, x) (i, y) (j, y) (k, y) (l, y) (m, y) =
      shuffleThreeOne f j k l m x y - shuffleThreeOne f i k l m x y +
        shuffleThreeOne f i j l m x y - shuffleThreeOne f i j k m x y +
        shuffleThreeOne f i j k l x y +
        (f (i, y) (j, y) (k, y) (l, y) (m, y) - f (i, x) (j, x) (k, x) (l, x) (m, x)) := by
  simp only [deltaFour, shuffleThreeOne]
  abel

variable {f} in
/-- A cocycle of degree four is the sum of its values on products up to a coboundary. -/
theorem eq_deltaThree_homotopyThree (hf : ∀ a b c d e g, deltaFour f a b c d e g = 0)
    (i j k l m : ι) (x y z u w : V) : f (i, x) (j, y) (k, z) (l, u) (m, w) =
      deltaThree (homotopyThree f) (i, x) (j, y) (k, z) (l, u) (m, w) +
        f (i, x) (i, y) (i, z) (i, u) (i, w) + shuffleOneThree f i j y z u w +
        shuffleTwoTwo f i j k z u w + shuffleThreeOne f i j k l u w +
        f (i, w) (j, w) (k, w) (l, w) (m, w) := by
  simp only [deltaThree, deltaFour, homotopyThree, shuffleOneThree, shuffleTwoTwo,
    shuffleThreeOne] at hf ⊢
  linear_combination (norm := abel)
    hf (i, x) (j, y) (k, z) (l, u) (l, w) (m, w) - hf (i, x) (j, y) (k, z) (k, w) (l, w) (m, w) +
      hf (i, x) (j, y) (j, w) (k, w) (l, w) (m, w) - hf (i, x) (i, w) (j, w) (k, w) (l, w) (m, w) -
      hf (i, x) (j, y) (k, z) (k, u) (l, u) (l, w) + hf (i, x) (j, y) (k, z) (k, u) (k, w) (l, w) +
      hf (i, x) (j, y) (j, u) (k, u) (l, u) (l, w) - hf (i, x) (j, y) (j, u) (k, u) (k, w) (l, w) +
      hf (i, x) (j, y) (j, u) (j, w) (k, w) (l, w) - hf (i, x) (i, u) (j, u) (k, u) (l, u) (l, w) +
      hf (i, x) (i, u) (j, u) (k, u) (k, w) (l, w) - hf (i, x) (i, u) (j, u) (j, w) (k, w) (l, w) +
      hf (i, x) (i, u) (i, w) (j, w) (k, w) (l, w) + hf (i, x) (j, y) (j, z) (k, z) (k, u) (k, w) -
      hf (i, x) (j, y) (j, z) (j, u) (k, u) (k, w) + hf (i, x) (j, y) (j, z) (j, u) (j, w) (k, w) -
      hf (i, x) (i, z) (j, z) (k, z) (k, u) (k, w) + hf (i, x) (i, z) (j, z) (j, u) (k, u) (k, w) -
      hf (i, x) (i, z) (j, z) (j, u) (j, w) (k, w) - hf (i, x) (i, z) (i, u) (j, u) (k, u) (k, w) +
      hf (i, x) (i, z) (i, u) (j, u) (j, w) (k, w) - hf (i, x) (i, z) (i, u) (i, w) (j, w) (k, w) -
      hf (i, x) (i, y) (j, y) (j, z) (j, u) (j, w) + hf (i, x) (i, y) (i, z) (j, z) (j, u) (j, w) -
      hf (i, x) (i, y) (i, z) (i, u) (j, u) (j, w) + hf (i, x) (i, y) (i, z) (i, u) (i, w) (j, w)

end Four

end FurtherProofs.EmergentFermions
