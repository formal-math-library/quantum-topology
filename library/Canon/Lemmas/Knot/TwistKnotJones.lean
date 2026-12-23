/-
The Jones polynomial tells the small twist knots apart.
-/
import Canon.Diagram.Presents
import Canon.Diagram.Rational
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Knot.TwistKnotPlats
import Canon.Lemmas.LinkPoly.JonesInvariance
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.LinkPoly.JonesTableNat

/-!
# The Jones polynomial of the small twist knots

The value of the Jones polynomial at a unit of a commutative ring is the same on all diagrams of
a link of the 3-sphere.  This file computes the value at `t ^ (1 / 2) = 2` in `ℤ/101` for the
2-bridge diagrams with two bands of `2` and `2`, of `2` and `3`, and of `2` and `4` crossings,
for each handedness of the bands:

| list       | value | the same value as        |
|------------|-------|--------------------------|
| `[2, 2]`   | `57`  | (figure-eight knot)      |
| `[-2, -2]` | `57`  | `[2, 2]`                 |
| `[2, -2]`  | `48`  | (left-handed trefoil)    |
| `[-2, 2]`  | `14`  | (right-handed trefoil)   |
| `[2, 3]`   | `20`  | (knot `5_2`)             |
| `[-2, -3]` | `32`  | (its mirror image)       |
| `[2, -3]`  | `57`  | `[2, 2]`                 |
| `[-2, 3]`  | `57`  | `[2, 2]`                 |
| `[2, 4]`   | `44`  | (knot `6_1`)             |
| `[-2, -4]` | `10`  | (its mirror image)       |
| `[2, -4]`  | `32`  | `[-2, -3]`               |
| `[-2, 4]`  | `20`  | `[2, 3]`                 |

The unknot has the value `1`.  Hence a knot of the 3-sphere has at most one of the values
`1`, `57`, `48`, `14`, `20`, `32`, `44`, `10`, and the diagrams of different rows with different
values are never diagrams of one knot.

## Main results

* `LinkPoly.jonesAt_eq_of_isDiagramOfSphere`: the value of the Jones polynomial at a unit is the
  same on two diagrams of one link of the 3-sphere.
* `Knot.TwistKnotJones.jonesAt_twoBridge_two_three` and its analogues: the values of the table,
  for every orientation of the diagram.
* `Knot.TwistKnotJones.jonesAt_of_isDiagramOfSphere_unknot`: every diagram of the unknot of the
  3-sphere has the value `1`.
* `Knot.TwistKnotJones.jones_twoBridge_two_two`, `jones_twoBridge_two_four`: the Jones polynomials
  of the diagrams of `[2, 2]` and `[2, 4]`, for every orientation:
  `t ^ (-2) - t ^ (-1) + 1 - t + t ^ 2` for the figure-eight knot and
  `t ^ (-2) - t ^ (-1) + 2 - 2 t + t ^ 2 - t ^ 3 + t ^ 4` for the knot `6_1`.
* `Knot.TwistKnotJones.jones_twoBridge_two_neg_two`: the diagram of `[2, -2]`, with two bands of
  the same handedness, has the Jones polynomial `-t ^ (-4) + t ^ (-3) + t ^ (-1)` of the
  left-handed trefoil.
* `Knot.TwistKnotJones.jones_of_twoBridge_two_two` and its analogues: every diagram of a knot
  that has one of these three diagrams has the Jones polynomial of that diagram.
-/

open scoped Manifold

namespace LinkPoly

open Diagram

/-- The value of the Jones polynomial at a unit of a commutative ring is the same on two oriented
diagrams of one link of the 3-sphere. -/
theorem jonesAt_eq_of_isDiagramOfSphere {R : Type*} [CommRing R] (x : Rˣ) {k : ℕ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} {D D' : PD}
    {o : D.Orientation} {o' : D'.Orientation} (h : D.IsDiagramOfSphere o K)
    (h' : D'.IsDiagramOfSphere o' K) : jonesAt x D o = jonesAt x D' o' := by
  obtain ⟨L, hL, hD⟩ := h
  exact jonesAt_eq_of_isDiagramOf x hD (h'.isDiagramOf hL)

end LinkPoly

namespace Knot

namespace TwistKnotJones

open Diagram LinkPoly

/-- The unit `2` of `ℤ/101`, with inverse `51`. -/
def two : (ZMod 101)ˣ := ⟨2, 51, by decide, by decide⟩

/-- The arcs of the 2-bridge diagrams with bands of `2` and `2` crossings: the entry `4 c + i` is
the dart joined to the dart `(c, i)`. -/
def arcsFour : List (ℕ × ℕ) :=
  [(2, 1), (3, 0), (1, 1), (1, 0), (0, 3), (0, 2), (3, 3), (2, 2), (3, 1), (0, 0), (1, 3), (3, 2),
    (0, 1), (2, 0), (2, 3), (1, 2)]

/-- Directions of the darts of the 2-bridge diagrams with bands of `2` and `2` crossings, for one
of the two orientations: the entry `4 c + i` tells whether the curve leaves the crossing `c` at
the dart `(c, i)`. -/
def outFour : List Bool :=
  [true, false, false, true, false, true, true, false, false, false, true, true, true, true,
    false, false]

/-- The arcs of the 2-bridge diagrams with bands of `2` and `3` crossings. -/
def arcsFive : List (ℕ × ℕ) :=
  [(3, 1), (4, 0), (1, 1), (1, 0), (0, 3), (0, 2), (2, 1), (2, 0), (1, 3), (1, 2), (4, 3), (3, 2),
    (4, 1), (0, 0), (2, 3), (4, 2), (0, 1), (3, 0), (3, 3), (2, 2)]

/-- Directions of the darts of the 2-bridge diagrams with bands of `2` and `3` crossings, for one
of the two orientations. -/
def outFive : List Bool :=
  [true, false, false, true, false, true, true, false, true, false, false, true, true, false,
    false, true, true, false, false, true]

/-- The arcs of the 2-bridge diagrams with bands of `2` and `4` crossings. -/
def arcsSix : List (ℕ × ℕ) :=
  [(4, 1), (5, 0), (1, 1), (1, 0), (0, 3), (0, 2), (2, 1), (2, 0), (1, 3), (1, 2), (3, 1), (3, 0),
    (2, 3), (2, 2), (5, 3), (4, 2), (5, 1), (0, 0), (3, 3), (5, 2), (0, 1), (4, 0), (4, 3), (3, 2)]

/-- Directions of the darts of the 2-bridge diagrams with bands of `2` and `4` crossings, for one
of the two orientations. -/
def outSix : List Bool :=
  [true, false, false, true, false, true, true, false, true, false, false, true, false, true,
    true, false, false, false, true, true, true, true, false, false]

/-! ### The values on the diagrams -/

/-- The 2-bridge diagram of `[2, 2]`, a diagram of the figure-eight knot: the value `57`. -/
theorem jonesAt_twoBridge_two_two (o : (twoBridge [2, 2]).Orientation) :
    jonesAt two (twoBridge [2, 2]) o = 57 :=
  jonesAt_eq_of_natTables two _ arcsFour outFour 57 (by decide +kernel) o

/-- The 2-bridge diagram of `[-2, -2]`, the mirror image of the former: the value `57`. -/
theorem jonesAt_twoBridge_neg_two_neg_two (o : (twoBridge [-2, -2]).Orientation) :
    jonesAt two (twoBridge [-2, -2]) o = 57 :=
  jonesAt_eq_of_natTables two _ arcsFour outFour 57 (by decide +kernel) o

/-- The 2-bridge diagram of `[2, -2]`, whose two bands have the same handedness: the value `48`
of the left-handed trefoil. -/
theorem jonesAt_twoBridge_two_neg_two (o : (twoBridge [2, -2]).Orientation) :
    jonesAt two (twoBridge [2, -2]) o = 48 :=
  jonesAt_eq_of_natTables two _ arcsFour outFour 48 (by decide +kernel) o

/-- The 2-bridge diagram of `[-2, 2]`, the mirror image of the former: the value `14` of the
right-handed trefoil. -/
theorem jonesAt_twoBridge_neg_two_two (o : (twoBridge [-2, 2]).Orientation) :
    jonesAt two (twoBridge [-2, 2]) o = 14 :=
  jonesAt_eq_of_natTables two _ arcsFour outFour 14 (by decide +kernel) o

/-- The 2-bridge diagram of `[2, 3]`, the alternating diagram of the knot `5_2`: the
value `20`. -/
theorem jonesAt_twoBridge_two_three (o : (twoBridge [2, 3]).Orientation) :
    jonesAt two (twoBridge [2, 3]) o = 20 :=
  jonesAt_eq_of_natTables two _ arcsFive outFive 20 (by decide +kernel) o

/-- The 2-bridge diagram of `[-2, -3]`, the mirror image of the former: the value `32`. -/
theorem jonesAt_twoBridge_neg_two_neg_three (o : (twoBridge [-2, -3]).Orientation) :
    jonesAt two (twoBridge [-2, -3]) o = 32 :=
  jonesAt_eq_of_natTables two _ arcsFive outFive 32 (by decide +kernel) o

/-- The 2-bridge diagram of `[2, -3]`, whose two bands have the same handedness: the value `57`
of the diagram of `[2, 2]`. -/
theorem jonesAt_twoBridge_two_neg_three (o : (twoBridge [2, -3]).Orientation) :
    jonesAt two (twoBridge [2, -3]) o = 57 :=
  jonesAt_eq_of_natTables two _ arcsFive outFive 57 (by decide +kernel) o

/-- The 2-bridge diagram of `[-2, 3]`, the mirror image of the former: the value `57`. -/
theorem jonesAt_twoBridge_neg_two_three (o : (twoBridge [-2, 3]).Orientation) :
    jonesAt two (twoBridge [-2, 3]) o = 57 :=
  jonesAt_eq_of_natTables two _ arcsFive outFive 57 (by decide +kernel) o

/-- The 2-bridge diagram of `[2, 4]`, the alternating diagram of the knot `6_1`: the
value `44`. -/
theorem jonesAt_twoBridge_two_four (o : (twoBridge [2, 4]).Orientation) :
    jonesAt two (twoBridge [2, 4]) o = 44 :=
  jonesAt_eq_of_natTables two _ arcsSix outSix 44 (by decide +kernel) o

/-- The 2-bridge diagram of `[-2, -4]`, the mirror image of the former: the value `10`. -/
theorem jonesAt_twoBridge_neg_two_neg_four (o : (twoBridge [-2, -4]).Orientation) :
    jonesAt two (twoBridge [-2, -4]) o = 10 :=
  jonesAt_eq_of_natTables two _ arcsSix outSix 10 (by decide +kernel) o

/-- The 2-bridge diagram of `[2, -4]`, whose two bands have the same handedness: the value `32`
of the diagram of `[-2, -3]`. -/
theorem jonesAt_twoBridge_two_neg_four (o : (twoBridge [2, -4]).Orientation) :
    jonesAt two (twoBridge [2, -4]) o = 32 :=
  jonesAt_eq_of_natTables two _ arcsSix outSix 32 (by decide +kernel) o

/-- The 2-bridge diagram of `[-2, 4]`, the mirror image of the former: the value `20` of the
diagram of `[2, 3]`. -/
theorem jonesAt_twoBridge_neg_two_four (o : (twoBridge [-2, 4]).Orientation) :
    jonesAt two (twoBridge [-2, 4]) o = 20 :=
  jonesAt_eq_of_natTables two _ arcsSix outSix 20 (by decide +kernel) o

/-- The mirror image of the 2-bridge diagram of `[2, 3]`: the value `32`. -/
theorem jonesAt_mirror_twoBridge_two_three (o : (twoBridge [2, 3]).mirror.Orientation) :
    jonesAt two (twoBridge [2, 3]).mirror o = 32 :=
  jonesAt_eq_of_natTables two _ arcsFive outFive 32 (by decide +kernel) o

/-- The mirror image of the 2-bridge diagram of `[2, 4]`: the value `10`. -/
theorem jonesAt_mirror_twoBridge_two_four (o : (twoBridge [2, 4]).mirror.Orientation) :
    jonesAt two (twoBridge [2, 4]).mirror o = 10 :=
  jonesAt_eq_of_natTables two _ arcsSix outSix 10 (by decide +kernel) o

/-! ### The values on knots -/

variable {P : PD} {o : P.Orientation}

/-- Every diagram of the unknot of the 3-sphere has the value `1`. -/
theorem jonesAt_of_isDiagramOfSphere_unknot (h : P.IsDiagramOfSphere o unknot.toSphere) :
    jonesAt two P o = 1 := by
  let D : PD := ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    fun d => d.1.elim0, fun c => c.elim0, 1⟩
  let o₀ : D.Orientation := ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    fun _ => true⟩
  have hD : D.IsDiagramOfSphere o₀ (unlink 1).toSphere :=
    PD.isDiagramOfSphere_unlink_of_numCrossings_eq_zero D o₀ rfl
  have h1 : unlink 1 = unknot := by
    refine Link.ext fun i t => ?_
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    show unlinkCurve ((0 : Fin 1) : ℕ) t = unknotCurve t
    rw [Fin.val_zero, unlinkCurve_zero]
  rw [h1] at hD
  rw [jonesAt_eq_of_isDiagramOfSphere two h hD, jonesAt_of_crossingless two D o₀ rfl]
  rfl

/-- Every diagram of the image in the 3-sphere of the knot `Knot.fiveTwoPlat` has the
value `20`. -/
theorem jonesAt_of_isDiagramOfSphere_fiveTwoPlat
    (h : P.IsDiagramOfSphere o fiveTwoPlat.toSphere) : jonesAt two P o = 20 :=
  (jonesAt_eq_of_isDiagramOfSphere two h isDiagramOfSphere_fiveTwoPlat).trans
    (jonesAt_twoBridge_two_three _)

/-- Every diagram of the image in the 3-sphere of the mirror image of the knot
`Knot.fiveTwoPlat` has the value `32`. -/
theorem jonesAt_of_isDiagramOfSphere_mirror_fiveTwoPlat
    (h : P.IsDiagramOfSphere o fiveTwoPlat.mirror.toSphere) : jonesAt two P o = 32 :=
  (jonesAt_eq_of_isDiagramOfSphere two h isDiagramOf_fiveTwoPlat.mirror.toSphere).trans
    (jonesAt_mirror_twoBridge_two_three _)

/-- Every diagram of the image in the 3-sphere of the knot `Knot.sixOnePlat` has the
value `44`. -/
theorem jonesAt_of_isDiagramOfSphere_sixOnePlat
    (h : P.IsDiagramOfSphere o sixOnePlat.toSphere) : jonesAt two P o = 44 :=
  (jonesAt_eq_of_isDiagramOfSphere two h isDiagramOfSphere_sixOnePlat).trans
    (jonesAt_twoBridge_two_four _)

/-- Every diagram of the image in the 3-sphere of the mirror image of the knot
`Knot.sixOnePlat` has the value `10`. -/
theorem jonesAt_of_isDiagramOfSphere_mirror_sixOnePlat
    (h : P.IsDiagramOfSphere o sixOnePlat.mirror.toSphere) : jonesAt two P o = 10 :=
  (jonesAt_eq_of_isDiagramOfSphere two h isDiagramOf_sixOnePlat.mirror.toSphere).trans
    (jonesAt_mirror_twoBridge_two_four _)

/-- Every diagram of the image in the 3-sphere of a knot of `ℝ³` parametrized by the
figure-eight curve has the value `57`. -/
theorem jonesAt_of_isDiagramOfSphere_figureEightCurve
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hL : ∀ t, L 0 t = figureEightCurve t) (h : P.IsDiagramOfSphere o L.toSphere) :
    jonesAt two P o = 57 :=
  (jonesAt_eq_of_isDiagramOfSphere two h
    (isDiagramOfSphere_twoBridge_figureEightCurve L hL)).trans (jonesAt_twoBridge_two_two _)

/-! ### The Jones polynomials of the diagrams

The Jones polynomials of the 2-bridge diagrams of the lists `[2, 2]`, `[2, 4]` and `[2, -2]`, for
every orientation, in the variable `T = t ^ (1 / 2)`: the state sum is read off from the list of
the states, computed with the tables of the arcs. -/

section Polynomials

open LaurentPolynomial

/-- The states of the 2-bridge diagram of `[2, 2]`: their pairs (number of `B`-smoothings, number
of circles). -/
def statesTwoTwo : List (ℕ × ℕ) :=
  [(0, 3), (1, 2), (1, 2), (2, 1), (1, 2), (2, 1), (2, 1), (3, 2), (1, 2), (2, 1), (2, 1), (3, 2),
    (2, 3), (3, 2), (3, 2), (4, 3)]

/-- The states of the 2-bridge diagram of `[2, 4]`: their pairs (number of `B`-smoothings, number
of circles). -/
def statesTwoFour : List (ℕ × ℕ) :=
  [(0, 5), (1, 4), (1, 4), (2, 3), (1, 4), (2, 3), (2, 3), (3, 2), (1, 4), (2, 3), (2, 3), (3, 2),
    (2, 3), (3, 2), (3, 2), (4, 1), (1, 4), (2, 3), (2, 3), (3, 2), (2, 3), (3, 2), (3, 2), (4, 1),
    (2, 3), (3, 2), (3, 2), (4, 1), (3, 2), (4, 1), (4, 1), (5, 2), (1, 4), (2, 3), (2, 3), (3, 2),
    (2, 3), (3, 2), (3, 2), (4, 1), (2, 3), (3, 2), (3, 2), (4, 1), (3, 2), (4, 1), (4, 1), (5, 2),
    (2, 5), (3, 4), (3, 4), (4, 3), (3, 4), (4, 3), (4, 3), (5, 2), (3, 4), (4, 3), (4, 3), (5, 2),
    (4, 3), (5, 2), (5, 2), (6, 3)]

set_option maxRecDepth 100000 in
/-- **The Jones polynomial of the figure-eight knot**, from its 2-bridge diagram of `[2, 2]`:
`t ^ (-2) - t ^ (-1) + 1 - t + t ^ 2`, for every orientation of the diagram. -/
theorem jones_twoBridge_two_two (o : (twoBridge [2, 2]).Orientation) :
    jones (twoBridge [2, 2]) o = T (-4) - T (-2) + 1 - T 2 + T 4 := by
  have h := pow_mul_jones_of_natTables (twoBridge [2, 2]) arcsFour outFour (n := 4) (p := 2)
    (m := 2) (C := 2) (L := statesTwoTwo) (by decide +kernel) (by decide) o
  have hQ : ∀ x : ℤ[T;T⁻¹], (-1) ^ 4 * x ^ 2 * (statesTwoTwo.map
      fun q : ℕ × ℕ => x ^ (q.1 + (2 - (q.2 - 1))) * (-x ^ 2 - 1) ^ (q.2 - 1)).sum =
      x ^ 2 - x ^ 4 + x ^ 6 - x ^ 8 + x ^ 10 := by
    intro x
    simp only [statesTwoTwo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  refine (IsUnit.pow (2 * 2 + 2) (isUnit_T (R := ℤ) 1)).mul_left_cancel (h.trans ?_)
  rw [hQ]
  simp only [T_pow, mul_add, mul_sub, ← T_add]
  norm_num

set_option maxRecDepth 100000 in
/-- **The Jones polynomial of the knot `6_1`**, from its 2-bridge diagram of `[2, 4]`:
`t ^ (-2) - t ^ (-1) + 2 - 2 t + t ^ 2 - t ^ 3 + t ^ 4`, for every orientation of the diagram. -/
theorem jones_twoBridge_two_four (o : (twoBridge [2, 4]).Orientation) :
    jones (twoBridge [2, 4]) o = T (-4) - T (-2) + 2 - 2 * T 2 + T 4 - T 6 + T 8 := by
  have h := pow_mul_jones_of_natTables (twoBridge [2, 4]) arcsSix outSix (n := 6) (p := 4) (m := 2)
    (C := 4) (L := statesTwoFour) (by decide +kernel) (by decide) o
  have hQ : ∀ x : ℤ[T;T⁻¹], (-1) ^ 6 * x ^ 4 * (statesTwoFour.map
      fun q : ℕ × ℕ => x ^ (q.1 + (4 - (q.2 - 1))) * (-x ^ 2 - 1) ^ (q.2 - 1)).sum =
      x ^ 4 - x ^ 6 + 2 * x ^ 8 - 2 * x ^ 10 + x ^ 12 - x ^ 14 + x ^ 16 := by
    intro x
    simp only [statesTwoFour, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  refine (IsUnit.pow (2 * 2 + 4) (isUnit_T (R := ℤ) 1)).mul_left_cancel (h.trans ?_)
  rw [hQ]
  simp only [T_pow, mul_add, mul_sub, mul_left_comm _ (2 : ℤ[T;T⁻¹]), ← T_add]
  norm_num

/-- The states of the 2-bridge diagram of `[2, -2]`: their pairs (number of `B`-smoothings, number
of circles). -/
def statesTwoNegTwo : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (1, 2), (2, 3), (1, 2), (2, 1), (2, 1), (3, 2), (1, 2), (2, 1), (2, 1), (3, 2),
    (2, 3), (3, 2), (3, 2), (4, 3)]

set_option maxRecDepth 100000 in
/-- The 2-bridge diagram of `[2, -2]`, whose two bands have the same handedness and whose four
crossings are negative, has the Jones polynomial of the left-handed trefoil:
`-t ^ (-4) + t ^ (-3) + t ^ (-1)`, for every orientation of the diagram. -/
theorem jones_twoBridge_two_neg_two (o : (twoBridge [2, -2]).Orientation) :
    jones (twoBridge [2, -2]) o = -T (-8) + T (-6) + T (-2) := by
  have h := pow_mul_jones_of_natTables (twoBridge [2, -2]) arcsFour outFour (n := 4) (p := 0)
    (m := 4) (C := 2) (L := statesTwoNegTwo) (by decide +kernel) (by decide) o
  have hQ : ∀ x : ℤ[T;T⁻¹], (-1) ^ 4 * x ^ 0 * (statesTwoNegTwo.map
      fun q : ℕ × ℕ => x ^ (q.1 + (2 - (q.2 - 1))) * (-x ^ 2 - 1) ^ (q.2 - 1)).sum =
      -x ^ 2 + x ^ 4 + x ^ 8 := by
    intro x
    simp only [statesTwoNegTwo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  refine (IsUnit.pow (2 * 4 + 2) (isUnit_T (R := ℤ) 1)).mul_left_cancel (h.trans ?_)
  rw [hQ]
  simp only [T_pow, mul_add, mul_neg, ← T_add]
  norm_num

/-! ### The Jones polynomials of the knots -/

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {P : PD}
  {o : P.Orientation}

/-- Every diagram of a knot of the 3-sphere that has the 2-bridge diagram of `[2, 2]` as a diagram,
a figure-eight knot, has Jones polynomial `t ^ (-2) - t ^ (-1) + 1 - t + t ^ 2`. -/
theorem jones_of_twoBridge_two_two {o₀ : (twoBridge [2, 2]).Orientation}
    (h₀ : (twoBridge [2, 2]).IsDiagramOfSphere o₀ K) (h : P.IsDiagramOfSphere o K) :
    jones P o = T (-4) - T (-2) + 1 - T 2 + T 4 :=
  (jonesAt_eq_of_isDiagramOfSphere _ h h₀).trans (jones_twoBridge_two_two o₀)

/-- Every diagram of a knot of the 3-sphere that has the 2-bridge diagram of `[2, 4]` as a diagram,
a knot `6_1`, has Jones polynomial `t ^ (-2) - t ^ (-1) + 2 - 2 t + t ^ 2 - t ^ 3 + t ^ 4`. -/
theorem jones_of_twoBridge_two_four {o₀ : (twoBridge [2, 4]).Orientation}
    (h₀ : (twoBridge [2, 4]).IsDiagramOfSphere o₀ K) (h : P.IsDiagramOfSphere o K) :
    jones P o = T (-4) - T (-2) + 2 - 2 * T 2 + T 4 - T 6 + T 8 :=
  (jonesAt_eq_of_isDiagramOfSphere _ h h₀).trans (jones_twoBridge_two_four o₀)

/-- Every diagram of a knot of the 3-sphere that has the 2-bridge diagram of `[2, -2]` as a
diagram has the Jones polynomial `-t ^ (-4) + t ^ (-3) + t ^ (-1)` of the left-handed trefoil. -/
theorem jones_of_twoBridge_two_neg_two {o₀ : (twoBridge [2, -2]).Orientation}
    (h₀ : (twoBridge [2, -2]).IsDiagramOfSphere o₀ K) (h : P.IsDiagramOfSphere o K) :
    jones P o = -T (-8) + T (-6) + T (-2) :=
  (jonesAt_eq_of_isDiagramOfSphere _ h h₀).trans (jones_twoBridge_two_neg_two o₀)

end Polynomials

end TwistKnotJones

end Knot
