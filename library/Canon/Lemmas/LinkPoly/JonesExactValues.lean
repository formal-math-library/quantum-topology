import Canon.Complexity.Encoding
import Canon.Lemmas.Diagram.ExampleCodes
import Canon.Lemmas.Diagram.ExamplePlanar
import Canon.Lemmas.LinkPoly.JonesSubstitution
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Exact values of the Jones polynomial of standard diagrams

The Jones polynomial of an oriented diagram, with a unit `x` of a commutative ring substituted
for `t ^ (1 / 2)`, is the state sum `LinkPoly.jonesAt x`. This file computes that value for the
codes of the standard diagrams of the Hopf link and of the left-handed trefoil, written out with
the gluings of `Canon/Lemmas/Diagram/ExampleCodes.lean`, at the rational numbers `2`, `1 / 2` and
`4` and at the Gaussian numbers `i` and `-i`; and it writes the words of rational and of Gaussian
rational numbers in the bases `1` and `1, i`.

## Main results

* `LinkPoly.eval₂_jones_hopf_rat`, `LinkPoly.eval₂_jones_hopfNeg_rat`,
  `LinkPoly.eval₂_jones_hopf_gaussian`, `LinkPoly.eval₂_jones_trefoilLeft_gaussian`: the values.
* `LinkPoly.coordinateCode_singleton`, `LinkPoly.paddedCoordinateCode_singleton`,
  `LinkPoly.coordinateCode_gaussian`: the words.
-/

namespace LinkPoly

open Diagram Diagram.Example LaurentPolynomial Computability Complexity

/-- The Hopf link with positive crossings, `V = -t ^ (1 / 2) - t ^ (5 / 2)`: the code with the
gluing `hopfEdge` in which the strands through the darts `1` and `3` pass over, directed out of
the first crossing at the darts `1`, `2` and out of the second at the darts `3`, `0`. At the
rational numbers `2`, `1 / 2` and `4` for `t ^ (1 / 2)` the values are `-34`, `-17 / 32` and
`-1028`. -/
theorem eval₂_jones_hopf_rat (x : ℚˣ) {D : PD} {o : D.Orientation}
    (h : (⟨D, o⟩ : Σ D : PD, D.Orientation) =
      ⟨⟨2, hopfEdge, hopfEdge_edge, hopfEdge_ne, PD.overOfOdd (fun _ => true),
          PD.overOfOdd_rot _, 0⟩,
        ⟨fun d => decide (d.2 = (if d.1.1 = 0 then 1 else 3) ∨
          d.2 = (if d.1.1 = 0 then 1 else 3) + 1), by decide, by decide, fun i => i.elim0⟩⟩) :
    ((x : ℚ) = 2 → eval₂ (Int.castRingHom ℚ) x (jones D o) = -34) ∧
      ((x : ℚ) = 1 / 2 → eval₂ (Int.castRingHom ℚ) x (jones D o) = -17 / 32) ∧
      ((x : ℚ) = 4 → eval₂ (Int.castRingHom ℚ) x (jones D o) = -1028) := by
  cases h
  refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
  · obtain rfl : x = Units.mk0 2 (by norm_num) := Units.ext hx
    rw [eval₂_jones_eq_jonesAt]
    decide +kernel
  · obtain rfl : x = Units.mk0 (1 / 2) (by norm_num) := Units.ext hx
    rw [eval₂_jones_eq_jonesAt]
    decide +kernel
  · obtain rfl : x = Units.mk0 4 (by norm_num) := Units.ext hx
    rw [eval₂_jones_eq_jonesAt]
    decide +kernel

/-- The Hopf link with negative crossings, `V = -t ^ (-5 / 2) - t ^ (-1 / 2)`: the same code,
directed out of both crossings at the darts `2`, `3`. At the rational number `2` for
`t ^ (1 / 2)` the value is `-17 / 32`. -/
theorem eval₂_jones_hopfNeg_rat (x : ℚˣ) (hx : (x : ℚ) = 2) {D : PD} {o : D.Orientation}
    (h : (⟨D, o⟩ : Σ D : PD, D.Orientation) =
      ⟨⟨2, hopfEdge, hopfEdge_edge, hopfEdge_ne, PD.overOfOdd (fun _ => true),
          PD.overOfOdd_rot _, 0⟩,
        ⟨fun d => decide (d.2 = 2 ∨ d.2 = 2 + 1), by decide, by decide, fun i => i.elim0⟩⟩) :
    eval₂ (Int.castRingHom ℚ) x (jones D o) = -17 / 32 := by
  cases h
  obtain rfl : x = Units.mk0 2 (by norm_num) := Units.ext hx
  rw [eval₂_jones_eq_jonesAt]
  decide +kernel

/-- The Hopf link with positive crossings in the Gaussian rationals: with `i` for `t ^ (1 / 2)`
the value is `-2 i`, and with `-i` it is `2 i`. -/
theorem eval₂_jones_hopf_gaussian (x : (QuadraticAlgebra ℚ (-1) 0)ˣ) {D : PD}
    {o : D.Orientation}
    (h : (⟨D, o⟩ : Σ D : PD, D.Orientation) =
      ⟨⟨2, hopfEdge, hopfEdge_edge, hopfEdge_ne, PD.overOfOdd (fun _ => true),
          PD.overOfOdd_rot _, 0⟩,
        ⟨fun d => decide (d.2 = (if d.1.1 = 0 then 1 else 3) ∨
          d.2 = (if d.1.1 = 0 then 1 else 3) + 1), by decide, by decide, fun i => i.elim0⟩⟩) :
    ((x : QuadraticAlgebra ℚ (-1) 0) = ⟨0, 1⟩ →
        eval₂ (Int.castRingHom (QuadraticAlgebra ℚ (-1) 0)) x (jones D o) = ⟨0, -2⟩) ∧
      ((x : QuadraticAlgebra ℚ (-1) 0) = ⟨0, -1⟩ →
        eval₂ (Int.castRingHom (QuadraticAlgebra ℚ (-1) 0)) x (jones D o) = ⟨0, 2⟩) := by
  cases h
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain rfl : x = ⟨⟨0, 1⟩, ⟨0, -1⟩, by decide +kernel, by decide +kernel⟩ := Units.ext hx
    rw [eval₂_jones_eq_jonesAt]
    decide +kernel
  · obtain rfl : x = ⟨⟨0, -1⟩, ⟨0, 1⟩, by decide +kernel, by decide +kernel⟩ := Units.ext hx
    rw [eval₂_jones_eq_jonesAt]
    decide +kernel

/-- The left-handed trefoil, `V = -t ^ (-4) + t ^ (-3) + t ^ (-1)`: the code with the gluing
`trefoilEdge` in which the strands through the darts `1` and `3` pass over, directed out of
every crossing at the darts `2`, `3`. With the Gaussian number `i` for `t ^ (1 / 2)`, that is
at `t = -1`, the value is `-3`. -/
theorem eval₂_jones_trefoilLeft_gaussian (x : (QuadraticAlgebra ℚ (-1) 0)ˣ)
    (hx : (x : QuadraticAlgebra ℚ (-1) 0) = ⟨0, 1⟩) {D : PD} {o : D.Orientation}
    (h : (⟨D, o⟩ : Σ D : PD, D.Orientation) =
      ⟨⟨3, trefoilEdge, trefoilEdge_edge, trefoilEdge_ne, PD.overOfOdd (fun _ => true),
          PD.overOfOdd_rot _, 0⟩,
        ⟨fun d => decide (d.2 = 2 ∨ d.2 = 2 + 1), by decide, by decide, fun i => i.elim0⟩⟩) :
    eval₂ (Int.castRingHom (QuadraticAlgebra ℚ (-1) 0)) x (jones D o) = ⟨-3, 0⟩ := by
  cases h
  obtain rfl : x = ⟨⟨0, 1⟩, ⟨0, -1⟩, by decide +kernel, by decide +kernel⟩ := Units.ext hx
  rw [eval₂_jones_eq_jonesAt]
  decide +kernel

/-- The word of a rational number in the basis `1` of `ℚ`: its numerator and its denominator. -/
theorem coordinateCode_singleton (q : ℚ) :
    coordinateCode (Module.Basis.singleton (Fin 1) ℚ) q =
      binaryInt q.num ++ Γ'.comma :: (binaryInt q.den ++ [Γ'.comma]) := by
  simp [coordinateCode, coordinateList, intListCode, List.finRange_succ]

/-- The fixed-width word of a rational number in the basis `1` of `ℚ`: its numerator and its
denominator, each padded to `w` digits. -/
theorem paddedCoordinateCode_singleton (w : ℕ) (q : ℚ) :
    paddedCoordinateCode (Module.Basis.singleton (Fin 1) ℚ) w q =
      paddedBinaryInt w q.num ++ Γ'.comma :: (paddedBinaryInt w q.den ++ [Γ'.comma]) := by
  simp [paddedCoordinateCode, coordinateList, paddedIntListCode, List.finRange_succ]

/-- The word of a Gaussian rational number `a + b i` in the basis `1, i`: the numerator and the
denominator of `a`, then those of `b`. -/
theorem coordinateCode_gaussian (a b : ℚ) :
    coordinateCode (QuadraticAlgebra.basis (-1 : ℚ) 0) ⟨a, b⟩ =
      binaryInt a.num ++ Γ'.comma :: (binaryInt a.den ++ Γ'.comma ::
        (binaryInt b.num ++ Γ'.comma :: (binaryInt b.den ++ [Γ'.comma]))) := by
  simp [coordinateCode, coordinateList, intListCode, List.finRange_succ,
    QuadraticAlgebra.basis_repr_apply]

end LinkPoly
