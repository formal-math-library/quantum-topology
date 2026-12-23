/-
The Jones state sum and the Kauffman bracket:
`δ V = (-A ^ 3) ^ (-w) ⟨D⟩` at `t ^ (1 / 2) = A ^ (-2)`.
-/
import Canon.LinkPoly.KauffmanBracket
import Canon.Lemmas.LinkPoly.StateSumBridge

/-!
# The Jones state sum and the Kauffman bracket

The Jones polynomial of an oriented diagram `D` with writhe `w` is `δ⁻¹ (-A ^ 3) ^ (-w) ⟨D⟩`,
rewritten in `t ^ (1 / 2) = A ^ (-2)`, where `⟨D⟩` is the Kauffman bracket and
`δ = -A ^ 2 - A ^ (-2)`.  This file states the lemmas of `Canon.Lemmas.LinkPoly.StateSumBridge`
for the Kauffman bracket by name.  The Jones state sum
`(-1) ^ n * x ^ p * x⁻¹ ^ (2 * m) * ∑ x ^ b * (-x - x⁻¹) ^ (c - 1)` in `x = t ^ (1 / 2)` is still
written out: the file does not import the file that names it, so that the tests of that
definition can use these lemmas.

* `LinkPoly.map_bracketAt`, `LinkPoly.eval₂_kauffmanBracket`: ring homomorphisms carry the
  Kauffman state sum to the Kauffman state sum, and the state sum at a unit of a ring is the value
  of the Kauffman bracket there.
* `LinkPoly.delta_mul_jonesSum`: `δ` times the Jones state sum at `x = A⁻¹ ^ 2` is
  `(-A ^ 3) ^ (-w)` times the Kauffman state sum at `A`, for a unit `A` of any commutative ring.
* `LinkPoly.delta_mul_eval₂_jonesSum`: the same for Laurent polynomials.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A ring homomorphism carries the Kauffman state sum at `A` to the Kauffman state sum at the
image of `A`. -/
theorem map_bracketAt (f : R →+* S) (A : Rˣ) (D : PD) :
    f (bracketAt A D) = bracketAt (Units.map (f : R →* S) A) D :=
  map_bracketSum f A D

/-- The Kauffman state sum at a unit `A` of a commutative ring is the value of the Kauffman
bracket at `A`. -/
theorem eval₂_kauffmanBracket (A : Rˣ) (D : PD) :
    eval₂ (Int.castRingHom R) A (kauffmanBracket D) = bracketAt A D :=
  eval₂_bracketSum A D

/-- **The Jones state sum and the Kauffman bracket.**  Let `A` be a unit of a commutative ring and
`x = A⁻¹ ^ 2`.  For an oriented diagram with a crossing or a loop, `-A ^ 2 - A⁻¹ ^ 2` times the
Jones state sum at `x` is `(-A ^ 3) ^ (-w)` times the Kauffman state sum at `A`, where `w` is the
writhe.  The Jones state sum is written out, so that the statement does not depend on the file
that names it. -/
theorem delta_mul_jonesSum (A x : Rˣ) (hx : x = A⁻¹ ^ 2) (D : PD) (o : D.Orientation)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) *
      ((-1) ^ D.numCrossings * (x : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (D.numCircles s - 1)) =
    (((-A ^ 3) ^ (-D.writhe o) : Rˣ) : R) * bracketAt A D :=
  delta_mul_jonesSum_eq_bracketSum A x hx D o h

/-- **The Jones polynomial from the Kauffman bracket.**  For an oriented diagram with a crossing
or a loop, the Jones state sum, with `A ^ (-2)` substituted for its variable `t ^ (1 / 2)` and
multiplied by `δ = -A ^ 2 - A ^ (-2)`, is `(-A ^ 3) ^ (-w)` times the Kauffman bracket, `w` the
writhe.  The Jones state sum is written out, so that the statement does not depend on the file
that names it. -/
theorem delta_mul_eval₂_jonesSum (D : PD) (o : D.Orientation)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    (-T 2 - T (-2)) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (isUnit_T (-2)).unit
      ((-1) ^ D.numCrossings *
        (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
            (Finset.univ.filter fun c => s c = true).card *
          (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
            ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^ (D.numCircles s - 1)) =
      (-1) ^ (D.writhe o).natAbs * T (-3 * D.writhe o) * kauffmanBracket D :=
  delta_mul_eval₂_jonesSum_eq_bracketSum D o h

end LinkPoly
