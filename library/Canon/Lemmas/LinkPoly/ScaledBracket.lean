/-
The Kauffman state sum in the variable `q`, against the state sums in `A` and in `t ^ (1 / 2)`.
-/
import Canon.Lemmas.LinkPoly.JonesBridge

/-!
# The Kauffman state sum in the variable `q`

The state sum `∑ (-q) ^ r * (q + q⁻¹) ^ k` of a diagram (a state with `r` crossings `1`-smoothed
and `k` circles) is the Kauffman bracket of Khovanov's homology.  This file compares it with the
Kauffman state sum in the variable `A` and, after scaling by `(-1) ^ m * q ^ (p - 2 * m)` for an
oriented diagram with `p` positive and `m` negative crossings, with the Jones state sum.  All
sums are written out: the file does not import the file that names the state sum in `q`, so that
the tests of that definition can use these lemmas.

* `LinkPoly.pow_mul_qSum`: with `q = -A⁻²`, `A ^ n` times the state sum in `q` is the Kauffman
  state sum at `A`, for a diagram with `n` crossings.
* `LinkPoly.scaled_qSum`: on a diagram with a crossing or a loop, the scaled state sum in `q` is
  `q + q⁻¹` times the Jones state sum at `t ^ (1 / 2) = -q`.
* `LinkPoly.scaled_qSum_eval₂`: the same for Laurent polynomials, with the substitution of `-q`
  for the variable of the Jones state sum.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- **The bracket in `q` and the bracket in `A`.**  Let `A` be a unit of a commutative ring and
`q = -A⁻²`.  For a diagram with `n` crossings, `A ^ n` times the state sum
`∑ (-q) ^ r * (q + q⁻¹) ^ k` is the Kauffman state sum at `A`. -/
theorem pow_mul_qSum (A q : Rˣ) (hq : q = -A⁻¹ ^ 2) (D : PD) :
    (A : R) ^ D.numCrossings *
      ∑ s : D.State, (-(q : R)) ^ (Finset.univ.filter fun c => s c = true).card *
        ((q : R) + ((q⁻¹ : Rˣ) : R)) ^ D.numCircles s = bracketAt A D := by
  subst hq
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have h1 : (((-A⁻¹ ^ 2 : Rˣ)) : R) = -((A⁻¹ : Rˣ) : R) ^ 2 := by simp
  have h2 : ((((-A⁻¹ ^ 2)⁻¹ : Rˣ)) : R) = -(A : R) ^ 2 := by simp
  rw [h1, h2, bracketAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs := card_false_add_card_true D s
  generalize (Finset.univ.filter fun c => s c = false).card = a at hs ⊢
  generalize (Finset.univ.filter fun c => s c = true).card = b at hs ⊢
  generalize D.numCircles s = k
  generalize D.numCrossings = n at hs ⊢
  subst hs
  generalize (A : R) = u at hab ⊢
  generalize ((A⁻¹ : Rˣ) : R) = v at hab ⊢
  have e1 : (u * v) ^ b = 1 := by rw [hab, one_pow]
  calc u ^ (a + b) * ((- -v ^ 2) ^ b * (-v ^ 2 + -u ^ 2) ^ k)
      = u ^ a * v ^ b * (-u ^ 2 - v ^ 2) ^ k * (u * v) ^ b := by ring
    _ = u ^ a * v ^ b * (-u ^ 2 - v ^ 2) ^ k := by rw [e1, mul_one]

/-- **The scaled bracket and the Jones state sum.**  Let `q` be a unit of a commutative ring and
`x = -q`.  For an oriented diagram with a crossing or a loop, with `p` positive and `m` negative
crossings, `(-1) ^ m * q ^ p * q⁻¹ ^ (2 * m)` times the state sum `∑ (-q) ^ r * (q + q⁻¹) ^ k` is
`q + q⁻¹` times the Jones state sum at `x`. -/
theorem scaled_qSum (q x : Rˣ) (hx : x = -q) (D : PD) (o : D.Orientation)
    (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    (-1) ^ (Finset.univ.filter fun c => D.sign o c = -1).card *
        (q : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((q⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, (-(q : R)) ^ (Finset.univ.filter fun c => s c = true).card *
          ((q : R) + ((q⁻¹ : Rˣ) : R)) ^ D.numCircles s =
      ((q : R) + ((q⁻¹ : Rˣ) : R)) *
        ((-1) ^ D.numCrossings * (x : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
          ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
          ∑ s : D.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
            (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (D.numCircles s - 1)) := by
  subst hx
  have h1 : (((-q : Rˣ)) : R) = -(q : R) := by simp
  have h2 : ((((-q)⁻¹ : Rˣ)) : R) = -((q⁻¹ : Rˣ) : R) := by simp
  have hN : (-1 : R) ^ D.numCrossings =
      (-1) ^ ((Finset.univ.filter fun c => D.sign o c = 1).card +
        (Finset.univ.filter fun c => D.sign o c = -1).card) := by
    rw [card_pos_add_card_neg D o]
  rw [h1, h2, hN, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨k, hk⟩ : ∃ k, D.numCircles s = k + 1 :=
    ⟨D.numCircles s - 1, (Nat.sub_add_cancel (one_le_numCircles D h s)).symm⟩
  rw [hk, Nat.add_sub_cancel]
  generalize (Finset.univ.filter fun c => D.sign o c = 1).card = p
  generalize (Finset.univ.filter fun c => D.sign o c = -1).card = m
  generalize (Finset.univ.filter fun c => s c = true).card = b
  generalize (q : R) = u
  generalize ((q⁻¹ : Rˣ) : R) = v
  have e : (-1 : R) ^ (p + m) * (-u) ^ p = (-1) ^ m * u ^ p := by
    rw [neg_pow u, pow_add]
    have : (-1 : R) ^ p * (-1) ^ p = 1 := by rw [← mul_pow]; simp
    calc (-1 : R) ^ p * (-1) ^ m * ((-1) ^ p * u ^ p)
        = ((-1) ^ p * (-1) ^ p) * ((-1) ^ m * u ^ p) := by ring
      _ = (-1) ^ m * u ^ p := by rw [this, one_mul]
  have e2 : (-v) ^ (2 * m) = v ^ (2 * m) := by
    rw [pow_mul, pow_mul, neg_sq]
  calc (-1) ^ m * u ^ p * v ^ (2 * m) * ((-u) ^ b * (u + v) ^ (k + 1))
      = (u + v) * ((-1) ^ m * u ^ p * v ^ (2 * m) * ((-u) ^ b * (u + v) ^ k)) := by ring
    _ = (u + v) * ((-1) ^ (p + m) * (-u) ^ p * (-v) ^ (2 * m) *
          ((-u) ^ b * (- -u - -v) ^ k)) := by
      rw [e, e2, neg_neg, sub_neg_eq_add]

/-- **The scaled bracket and the Jones state sum, for Laurent polynomials.**  Let `u` be the unit
`-q` of the ring of Laurent polynomials in `q`.  For an oriented diagram with a crossing or a
loop, the scaled state sum `(-1) ^ m * q ^ (p - 2 * m) * ∑ (-q) ^ r * (q + q⁻¹) ^ k` is
`q + q⁻¹` times the Jones state sum with `-q` substituted for its variable. -/
theorem scaled_qSum_eval₂ (u : ℤ[T;T⁻¹]ˣ) (hu : (u : ℤ[T;T⁻¹]) = -T 1) (D : PD)
    (o : D.Orientation) (h : 0 < D.numCrossings ∨ 0 < D.loops) :
    (-1) ^ (Finset.univ.filter fun c => D.sign o c = -1).card *
        (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
          (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^
            (Finset.univ.filter fun c => s c = true).card *
          ((((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) +
            ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^ D.numCircles s =
      (T 1 + T (-1)) * eval₂ (Int.castRingHom ℤ[T;T⁻¹]) u
        ((-1) ^ D.numCrossings *
          (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
            (Finset.univ.filter fun c => D.sign o c = 1).card *
          ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
            (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
          ∑ s : D.State, (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^
              (Finset.univ.filter fun c => s c = true).card *
            (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
              ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^
                (D.numCircles s - 1)) := by
  have hx : u = -(isUnit_T (R := ℤ) 1).unit := by
    apply Units.ext
    rw [hu, Units.val_neg, IsUnit.unit_spec]
  have h1 : (T 1 + T (-1) : ℤ[T;T⁻¹]) =
      (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) +
        ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := by
    rw [unit_T_inv, IsUnit.unit_spec, IsUnit.unit_spec]
  rw [eval₂_jonesSum, h1]
  exact scaled_qSum (isUnit_T (R := ℤ) 1).unit u hx D o h

end LinkPoly
