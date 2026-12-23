import Canon.Lemmas.Links3.CharacterVariety.TwistKnot
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwistKnot.Representation

/-!
# Two presentations of the groups of twist knots

The proofs on the characters of twist knots use generators `x`, `y` with the relation `wⁿ x = y wⁿ`
for `w = y x⁻¹ y⁻¹ x`. Officially the relation is `wⁿ a = b wⁿ` for `w = a b⁻¹ a⁻¹ b`. The number of
twists has the opposite sign in the two presentations, and `x`, `y` are the inverses of `a`, `b`.
With this change the longitudes are the same, and so are the Riley polynomials.

## Main results

* `exists_hom_iff_relation`: the relation of the proofs is the official one.
* `map_longitude_eq`, `longitude_eq_longitude`: the longitudes agree.
* `riley_eq_rileyPolynomial`, `rileyPoly_eq_rileyPolynomial`: the Riley polynomials agree.
-/

namespace Published3.Links.TwistKnot

open Published3.TwistKnot
open Canon.CharacterVariety.TwistKnot (riley rileyPoly)

variable {G : Type*} [Group G]

/-- Two elements `x`, `y` of a group satisfy the relation of the proofs exactly when `x⁻¹`, `y⁻¹`
are the images of the official meridians of the twist knot with the opposite number of twists. -/
theorem exists_hom_iff_relation (n : ℤ) (x y : G) :
    (∃ f : KnotGroup (-n) →* G, f (a (-n)) = x⁻¹ ∧ f (b (-n)) = y⁻¹) ↔
      Canon.CharacterVariety.TwistKnot.word x y ^ n * x =
        y * Canon.CharacterVariety.TwistKnot.word x y ^ n := by
  have h := exists_hom_iff (FreeGroup.lift ![x⁻¹, y⁻¹]) (-n)
  have hw : FreeGroup.lift ![x⁻¹, y⁻¹] word ^ (-n) =
      Canon.CharacterVariety.TwistKnot.word x y ^ n := by
    rw [← inv_zpow']
    simp [word, Canon.CharacterVariety.TwistKnot.word, mul_assoc]
  rw [map_mul, map_mul, map_zpow, hw] at h
  simp only [FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [h, mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq, eq_comm]

/-- Every such homomorphism sends the official longitude to the longitude of the proofs. -/
theorem map_longitude_eq {n : ℤ} {x y : G} (f : KnotGroup (-n) →* G) (hx : f (a (-n)) = x⁻¹)
    (hy : f (b (-n)) = y⁻¹) :
    f (longitude (-n)) = Canon.CharacterVariety.TwistKnot.longitude n x y := by
  rw [longitude_eq, Canon.CharacterVariety.TwistKnot.longitude]
  simp only [map_mul, map_zpow, map_inv, hx, hy, ← inv_zpow']
  simp [Canon.CharacterVariety.TwistKnot.word, mul_assoc]

/-- The official longitude is the longitude of the proofs for the inverses of the meridians. -/
theorem longitude_eq_longitude (n : ℤ) :
    longitude (-n) = Canon.CharacterVariety.TwistKnot.longitude n (a (-n))⁻¹ (b (-n))⁻¹ :=
  map_longitude_eq (.id _) (inv_inv _).symm (inv_inv _).symm

/-- The Riley polynomials agree at all elements of a commutative ring. -/
theorem riley_eq_rileyPolynomial {R : Type*} [CommRing R] (n : ℤ) (s z : R) :
    riley n s z = rileyPolynomial (-n) s z := by
  have h1 : Polynomial.Chebyshev.S R (-n) = -Polynomial.Chebyshev.S R (n - 2) := by
    simpa using Polynomial.Chebyshev.S_neg_sub_two R (n - 2)
  have h2 : Polynomial.Chebyshev.S R (-n - 1) = -Polynomial.Chebyshev.S R (n - 1) := by
    rw [← Polynomial.Chebyshev.S_neg_sub_two]
    congr 1
    ring
  rw [riley, rileyPolynomial, h1, h2, Polynomial.eval_neg, Polynomial.eval_neg]
  ring

/-- The Riley polynomials agree as polynomials in two variables. -/
theorem rileyPoly_eq_rileyPolynomial (n : ℤ) :
    rileyPoly n = rileyPolynomial (-n) (.C .X) .X :=
  riley_eq_rileyPolynomial n _ _

end Published3.Links.TwistKnot
