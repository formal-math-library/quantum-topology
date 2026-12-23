import Canon.LinkPoly.Jones
import Canon.Lemmas.Diagram.CircleCount
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Jones state sum at a primitive cube root of unity

If `x ^ 2 + x + 1 = 0` in a commutative ring, then `-x - x⁻¹ = 1`, every state contributes a
power of `x`, and the state sum `LinkPoly.jonesAt x D o` of every oriented diagram equals `1`
(`LinkPoly.jonesAt_eq_one_of_cube_root`). No property of the diagram is used: the number of
circles of a state does not enter.
-/

open Finset

namespace LinkPoly

open Diagram

/-- The generating function of the number of `true` values of a function to `Bool`. -/
theorem sum_pow_card_filter_true {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : R) :
    ∑ s : ι → Bool, x ^ (univ.filter fun c => s c = true).card = (1 + x) ^ Fintype.card ι := by
  have h1 : ∀ s : ι → Bool, x ^ (univ.filter fun c => s c = true).card =
      ∏ c, (if s c = true then x else 1) := by
    intro s
    rw [prod_ite, prod_const_one, mul_one, prod_const]
  have h2 : ∑ s : ι → Bool, ∏ c, (if s c = true then x else 1) =
      ∏ _c : ι, ∑ b : Bool, (if b = true then x else 1) := by
    rw [← Fintype.piFinset_univ]
    exact sum_prod_piFinset (univ : Finset Bool) fun (_ : ι) (b : Bool) => if b = true then x else 1
  simp only [h1, h2, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, prod_const,
    card_univ, add_comm]

/-- **The Jones state sum at a primitive cube root of unity.** If `x ^ 2 + x + 1 = 0`, the state
sum of every oriented diagram at `t ^ (1 / 2) = x` equals `1`. -/
theorem jonesAt_eq_one_of_cube_root {R : Type*} [CommRing R] (x : Rˣ)
    (hx : (x : R) ^ 2 + x + 1 = 0) (D : PD) (o : D.Orientation) : jonesAt x D o = 1 := by
  have hxy : (x : R) * ((x⁻¹ : Rˣ) : R) = 1 := by simp
  have hδ : -(x : R) - ((x⁻¹ : Rˣ) : R) = 1 := by
    linear_combination (-((x⁻¹ : Rˣ) : R)) * hx + ((x : R) + 1) * hxy
  have h3 : (x : R) ^ 3 = 1 := by linear_combination ((x : R) - 1) * hx
  have hsum : ∑ s : D.State, (x : R) ^ (univ.filter fun c => s c = true).card *
      (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (D.numCircles s - 1) = (1 + (x : R)) ^ D.numCrossings := by
    simp only [hδ, one_pow, mul_one]
    rw [sum_pow_card_filter_true, Fintype.card_fin]
  have h1x : 1 + (x : R) = -(x : R) ^ 2 := by linear_combination hx
  unfold jonesAt
  rw [hsum, h1x]
  set p := (univ.filter fun c => D.sign o c = 1).card with hp
  set m := (univ.filter fun c => D.sign o c = -1).card with hm
  have hn : D.numCrossings = p + m := (card_sign_add_card_sign D o).symm
  rw [hn]
  have e1 : ((x⁻¹ : Rˣ) : R) ^ (2 * m) * (x : R) ^ (2 * m) = 1 := by
    rw [← mul_pow, mul_comm, hxy, one_pow]
  have e2 : ((-1 : R) ^ (p + m)) * (-1) ^ (p + m) = 1 := by
    rw [← mul_pow]; simp
  calc (-1 : R) ^ (p + m) * (x : R) ^ p * ((x⁻¹ : Rˣ) : R) ^ (2 * m) * (-(x : R) ^ 2) ^ (p + m)
      = ((-1 : R) ^ (p + m) * (-1) ^ (p + m)) * (((x⁻¹ : Rˣ) : R) ^ (2 * m) * (x : R) ^ (2 * m)) *
          ((x : R) ^ 3) ^ p := by
        rw [neg_pow ((x : R) ^ 2)]; ring
    _ = 1 := by rw [e1, e2, h3, one_pow, mul_one, mul_one]

end LinkPoly
