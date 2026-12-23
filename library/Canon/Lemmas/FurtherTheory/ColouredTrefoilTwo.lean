/-
The reduced invariant of the trefoil coloured by the symmetric square.
-/
import Canon.Homfly.SymmetricColoured
import Canon.Lemmas.FurtherTheory.ColouredEulerOne
import Canon.Lemmas.FoamCategories.KRSS.TrefoilTwo
import Canon.Lemmas.Homfly.SymmetricColoured.TrefoilValue
import Canon.Lemmas.QuiverSeries.Bridge.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The trefoil coloured by the symmetric square

The reduced invariant of the right-handed trefoil coloured by `S²` is
`(q⁴ + q⁻² + q⁻⁴ + q⁻⁸) / a⁴ - (1 + q⁻² + q⁻⁶ + q⁻⁸) / a⁶ + q⁻⁶ / a⁸`. So its row of `a⁻⁴` is the
one that `FurtherTheory.finrank_trefoilTwo_reduced_sub` finds in reduced coloured homology at
`t = -1`.

## Main results

* `FurtherTheory.rightTrefoil_reduced_colour_two`: the value.
* `FurtherTheory.eval_neg_one_trefoilTwo_row`: the monomials of the four classes at `t = -1`.
-/

noncomputable section

namespace FurtherTheory

open Homfly Homfly.SymColour KnotsQuivers

/-- The weight of `i` boxes in the moment of the trefoil, with denominators cleared. -/
def trefoilWeight {K : Type} [Field K] (a q : K) (i : ℕ) : K :=
  (∏ t ∈ Finset.range i, (a ^ 2 * q ^ (2 * t) - q ^ 2)) /
    ((∏ t ∈ Finset.range i, (q ^ (2 * t + 2) - 1)) * a ^ i)

/-- The moment of the trefoil in the colour two in closed form. -/
theorem trefoilWeight_moment {K : Type} [Field K] {a q : K} (ha : a ≠ 0) (hq : q ≠ 0)
    (hd : ∀ t : ℕ, q ^ (2 * t + 2) - 1 ≠ 0) :
    ∑ i ∈ Finset.range 6, (-1) ^ (5 - i) * q ^ ((-3 : ℤ) * i * ((5 - i : ℕ) : ℤ) + 2 * i) *
        trefoilWeight a q i * trefoilWeight a q (5 - i) =
      ((q ^ 4 + q⁻¹ ^ 2 + q⁻¹ ^ 4 + q⁻¹ ^ 8) / a ^ 4 -
          (1 + q⁻¹ ^ 2 + q⁻¹ ^ 6 + q⁻¹ ^ 8) / a ^ 6 + q⁻¹ ^ 6 / a ^ 8) *
        ((a ^ 2 - 1) * (a ^ 2 * q ^ 2 - 1) * (a ^ 2 - q ^ 2) * a ^ 3 /
          ((q ^ 2 - 1) * (q ^ 4 - 1))) := by
  have h1 := hd 0
  have h2 := hd 1
  have h3 := hd 2
  have h4 := hd 3
  have h5 := hd 4
  norm_num at h1 h2 h3 h4 h5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, trefoilWeight,
    Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num [zpow_ofNat, zpow_neg]
  field_simp
  ring

/-- No even power of `q` but the zeroth is one. -/
theorem q_pow_sub_one_ne_zero (t : ℕ) : (AQField.q : AQField) ^ (2 * t + 2) - 1 ≠ 0 := fun h => by
  refine zpow_ne_one_of_independent independent_AQField ((2 * t + 2 : ℕ) : ℤ) (by omega)
    (Units.ext ?_)
  rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_one]
  exact sub_eq_zero.1 h

/-- **The reduced invariant of the right-handed trefoil coloured by `S²`.** -/
theorem rightTrefoil_reduced_colour_two {P : ℕ → AQField}
    (hP : IsReducedSymmetricColouredHomfly Knot.rightTrefoil P) :
    P 2 = ((AQField.q : AQField) ^ 4 + (AQField.q : AQField)⁻¹ ^ 2 + (AQField.q : AQField)⁻¹ ^ 4 +
          (AQField.q : AQField)⁻¹ ^ 8) / (AQField.a : AQField) ^ 4 -
        (1 + (AQField.q : AQField)⁻¹ ^ 2 + (AQField.q : AQField)⁻¹ ^ 6 +
          (AQField.q : AQField)⁻¹ ^ 8) / (AQField.a : AQField) ^ 6 +
        (AQField.q : AQField)⁻¹ ^ 6 / (AQField.a : AQField) ^ 8 := by
  refine mul_right_cancel₀ (QuiverSeries.SkeinModel.symmetricUnknotValue_ne_zero 2) ?_
  have e := congrFun (eq_trefoilSeq (P := fun r => P r * symmetricUnknotValue r) hP) 2
  beta_reduce at e
  rw [e, trefoilSeq, torusMoment, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hv := zpow_ne_one_of_independent independent_AQField
  have hS : shiftBrc AQField.a AQField.q (-1) ≠ 0 := shiftBrc_ne_zero independent_AQField (-1)
  set q : AQField := (AQField.q : AQField) with hqdef
  set a : AQField := (AQField.a : AQField) with hadef
  have hq : q ≠ 0 := AQField.q.ne_zero
  have ha : a ≠ 0 := AQField.a.ne_zero
  have hd : ∀ t : ℕ, q ^ (2 * t + 2) - 1 ≠ 0 := q_pow_sub_one_ne_zero
  have hfac : ∀ i, torusFactor AQField.a AQField.q i = trefoilWeight a q i := fun i => by
    rw [torusFactor_eq_prod AQField.a hv, trefoilWeight, ← Finset.card_range i,
      ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [QHolonomic.brc, shiftBrc_eq, neg_sub, Units.val_zpow_eq_zpow_val,
      Units.val_zpow_eq_zpow_val, ← hqdef, ← hadef, neg_add_rev, zpow_sub₀ hq, zpow_sub₀ hq,
      zpow_add₀ hq, zpow_add₀ hq, zpow_natCast, zpow_one, zpow_neg, zpow_neg, zpow_natCast,
      zpow_one, show q ^ (2 * t) = (q ^ t) ^ 2 by rw [← pow_mul, mul_comm],
      show q ^ (2 * t + 2) - 1 = (q ^ t * q) ^ 2 - 1 by ring]
    have hx : q ^ t ≠ 0 := pow_ne_zero t hq
    have h := hd t
    rw [show q ^ (2 * t + 2) = (q ^ t * q) ^ 2 by ring] at h
    generalize q ^ t = x at hx h ⊢
    rw [show x * q - q⁻¹ * x⁻¹ = ((x * q) ^ 2 - 1) / (x * q) by field_simp,
      show a * (x / q) - a⁻¹ * (q / x) = (a ^ 2 * x ^ 2 - q ^ 2) / (a * x * q) by field_simp]
    field_simp
  have hM := trefoilWeight_moment ha hq hd
  simp only [Nat.cast_ofNat, show 2 * 2 + 1 = 5 from rfl, Units.val_mul,
    Units.val_zpow_eq_zpow_val, hfac, ← hqdef, ← hadef]
  rw [hM, symmetricUnknotValue, Finset.prod_range_succ, Finset.prod_range_one, shiftBrc_eq]
  rw [shiftBrc_eq, ← hqdef, ← hadef] at hS
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, ← hqdef, ← hadef]
  have h1 : q ^ 2 - 1 ≠ 0 := hd 0
  have h2 : q ^ 4 - 1 ≠ 0 := hd 1
  have hS' : a ^ 2 - q ^ 2 ≠ 0 := fun h => hS (by
    norm_num [zpow_neg]
    field_simp
    linear_combination h)
  norm_num [zpow_neg, zpow_ofNat]
  rw [show q - q⁻¹ = (q ^ 2 - 1) / q by field_simp,
    show q ^ 2 - (q ^ 2)⁻¹ = (q ^ 4 - 1) / q ^ 2 by field_simp,
    show a * q⁻¹ - a⁻¹ * q = (a ^ 2 - q ^ 2) / (a * q) by field_simp]
  field_simp

/-- At `t = -1` the monomials of the four classes of Hochschild degree zero of the trefoil in
the colour two are the row of `a⁻⁴` of `FurtherTheory.rightTrefoil_reduced_colour_two`. -/
theorem eval_neg_one_trefoilTwo_row :
    RatFunc.eval (RingHom.id AQField) (-1)
        (∑ x ∈ ({(-14, 14), (-8, 10), (-6, 8), (-2, 6)} : Finset (ℤ × ℤ)),
          colouredMonomial 2 3 2 x.1 0 x.2) =
      ((AQField.q : AQField) ^ 4 + (AQField.q : AQField)⁻¹ ^ 2 + (AQField.q : AQField)⁻¹ ^ 4 +
        (AQField.q : AQField)⁻¹ ^ 8) / (AQField.a : AQField) ^ 4 := by
  have h : ∀ x : ℤ × ℤ, colouredMonomial 2 3 2 x.1 0 x.2 =
      RatFunc.C ((AQField.a : AQField) ^ (-4 : ℤ) * (AQField.q : AQField) ^ (-x.1 - 10)) *
        RatFunc.X ^ (x.1 + x.2 - 4) := fun x => by
    simp only [colouredMonomial, map_mul, map_zpow₀]
    norm_num
    rw [show -8 + (-2 + -x.1) = -x.1 - 10 by ring, show x.1 + x.2 + -4 = x.1 + x.2 - 4 by ring]
    rfl
  rw [Finset.sum_congr rfl fun x _ => h x, ColouredEulerOne.eval_neg_one_sum_zpow]
  norm_num [zpow_neg, zpow_ofNat, inv_pow]
  field_simp
  ring

end FurtherTheory

end
