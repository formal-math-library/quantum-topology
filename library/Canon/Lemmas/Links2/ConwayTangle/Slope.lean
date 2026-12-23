/-
The slope of a rational tangle is an isotopy invariant.
-/
import Canon.Knot.TwoBridgeLink
import Canon.Lemmas.Diagram.RationalFraction
import Canon.Lemmas.Links2.ConwayTangle.BracketPair
import Canon.Lemmas.Tangle.ClosureAssembly
import Canon.Published2.ConwayTangle.Row
import Canon.Tangle.UnorientedTangle
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The slope of a tangle diagram with four ends

At a unit `A` with `A ^ 4 = -1` a closed curve has the value `0` in the Kauffman bracket, and the
two coefficients of the bracket of a rational tangle of slope `x / y` are `A ^ 2 * x` and `y`, up to
a unit.  Since the bracket of a tangle is an isotopy invariant up to units, so is the slope.

## Main results

* `Published2.Links.ConwayTangle.hasSlope_rationalTangle`: the slope of a rational tangle.
* `Published2.Links.ConwayTangle.hasSlope_row`: the slope of a sum of rational tangles.
* `Published2.Links.ConwayTangle.slope_eq_of_isotopic`: invariance.
-/

namespace Published2.Links.ConwayTangle

open Diagram TangleB TangleB.PD Published2.ConwayTangle

variable {R : Type*} [CommRing R]

/-- At a unit `A` with `A ^ 4 = -1` the two coefficients of the bracket of `T` are, up to a unit,
`A ^ 2 * x` and `y`. -/
def HasSlope (A : Rˣ) (T : PD 2 2) (x y : R) : Prop :=
  ∃ u : Rˣ, bracketPair A T = (u * (A ^ 2 * x), u * y)

variable {A : Rˣ} (hA : (A : R) ^ 4 = -1) {S T : PD 2 2} {x y x' y' : R}

include hA

/-- A horizontal twist adds `1` or `-1` to the slope. -/
theorem HasSlope.hTwist (h : HasSlope A T x y) :
    HasSlope A (hTwist true T) (x + y) y ∧ HasSlope A (hTwist false T) (x - y) y := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨h1, h2⟩ := bracketPair_hTwist A T
  have hi : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  rw [hu] at h1 h2
  refine ⟨⟨u * A⁻¹, h1.trans (Prod.ext ?_ ?_)⟩, ⟨u * A, h2.trans (Prod.ext ?_ ?_)⟩⟩
  all_goals simp only [Units.val_mul]
  · linear_combination (-(u : R) * A * x) * hA - u * A * (x + y) * hi
  · ring
  · linear_combination (-(u : R) * (x - y) * ((A⁻¹ : Rˣ) : R)) * hA + (u * (x - y) * A ^ 3 -
      u * ((A⁻¹ : Rˣ) : R) * x * (((A⁻¹ : Rˣ) : R) * A + 1)) * hi
  · ring

/-- A vertical twist adds `1` or `-1` to the inverse of the slope. -/
theorem HasSlope.vTwist (h : HasSlope A T x y) :
    HasSlope A (vTwist true T) x (y + x) ∧ HasSlope A (vTwist false T) x (y - x) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨h1, h2⟩ := bracketPair_vTwist A T
  have hi : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  rw [hu] at h1 h2
  refine ⟨⟨u * A, h1.trans (Prod.ext ?_ ?_)⟩, ⟨u * A⁻¹, h2.trans (Prod.ext ?_ ?_)⟩⟩
  all_goals simp only [Units.val_mul]
  · ring
  · linear_combination (-(u : R) * y * ((A⁻¹ : Rˣ) : R) ^ 3) * hA + (u * A * x +
      u * y * A * ((A * ((A⁻¹ : Rˣ) : R)) ^ 2 + A * ((A⁻¹ : Rˣ) : R) + 1)) * hi
  · ring
  · linear_combination ((u : R) * (x - y) * ((A⁻¹ : Rˣ) : R)) * hA - u * (x - y) * A ^ 3 * hi

/-- The slopes of a sum add up. -/
theorem HasSlope.tangleSum (h : HasSlope A S x y) (h' : HasSlope A T x' y') :
    HasSlope A (tangleSum S T) (x * y' + y * x') (y * y') := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h'
  have hi : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  refine ⟨u * v, (bracketPair_tangleSum A S T).trans ?_⟩
  rw [hu, hv]
  refine Prod.ext ?_ ?_ <;> simp only [Units.val_mul]
  · linear_combination (-(u : R) * v * A ^ 4 * x * x' * ((A⁻¹ : Rˣ) : R) ^ 2) * hA +
      (u * v * A ^ 4 * x * x' * A ^ 2 * (A * ((A⁻¹ : Rˣ) : R) + 1)) * hi
  · ring

omit hA in
/-- The two tangles without crossings. -/
theorem hasSlope_zero_infty (A : Rˣ) :
    HasSlope A inftyTangle 1 0 ∧ HasSlope A zeroTangle 0 1 := by
  obtain ⟨h1, h0⟩ := bracketPair_zero_infty A
  refine ⟨⟨(A ^ 2)⁻¹, h1.trans ?_⟩, ⟨1, h0.trans (by simp)⟩⟩
  rw [← Units.val_pow_eq_pow_val, mul_one, Units.inv_mul, mul_zero]

/-- A band of horizontal or of vertical twists. -/
theorem HasSlope.iterate (h : HasSlope A T x y) (pos : Bool) (m : ℕ) :
    HasSlope A ((Diagram.hTwist pos)^[m] T) (x + (if pos then 1 else -1) * m * y) y ∧
      HasSlope A ((Diagram.vTwist pos)^[m] T) x (y + (if pos then 1 else -1) * m * x) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨a1, a2⟩ := h1.hTwist hA
    obtain ⟨b1, b2⟩ := h2.vTwist hA
    cases pos
    · refine ⟨?_, ?_⟩
      · convert a2 using 1
        push_cast
        simp
        ring
      · convert b2 using 1
        push_cast
        simp
        ring
    · refine ⟨?_, ?_⟩
      · convert a1 using 1
        push_cast
        simp
        ring
      · convert b1 using 1
        push_cast
        simp
        ring

omit hA in
/-- The length of a band with its sign. -/
theorem sign_mul_natAbs (a : ℤ) :
    (if decide (0 < a) then (1 : R) else -1) * (a.natAbs : R) = (a : R) := by
  by_cases ha : 0 < a
  · rw [decide_eq_true ha, if_pos rfl, one_mul, ← Int.cast_natCast, Int.natAbs_of_nonneg ha.le]
  · rw [decide_eq_false ha, if_neg Bool.false_ne_true, neg_one_mul, ← Int.cast_natCast,
      ← Int.cast_neg]
    exact congrArg _ (by omega)

/-- The slope of a rational tangle is the value of its continued fraction. -/
theorem hasSlope_rationalAux : ∀ (b : Bool) (l : List ℤ),
    HasSlope A (rationalAux b l) ((auxFraction b l).1 : R) (auxFraction b l).2
  | true, [] => by simpa [rationalAux, auxFraction, fraction] using (hasSlope_zero_infty A).1
  | false, [] => by simpa [rationalAux, auxFraction, fraction] using (hasSlope_zero_infty A).2
  | true, a :: l => by
    have h := ((hasSlope_rationalAux false l).iterate hA (decide (0 < a)) a.natAbs).1
    simp only [rationalAux, auxFraction, fraction, Prod.swap] at h ⊢
    rw [sign_mul_natAbs] at h
    push_cast
    rwa [add_comm ((a : R) * _)]
  | false, a :: l => by
    have h := ((hasSlope_rationalAux true l).iterate hA (decide (0 < a)) a.natAbs).2
    simp only [rationalAux, auxFraction, fraction, Prod.swap] at h ⊢
    rw [sign_mul_natAbs] at h
    push_cast
    rwa [add_comm ((a : R) * _)]


/-- The slope of a rational tangle is the value of its continued fraction. -/
theorem hasSlope_rationalTangle (a : List ℤ) :
    HasSlope A (rationalTangle a) ((fraction a).1 : R) (fraction a).2 :=
  hasSlope_rationalAux hA true a

omit hA in
/-- The slope of a sum of rational tangles is the sum of their slopes. -/
theorem hasSlope_row {a : List (List ℤ)} {x : List ℚ}
    (h : List.Forall₂ (fun a x => HasValue a x.num x.den) a x) :
    ∃ p q : ℤ, q ≠ 0 ∧ (p : ℚ) / q = x.sum ∧
      ∀ A : Rˣ, (A : R) ^ 4 = -1 → HasSlope A (row (a.map rationalTangle)) (p : R) q := by
  induction h with
  | nil =>
    exact ⟨0, 1, one_ne_zero, by simp, fun A _ => by simpa using! (hasSlope_zero_infty A).2⟩
  | @cons a x l y h _ ih =>
    obtain ⟨p, q, hq, hs, ih⟩ := ih
    unfold HasValue at h
    have hd : (fraction a).2 ≠ 0 := fun h0 => by
      have h1 : (fraction a).1 = 0 := by
        rw [h0, zero_mul] at h
        exact (mul_eq_zero.1 h).resolve_right (by exact_mod_cast x.den_nz)
      have := isCoprime_fraction a
      rw [h0, h1] at this
      exact not_isCoprime_zero_zero this
    refine ⟨(fraction a).1 * q + (fraction a).2 * p, (fraction a).2 * q, mul_ne_zero hd hq, ?_, ?_⟩
    · rw [List.sum_cons, ← hs]
      have hx : ((fraction a).1 : ℚ) = (fraction a).2 * x := by
        have h' : ((fraction a).1 : ℚ) * x.den = (fraction a).2 * x.num := by exact_mod_cast h
        have hn : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
        have hd' : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
        rw [hn, ← mul_assoc] at h'
        exact mul_right_cancel₀ hd' h'
      have hd' : ((fraction a).2 : ℚ) ≠ 0 := by exact_mod_cast hd
      have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
      push_cast
      rw [hx]
      field_simp
    · intro A hA
      have := (hasSlope_rationalTangle hA a).tangleSum hA (ih A hA)
      push_cast
      exact this


omit hA in
/-- The brackets of two diagrams of isotopic tangles agree up to a unit. -/
theorem exists_bracketPair_eq {c : ℕ} {P P' : PD 2 2} {o : P.Orientation} {o' : P'.Orientation}
    {X X' : TangleB 2 c} (hX : X.IsTangleOfType 1 1) (hX' : X'.IsTangleOfType 1 1)
    (hP : P.Presents o X) (hP' : P'.Presents o' X') (h : X.IsotopicB X') :
    ∃ u : Rˣ, bracketPair A P = (u * (bracketPair A P').1, u * (bracketPair A P').2) := by
  have key := RawPD.Presents.normalizedBracket_eq_of_isotopic (m := 1) (n := 1)
    ((presents_toRaw P o X).2 hP) ((presents_toRaw P' o' X').2 hP') hX hX' h
  rw [normalizedBracket_toRaw, normalizedBracket_toRaw] at key
  set ev := LaurentPolynomial.eval₂ (Int.castRingHom R) (-A ^ 2)
  have hu : ∀ (n : ℕ) (k : ℤ), IsUnit (ev ((-1) ^ n * LaurentPolynomial.T k)) := fun n k =>
    ((isUnit_one.neg.pow n).mul (LaurentPolynomial.isUnit_T k)).map ev
  obtain ⟨w, hw⟩ := hu (P.xCount o) (2 * (P.xCount o : ℤ) - P.yCount o)
  obtain ⟨w', hw'⟩ := hu (P'.xCount o') (2 * (P'.xCount o' : ℤ) - P'.yCount o')
  have e : ∀ τ, (w : R) * ev (P.bracket τ) = w' * ev (P'.bracket τ) := fun τ => by
    have := congrArg ev (DFunLike.congr_fun key τ)
    rw [hw, hw', ← map_mul, ← map_mul]
    exact this
  have e' : ∀ τ, (A : R) ^ P.numCrossings * ev (P.bracket τ) =
      (A ^ P.numCrossings * w⁻¹ * w' * (A ^ P'.numCrossings)⁻¹ : Rˣ) *
        (A ^ P'.numCrossings * ev (P'.bracket τ)) := fun τ => by
    have h1 : ev (P.bracket τ) = ((w⁻¹ : Rˣ) : R) * (w' * ev (P'.bracket τ)) := by
      rw [← e, ← mul_assoc, w.inv_mul, one_mul]
    have h2 : (((A ^ P'.numCrossings)⁻¹ : Rˣ) : R) * (A : R) ^ P'.numCrossings = 1 := by
      rw [← Units.val_pow_eq_pow_val, Units.inv_mul]
    rw [h1]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    linear_combination (-(A : R) ^ P.numCrossings * ((w⁻¹ : Rˣ) : R) * w' * ev (P'.bracket τ)) * h2
  refine ⟨A ^ P.numCrossings * w⁻¹ * w' * (A ^ P'.numCrossings)⁻¹, ?_⟩
  rw [bracketPair_eq, bracketPair_eq]
  refine Prod.ext ?_ ?_
  · rw [coeff_eq_bracket A P false ⟨Diagram.RationalJones.closePair false, by decide⟩ rfl,
      coeff_eq_bracket A P' false ⟨Diagram.RationalJones.closePair false, by decide⟩ rfl]
    exact e' _
  · rw [coeff_eq_bracket A P true ⟨Diagram.RationalJones.closePair true, by decide⟩ rfl,
      coeff_eq_bracket A P' true ⟨Diagram.RationalJones.closePair true, by decide⟩ rfl]
    exact e' _


omit hA in
/-- Two diagrams of isotopic tangles have the same slope. -/
theorem slope_eq_of_isotopic {c : ℕ} {P P' : PD 2 2} {o : P.Orientation} {o' : P'.Orientation}
    {X X' : TangleB 2 c} (hX : X.IsTangleOfType 1 1) (hX' : X'.IsTangleOfType 1 1)
    (hP : P.Presents o X) (hP' : P'.Presents o' X') (h : X.IsotopicB X') {p q p' q' : ℤ}
    (hs : ∀ A : ℂˣ, (A : ℂ) ^ 4 = -1 → HasSlope A P (p : ℂ) q)
    (hs' : ∀ A : ℂˣ, (A : ℂ) ^ 4 = -1 → HasSlope A P' (p' : ℂ) q') : p * q' = p' * q := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (n := 4) (by norm_num)
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  let A : ℂˣ := Units.mk0 z hz0
  obtain ⟨u, hu⟩ := hs A hz
  obtain ⟨v, hv⟩ := hs' A hz
  obtain ⟨w, hw⟩ := exists_bracketPair_eq (A := A) hX hX' hP hP' h
  rw [hu, hv] at hw
  have e1 : (u : ℂ) * (A ^ 2 * p) = w * (v * (A ^ 2 * p')) := congrArg Prod.fst hw
  have e2 : (u : ℂ) * q = w * (v * q') := congrArg Prod.snd hw
  have hne : (u : ℂ) * (w * v) * A ^ 2 ≠ 0 := by simp
  have : (p : ℂ) * q' = p' * q := by
    refine mul_left_cancel₀ hne ?_
    linear_combination (w * v * q') * e1 - (w * v * A ^ 2 * p') * e2
  exact_mod_cast this

omit hA in
/-- Two fractions that agree with the same reduced fraction agree. -/
theorem mul_eq_mul_of_isCoprime {x y p q p' q' : ℤ} (h0 : IsCoprime x y) (h : x * q = y * p)
    (h' : x * q' = y * p') : p * q' = p' * q := by
  obtain ⟨u, v, huv⟩ := h0
  linear_combination u * (p * h' - p' * h) + v * (q * h' - q' * h) - (p * q' - p' * q) * huv

end Published2.Links.ConwayTangle
