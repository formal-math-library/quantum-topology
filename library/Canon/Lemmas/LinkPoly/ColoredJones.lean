/-
Rules for the coloured Jones polynomials of a diagram: change of ring and evaluation.
-/
import Canon.LinkPoly.ColoredJones
import Canon.Lemmas.LinkPoly.QDegree
import Canon.Lemmas.LinkPoly.MultiBracket
import Canon.Lemmas.LinkPoly.CableBracket

/-!
# Change of ring and evaluation for the coloured Jones polynomials

The coloured Jones polynomial of a diagram is a Laurent polynomial in the variable `A` of the
Kauffman bracket.  This file relates it to the same expression at a unit of a commutative ring,
and evaluates quotients of two such Laurent polynomials, read as rational functions of `A`, at a
point where the denominator does not vanish.

## Main results

* `LinkPoly.cableBracketAt_eq_bracketAt`, `LinkPoly.polynomialBracketAt_eq_multiBracketAt`,
  `LinkPoly.coloredJonesAt_eq_multiBracketAt`, `LinkPoly.coloredJones_eq_multiBracket`: the sums
  written out in the definition are the Kauffman bracket of a cable and the multi-bracket.
* `LinkPoly.map_coloredJonesAt`, `LinkPoly.eval₂_coloredJones`: change of ring and evaluation.
* `LinkPoly.coloredJonesAt_of_numCrossings_eq_zero`,
  `LinkPoly.coloredJones_of_numCrossings_eq_zero`: the values on diagrams without crossings.
* `LinkPoly.eval_toRatFunc_div`: the value of a quotient of two Laurent polynomials, read as a
  rational function, is the quotient of their values.
-/

open Polynomial

universe u

namespace LinkPoly

open Diagram LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- The bracket of a cable that `LinkPoly.cableBracketAt` writes out as a state sum is the
Kauffman state sum `LinkPoly.bracketAt` of the cable. -/
theorem cableBracketAt_eq_bracketAt (A : Rˣ) (D : PD) (m : D.Component → ℕ) :
    cableBracketAt A D m = bracketAt A (D.cable m) :=
  rfl

/-- The linear extension `LinkPoly.polynomialBracketAt` of the bracket to a polynomial in the
cables is the multi-bracket `LinkPoly.multiBracketAt` with the same polynomial on every
component. -/
theorem polynomialBracketAt_eq_multiBracketAt (A : Rˣ) (D : PD) (p : Polynomial R) :
    polynomialBracketAt A D p = multiBracketAt A D fun _ => p :=
  rfl

/-- The coloured Jones expression at `A` in terms of the multi-bracket: the factor depending on
the writhe and the sign, times the multi-bracket at `A` of the diagram in which every component
carries the Chebyshev polynomial `S_{n-1}`. -/
theorem coloredJonesAt_eq_multiBracketAt (A : Rˣ) (D : PD) (o : D.Orientation) (n : ℕ) :
    coloredJonesAt A D o n =
      ((((-1 : Rˣ) ^ (n - 1) * A⁻¹ ^ (n ^ 2 - 1)) ^ D.writhe o : Rˣ) : R) *
        (-1) ^ ((n - 1) * Fintype.card D.Component) *
        multiBracketAt A D fun _ => Chebyshev.S R ((n : ℤ) - 1) :=
  rfl

/-- The coloured Jones polynomial in terms of the Kauffman multi-bracket: the factor depending on
the writhe and the sign, times the multi-bracket of the diagram in which every component carries
the Chebyshev polynomial `S_{n-1}`. -/
theorem coloredJones_eq_multiBracket (D : PD) (o : D.Orientation) (n : ℕ) :
    coloredJones D o n =
      ((((-1 : ℤ[T;T⁻¹]ˣ) ^ (n - 1) * (isUnit_T (R := ℤ) 1).unit⁻¹ ^ (n ^ 2 - 1)) ^ D.writhe o :
          ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        (-1) ^ ((n - 1) * Fintype.card D.Component) *
        multiBracket D fun _ => Chebyshev.S ℤ[T;T⁻¹] ((n : ℤ) - 1) :=
  rfl

/-- A ring homomorphism carries the coloured Jones expression at `A` to the coloured Jones
expression at the image of `A`. -/
theorem map_coloredJonesAt {S : Type*} [CommRing S] (φ : R →+* S) (A : Rˣ) (D : PD)
    (o : D.Orientation) (n : ℕ) :
    φ (coloredJonesAt A D o n) = coloredJonesAt (Units.map (φ : R →* S) A) D o n := by
  rw [coloredJonesAt_eq_multiBracketAt, coloredJonesAt_eq_multiBracketAt, map_mul, map_mul,
    map_multiBracketAt, map_pow, map_neg, map_one]
  have h1 : (fun _ : D.Component => (Chebyshev.S R ((n : ℤ) - 1)).map φ)
      = fun _ => Chebyshev.S S ((n : ℤ) - 1) := by
    funext _
    exact Chebyshev.map_S φ _
  have h2 : φ ((((-1 : Rˣ) ^ (n - 1) * A⁻¹ ^ (n ^ 2 - 1)) ^ D.writhe o : Rˣ) : R)
      = ((((-1 : Sˣ) ^ (n - 1) * (Units.map (φ : R →* S) A)⁻¹ ^ (n ^ 2 - 1)) ^ D.writhe o : Sˣ)
        : S) := by
    have h : ∀ u : Rˣ, φ (u : R) = ((Units.map (φ : R →* S) u : Sˣ) : S) := fun u => rfl
    rw [h, map_zpow, map_mul, map_pow, map_pow, map_inv]
    congr 4
    ext
    simp
  rw [h1, h2]

/-- The value at a unit `A` of a commutative ring of the coloured Jones polynomial of a diagram
is the coloured Jones expression at `A`. -/
theorem eval₂_coloredJones (A : Rˣ) (D : PD) (o : D.Orientation) (n : ℕ) :
    eval₂ (Int.castRingHom R) A (coloredJones D o n) = coloredJonesAt A D o n := by
  unfold coloredJones
  rw [map_coloredJonesAt]
  congr 1
  ext
  simp [LaurentPolynomial.eval₂_T]

/-- The coloured Jones expression of an oriented diagram without crossings: each loop contributes
`(-1) ^ (n - 1)` times the value of the Chebyshev polynomial `S_{n-1}` at the value of a circle. -/
theorem coloredJonesAt_of_numCrossings_eq_zero (A : Rˣ) (D : PD) (o : D.Orientation)
    (h : D.numCrossings = 0) (n : ℕ) :
    coloredJonesAt A D o n
      = ((-1) ^ (n - 1) * (Chebyshev.S R ((n : ℤ) - 1)).eval
          (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)) ^ D.loops :=
  coloredJonesSum_of_numCrossings_eq_zero A D o h n

/-- The coloured Jones polynomial of an oriented diagram without crossings: each loop contributes
`A ^ (2 * (n - 1)) + A ^ (2 * (n - 1) - 4) + ⋯ + A ^ (-2 * (n - 1))`. -/
theorem coloredJones_of_numCrossings_eq_zero (D : PD) (o : D.Orientation)
    (h : D.numCrossings = 0) (n : ℕ) :
    coloredJones D o n = (∑ k ∈ Finset.range n, T (2 * ((n : ℤ) - 1) - 4 * (k : ℤ))) ^ D.loops :=
  coloredJonesSum_unit_T_of_numCrossings_eq_zero D o h n

/-- The value of a quotient of two polynomials, read as a rational function, at a point where the
denominator does not vanish, is the quotient of the values. -/
theorem ratFunc_eval_div {K L : Type u} [Field K] [Field L] (f : K →+* L) (a : L)
    (p q : Polynomial K) (hq : q.eval₂ f a ≠ 0) :
    RatFunc.eval f a
        (algebraMap (Polynomial K) (RatFunc K) p / algebraMap (Polynomial K) (RatFunc K) q)
      = p.eval₂ f a / q.eval₂ f a := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
  set x : RatFunc K :=
    algebraMap (Polynomial K) (RatFunc K) p / algebraMap (Polynomial K) (RatFunc K) q with hx
  have h1 : x.num * q = p * x.denom := (RatFunc.num_mul_eq_mul_denom_iff hq0).mpr hx
  have h2 : x.denom ∣ q := RatFunc.denom_div_dvd p q
  have hd : x.denom.eval₂ f a ≠ 0 := by
    obtain ⟨c, hc⟩ := h2
    intro h0
    apply hq
    rw [hc, Polynomial.eval₂_mul, h0, zero_mul]
  have h3 := congrArg (Polynomial.eval₂ f a) h1
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_mul] at h3
  unfold RatFunc.eval
  rw [div_eq_div_iff hd hq]
  exact h3

/-- A Laurent polynomial with integer coefficients, read as a rational function, is a quotient of
a polynomial by a power of the variable. -/
theorem toRatFunc_eq_div (P : ℤ[T;T⁻¹]) :
    ∃ (n : ℕ) (P' : Polynomial ℤ), Polynomial.toLaurent P' = P * LaurentPolynomial.T n ∧
      toRatFunc P = algebraMap (Polynomial ℚ) (RatFunc ℚ) (P'.map (Int.castRingHom ℚ))
        / algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ n) := by
  obtain ⟨n, P', hP'⟩ := LaurentPolynomial.exists_T_pow P
  refine ⟨n, P', hP', ?_⟩
  have hX : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ n) ≠ 0 := by
    rw [map_pow, RatFunc.algebraMap_X]
    exact pow_ne_zero _ RatFunc.X_ne_zero
  rw [eq_div_iff hX]
  have h2 : toRatFunc (LaurentPolynomial.T n)
      = algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ n) := by
    unfold toRatFunc
    rw [LaurentPolynomial.eval₂_T_n, map_pow, RatFunc.algebraMap_X]
    rfl
  rw [← toRatFunc_toLaurent, ← h2, hP', map_mul]

/-- The value at a nonzero element `a` of a field of characteristic zero of a quotient of two
Laurent polynomials with integer coefficients, read as a rational function: if the denominator
does not vanish at `a`, it is the quotient of the values of the two Laurent polynomials. -/
theorem eval_toRatFunc_div {L : Type} [Field L] [CharZero L] (a : Lˣ) (P Q : ℤ[T;T⁻¹])
    (hQ : LaurentPolynomial.eval₂ (Int.castRingHom L) a Q ≠ 0) :
    RatFunc.eval (algebraMap ℚ L) (a : L) (toRatFunc P / toRatFunc Q)
      = LaurentPolynomial.eval₂ (Int.castRingHom L) a P
        / LaurentPolynomial.eval₂ (Int.castRingHom L) a Q := by
  obtain ⟨n, P', hP', hP⟩ := toRatFunc_eq_div P
  obtain ⟨m, Q', hQ', hQr⟩ := toRatFunc_eq_div Q
  have ha : (a : L) ≠ 0 := a.ne_zero
  have hev : ∀ p : Polynomial ℤ, (p.map (Int.castRingHom ℚ)).eval₂ (algebraMap ℚ L) (a : L)
      = LaurentPolynomial.eval₂ (Int.castRingHom L) a (Polynomial.toLaurent p) := by
    intro p
    rw [LaurentPolynomial.eval₂_toLaurent, Polynomial.eval₂_map]
    congr 1
    exact RingHom.ext_int _ _
  have hXn : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ n) ≠ 0 := by
    rw [map_pow, RatFunc.algebraMap_X]
    exact pow_ne_zero _ RatFunc.X_ne_zero
  have hXm : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ m) ≠ 0 := by
    rw [map_pow, RatFunc.algebraMap_X]
    exact pow_ne_zero _ RatFunc.X_ne_zero
  have hPa : LaurentPolynomial.eval₂ (Int.castRingHom L) a (Polynomial.toLaurent P')
      = LaurentPolynomial.eval₂ (Int.castRingHom L) a P * (a : L) ^ n := by
    rw [hP', map_mul, LaurentPolynomial.eval₂_T_n]
  have hQa : LaurentPolynomial.eval₂ (Int.castRingHom L) a (Polynomial.toLaurent Q')
      = LaurentPolynomial.eval₂ (Int.castRingHom L) a Q * (a : L) ^ m := by
    rw [hQ', map_mul, LaurentPolynomial.eval₂_T_n]
  have hquot : toRatFunc P / toRatFunc Q
      = algebraMap (Polynomial ℚ) (RatFunc ℚ) (P'.map (Int.castRingHom ℚ) * Polynomial.X ^ m)
        / algebraMap (Polynomial ℚ) (RatFunc ℚ)
          (Q'.map (Int.castRingHom ℚ) * Polynomial.X ^ n) := by
    rw [hP, hQr, map_mul, map_mul, div_div_div_eq,
      mul_comm (algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ n))]
  rw [hquot, ratFunc_eval_div, Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_X_pow, hev, hev, hPa, hQa]
  · field_simp
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, hev, hQa]
    exact mul_ne_zero (mul_ne_zero hQ (pow_ne_zero _ ha)) (pow_ne_zero _ ha)

end LinkPoly
