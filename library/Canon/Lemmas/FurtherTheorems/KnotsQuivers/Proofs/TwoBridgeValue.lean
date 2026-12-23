/-
The first reduced invariant of a knot: only even powers of `a`, and its value at `a = 1`, `q = i`.
-/
import Canon.Lemmas.FurtherTheory.KRSSEuler.Main
import Canon.Lemmas.FurtherTheory.RationalTangleDeterminant
import Canon.Lemmas.FurtherTheory.ReflectedClosure
import Canon.Lemmas.FoamCategories.KRSS.Superpolynomial
import Canon.Lemmas.Homfly.PolynomialParity
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.LaurentPolynomial.FiniteRange
import Canon.Lemmas.LinkPoly.SkeinModels
import Canon.Lemmas.FurtherTheorems.KnotsQuivers.Proofs.TwoBridge

/-!
# The first reduced invariant of a knot

The reduced invariant of a knot with the colour `S^1` is its HOMFLY polynomial.  So it does not
change with the sign of `a`, and at `a = 1`, `q = i` its absolute value is the determinant, which
is `p` for the rational knot of `p / s`.

## Main results

* `FurtherTheorems.KnotsQuivers.reduced_one_eq`: the invariant is the HOMFLY polynomial.
* `FurtherTheorems.KnotsQuivers.specialises_reduced_one_neg`: the sign of `a` does not matter.
* `FurtherTheorems.KnotsQuivers.exists_specialises_reduced_one`: the value at `a = 1`, `q = i`.
-/

open scoped Manifold
open Homfly LaurentPolynomial
open Homfly.SymColour (Specialises)
open FurtherTheory.ColouredEulerOne (polynomialValue)

noncomputable section

namespace FurtherTheorems.KnotsQuivers

/-- The reduced invariant of a knot with the colour `S^1` is the HOMFLY polynomial at `l = a⁻¹` and
`m = q - q⁻¹`. -/
theorem reduced_one_eq {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {P : ℕ → AQField}
    (hP : IsReducedSymmetricColouredHomfly K P) :
    P 1 = polynomialValue (polynomial (n := 0) K.toSphere) := by
  obtain ⟨S, hS⟩ := FoamCat.exists_isReducedSymmetricSuperpolynomial K
  rw [← FurtherTheory.KRSSEuler.eval_neg_one_eq_reducedHomfly hS hP,
    FurtherTheory.ColouredEulerOne.eval_neg_one_superpolynomial_one hS]

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- The value of a Laurent polynomial in `l = a⁻¹` and `m = q - q⁻¹`. -/
theorem specialises_polynomialValue {φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] F} {α m : Fˣ} {κ : F}
    (ha : Specialises φ (AQField.a : AQField) α) (hq : Specialises φ (AQField.q : AQField) κ)
    (hκ : κ ≠ 0) (hm : (m : F) = κ - κ⁻¹) (R : LaurentPolynomial (LaurentPolynomial ℤ)) :
    Specialises φ (polynomialValue R) (eval₂ (eval₂ (Int.castRingHom F) α⁻¹) m R) := by
  have hint : ∀ x : ℤ, Specialises φ (x : AQField) (x : F) := fun x => by
    simpa using Specialises.algebraMap (φ := φ) (x : MvPolynomial (Fin 2) ℚ)
  have hin : ∀ c : LaurentPolynomial ℤ, Specialises φ
      (eval₂ (Int.castRingHom AQField) AQField.a⁻¹ c) (eval₂ (Int.castRingHom F) α⁻¹ c) := by
    intro c
    induction c using LaurentPolynomial.induction_on' with
    | add p q hp hq => simpa only [map_add] using hp.add hq
    | C_mul_T j x =>
      simp only [eval₂_C_mul_T, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val]
      exact (hint x).mul ((ha.inv α.ne_zero).zpow (inv_ne_zero α.ne_zero) j)
  induction R using LaurentPolynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | C_mul_T j c =>
    simp only [polynomialValue, eval₂_C_mul_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    refine (hin c).mul (Specialises.zpow ?_ m.ne_zero j)
    rw [hm]
    exact hq.sub (by simpa using hq.inv hκ)

/-- The skein relation with both parameters negated is the same relation. -/
theorem isHomflyPolynomial_of_neg {R : Type*} [CommRing R] {a : Rˣ} {z : R}
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R}
    (h : IsHomflyPolynomial (-a) (-z) P) : IsHomflyPolynomial a z P := by
  refine ⟨h.1, h.2.1, fun n m Kp Km K0 hT => ?_, ?_⟩
  · have := h.2.2.1 n m Kp Km K0 hT
    rw [inv_neg, Units.val_neg, Units.val_neg] at this
    linear_combination -this
  · have := h.2.2.2
    exact fun x y hxy => this (by simpa using hxy)

omit [Algebra ℚ F] in
/-- The HOMFLY polynomial of a knot does not change with the sign of `l`. -/
theorem eval₂_polynomial_neg
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (l m : Fˣ) :
    eval₂ (eval₂ (Int.castRingHom F) (-l)) m (polynomial (n := 0) K) =
      eval₂ (eval₂ (Int.castRingHom F) l) m (polynomial (n := 0) K) := by
  have h1 : eval₂ (eval₂ (Int.castRingHom F) (-l)) m (polynomial (n := 0) K) =
      eval₂ (eval₂ (Int.castRingHom F) (-l)) (-m) (polynomial (n := 0) K) := by
    rw [eval₂_eq_sum, eval₂_eq_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases Int.even_or_odd k with hk | hk
    · rw [hk.neg_zpow]
    · rw [coeff_polynomial_eq_zero K (by simpa using hk), map_zero, zero_mul, zero_mul]
  rw [h1]
  set σ : LaurentPolynomial (LaurentPolynomial ℤ) →+* F := eval₂ (eval₂ (Int.castRingHom F) l) m
  have hm : σ (T 1) = m := by simp [σ]
  have hl : Units.map (σ : LaurentPolynomial (LaurentPolynomial ℤ) →* F) laurentV⁻¹ = l⁻¹ :=
    Units.ext (show σ (C (T (-1))) = _ by simp [σ])
  have hQ := polynomial_isHomflyPolynomial.map σ (hm ▸ (IsRegular.of_ne_zero m.ne_zero).left)
  rw [hl, hm] at hQ
  refine map_polynomial_eq_of_isHomflyPolynomial _ (RingHom.id F) (a := -l⁻¹) (z := -m) ?_ ?_ ?_
    (Q := fun n L => σ (polynomial L)) ?_ K
  · simp
  · simp
  · simp
  · exact isHomflyPolynomial_of_neg (by simpa using hQ)

variable {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {P : ℕ → AQField}

/-- The value of the first reduced invariant of a knot at a point where `q` is not a sign. -/
theorem specialises_reduced_one (hP : IsReducedSymmetricColouredHomfly K P) (α : Fˣ) {m : Fˣ}
    {κ : F} (hκ : κ ≠ 0) (hm : (m : F) = κ - κ⁻¹) :
    Specialises (MvPolynomial.aeval ![(α : F), κ]) (P 1)
      (eval₂ (eval₂ (Int.castRingHom F) α⁻¹) m (polynomial (n := 0) K.toSphere)) := by
  rw [reduced_one_eq hP]
  have h := fun i =>
    Specialises.algebraMap (φ := MvPolynomial.aeval ![(α : F), κ]) (MvPolynomial.X i)
  simp only [MvPolynomial.aeval_X] at h
  exact specialises_polynomialValue (h 0) (h 1) hκ hm _

/-- The first reduced invariant of a knot does not change with the sign of `a`. -/
theorem specialises_reduced_one_neg (hP : IsReducedSymmetricColouredHomfly K P) (α : Fˣ) {κ : F}
    (hκ : κ ≠ 0) (hκ' : κ ^ 2 ≠ 1) {y : F}
    (h : Specialises (MvPolynomial.aeval ![(α : F), κ]) (P 1) y) :
    Specialises (MvPolynomial.aeval ![-(α : F), κ]) (P 1) y := by
  have hm : κ - κ⁻¹ ≠ 0 := fun h0 => hκ' (by
    rw [pow_two]; nth_rw 2 [sub_eq_zero.1 h0]; exact mul_inv_cancel₀ hκ)
  have h1 := specialises_reduced_one hP α hκ (Units.val_mk0 hm)
  have h2 := specialises_reduced_one hP (-α) hκ (Units.val_mk0 hm)
  rw [inv_neg, eval₂_polynomial_neg, ← h.unique h1] at h2
  exact h2

open Complex (I) in
/-- At `l = 1`, `m = 2 i` the absolute value of the HOMFLY polynomial of a knot is the
determinant. -/
theorem norm_eval₂_polynomial
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {D : Diagram.PD} {o : D.Orientation} (hD : D.IsDiagramOfSphere o K) {m : ℂˣ}
    (hm : (m : ℂ) = I - I⁻¹) :
    ‖eval₂ (eval₂ (Int.castRingHom ℂ) 1) m (polynomial (n := 0) K)‖ = LinkPoly.determinant D o := by
  set x : ℂˣ := Units.mk0 (-I) (neg_ne_zero.2 Complex.I_ne_zero)
  have hx : (x ^ 2)⁻¹ = (-1 : ℂˣ) := Units.ext (by simp [x])
  have hz : (x : ℂ) - ((x⁻¹ : ℂˣ) : ℂ) = -m := by
    simp only [x, hm, Units.val_inv_eq_inv_val, Units.val_mk0, Complex.inv_I, inv_neg]
    ring
  have hJ := LinkPoly.isHomflyPT_jonesAt x
  rw [hx, hz] at hJ
  obtain ⟨Q, hQ, hQD⟩ := exists_isHomflyPolynomial_of_isHomflyPT
    (IsRegular.of_ne_zero (neg_ne_zero.2 m.ne_zero)).left hJ
  have hv : eval₂ (Int.castRingHom ℂ) x (LinkPoly.jones D o) = LinkPoly.jonesAt x D o := by
    simp [LinkPoly.jones, LinkPoly.jonesAt, mul_comm]
  have h := map_polynomial_eq_of_isHomflyPolynomial (eval₂ (eval₂ (Int.castRingHom ℂ) 1) m)
    (RingHom.id ℂ) (a := 1) (z := (m : ℂ)) (by simp) (by simp) (by simp)
      (isHomflyPolynomial_of_neg hQ) (k := 0) K
  rw [h, RingHom.id_apply, hQD 0 K ⟨D, o⟩ hD, ← hv]
  rfl

/-- The rational knot of `p / s` has a diagram with determinant `p`. -/
theorem exists_determinant_eq {p : ℕ} {s : ℤ} (h : Knot.IsTwoBridgeLink p s K.toSphere) :
    ∃ (D : Diagram.PD) (o : D.Orientation),
      D.IsDiagramOfSphere o K.toSphere ∧ LinkPoly.determinant D o = p := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (odd_of_isTwoBridgeLink h).pos.ne'
  obtain ⟨x, hx⟩ : ∃ x : ℤ, x * p + -s ≠ 0 := by
    by_cases hs : s = 0
    · exact ⟨1, by simpa [hs] using hp⟩
    · exact ⟨0, by simpa using hs⟩
  obtain ⟨a, ha, o, ho⟩ := exists_isDiagramOf_denominator h x
  obtain ⟨σ, hσ⟩ := Diagram.exists_units_fraction_eq hp h.1.neg_right ha
  obtain ⟨o₁, -, ho₁⟩ := FurtherTheory.exists_numerator_reverse
    (FurtherTheory.isReflection_map_neg (x :: a)) o
  obtain ⟨o₂, ho₂⟩ := Diagram.PD.Orientation.exists_reverse o₁
  obtain ⟨ε, hε, hf⟩ := Diagram.fraction_map_neg (0 :: x :: a)
  replace hf : Diagram.fraction ((0 :: x :: a).map Neg.neg) =
      (ε * σ * p, -(ε * σ * (x * p + -s))) := by
    rw [hf]
    simp only [Diagram.fraction, hσ]
    ext <;> ring
  have hεσ : |ε * (σ : ℤ)| = 1 := by
    rcases hε with rfl | rfl <;> rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have h0 : ε * (σ : ℤ) ≠ 0 := fun h0 => by simp [h0] at hεσ
  refine ⟨_, o₂, by simpa using
    (ho₁ _ (Diagram.PD.isDiagramOfSphere_toSphere_iff.2 ho)).reverse ho₂, ?_⟩
  rw [FurtherTheory.determinant_numerator_rationalTangle (hf ▸ mul_ne_zero h0 hp)
    (hf ▸ neg_ne_zero.2 (mul_ne_zero h0 hx)), hf]
  have : |(ε * σ * p : ℤ)| = p := by rw [abs_mul, hεσ, one_mul, Nat.abs_cast]
  exact_mod_cast this

open Complex (I) in
/-- The first reduced invariant of the rational knot of `p / s` has the same value at `a = 1`,
`q = i` and at `a = -1`, `q = i`, and the absolute value of this number is `p`. -/
theorem exists_specialises_reduced_one (hP : IsReducedSymmetricColouredHomfly K P) {p : ℕ} {s : ℤ}
    (h : Knot.IsTwoBridgeLink p s K.toSphere) :
    ∃ y : ℂ, ‖y‖ = p ∧ Specialises (MvPolynomial.aeval ![1, I]) (P 1) y ∧
      Specialises (MvPolynomial.aeval ![-1, I]) (P 1) y := by
  obtain ⟨D, o, hD, hp⟩ := exists_determinant_eq h
  have hm : I - I⁻¹ ≠ 0 := by simp [← two_mul]
  have hy := specialises_reduced_one hP 1 Complex.I_ne_zero (Units.val_mk0 hm)
  have hy' := specialises_reduced_one_neg hP 1 Complex.I_ne_zero (by norm_num) hy
  rw [inv_one] at hy hy'
  exact ⟨_, (norm_eval₂_polynomial hD (Units.val_mk0 hm)).trans hp, hy, hy'⟩

end FurtherTheorems.KnotsQuivers
