/-
The recursions of the symmetrically coloured invariants of the unknot and of the trefoil.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.RecursionAlgebra
import Canon.Lemmas.Homfly.SymmetricColoured.TrefoilValue
import Canon.Lemmas.Homfly.SymmetricColoured.UnknotQDeformed
import Canon.Published2.SymmetricHomfly.Recursion

/-!
# Recursions of the symmetrically coloured invariants of the unknot and of the trefoil

The proofs have their own recursions of the HOMFLY-PT invariants of the unknot and of the
right-handed trefoil coloured by the symmetric powers, and their values at `q = 1`.

## Main results

* `Published2.Links.SymmetricHomfly.trefoilOp_eq`,
  `Published2.Links.SymmetricHomfly.trefoilOperator_eq`,
  `Published2.Links.SymmetricHomfly.trefoilA_eq`: the recursion of the trefoil is the official one.
* `Published2.Links.SymmetricHomfly.unknotRecursion_eq`: so is that of the unknot, up to a unit.
* `Published2.Links.SymmetricHomfly.isQDeformedAPolynomial_rightTrefoil_iff`,
  `Published2.Links.SymmetricHomfly.isQDeformedAPolynomial_unknot_iff`: the official `Q`-deformed
  A-polynomials of the two knots are the unit multiples of the values at `q = 1`.
-/

noncomputable section

-- the iterated Laurent and polynomial rings need more steps of pending instance search
set_option maxSynthPendingDepth 4

namespace Published2.Links.SymmetricHomfly

open Polynomial _root_.Homfly Published2.SymmetricHomfly
open scoped LaurentPolynomial

/-- **The operator of order two of the trefoil is the official recursion**, over every commutative
ring and for all parameters. -/
theorem trefoilOp_eq {R : Type*} [CommRing R] (a q : R) :
    SymColour.trefoilOp a q = trefoilRecursion a q := by
  simp only [trefoilRecursion, SymColour.trefoilOp, SymColour.trefoilC₀, SymColour.trefoilC₁,
    SymColour.trefoilC₂, map_mul, map_add, map_sub, map_pow, map_neg, map_one]
  ring

/-- **The operator of the trefoil over the Laurent polynomials** `ℤ[a, a⁻¹][q, q⁻¹]` is the official
recursion for the two variables. -/
theorem trefoilOperator_eq : SymColour.trefoilOperator =
    trefoilRecursion (R := ℤ[T;T⁻¹][T;T⁻¹]) (LaurentPolynomial.C (LaurentPolynomial.T 1))
      (LaurentPolynomial.T 1) :=
  trefoilOp_eq _ _

/-- **The polynomial of the trefoil in the proofs is the official recursion at `q = 1`.** -/
theorem trefoilA_eq :
    SymColour.trefoilA = trefoilRecursion (R := ℤ[T;T⁻¹]) (LaurentPolynomial.T 1) 1 :=
  trefoilOp_eq _ _

/-- **The recursion of the unknot in the proofs is the official one up to the unit `-q`**, over the
Laurent polynomials `ℤ[a, a⁻¹][q, q⁻¹]`. -/
theorem unknotRecursion_eq {a q : ℤ[T;T⁻¹][T;T⁻¹]ˣ}
    (ha : (a : ℤ[T;T⁻¹][T;T⁻¹]) = LaurentPolynomial.C (LaurentPolynomial.T 1))
    (hq : (q : ℤ[T;T⁻¹][T;T⁻¹]) = LaurentPolynomial.T 1) :
    unknotRecursion a q = C (C (-(q : ℤ[T;T⁻¹][T;T⁻¹]))) * SymColour.unknotRecursion := by
  have ha' : LaurentPolynomial.C (LaurentPolynomial.T (-1)) = (↑a⁻¹ : ℤ[T;T⁻¹][T;T⁻¹]) :=
    (Units.inv_eq_of_mul_eq_one_right (by
      rw [ha, ← map_mul, ← LaurentPolynomial.T_add]
      simp)).symm
  have hq' : LaurentPolynomial.T (-1) = (↑q⁻¹ : ℤ[T;T⁻¹][T;T⁻¹]) :=
    (Units.inv_eq_of_mul_eq_one_right (by rw [hq, ← LaurentPolynomial.T_add]; simp)).symm
  rw [unknotRecursion, SymColour.unknotRecursion, SymColour.unknotLeadInt,
    SymColour.unknotConstInt, ha', hq', ← ha, ← hq]
  have h1 : (C (C (q : ℤ[T;T⁻¹][T;T⁻¹])) * C (C (↑q⁻¹ : ℤ[T;T⁻¹][T;T⁻¹])) :
      ℤ[T;T⁻¹][T;T⁻¹][X][X]) = 1 := by simp [← map_mul]
  have h2 : (C (C (a : ℤ[T;T⁻¹][T;T⁻¹])) * C (C (↑a⁻¹ : ℤ[T;T⁻¹][T;T⁻¹])) :
      ℤ[T;T⁻¹][T;T⁻¹][X][X]) = 1 := by simp [← map_mul]
  simp only [map_mul, map_sub, map_neg, map_pow, map_one]
  linear_combination (-X) * h1 +
    C (C (q : ℤ[T;T⁻¹][T;T⁻¹])) * C X * C (C (a : ℤ[T;T⁻¹][T;T⁻¹])) * h2

/-- A unit multiple of a `Q`-deformed A-polynomial is one. -/
theorem isQDeformedAPolynomial_C_mul {f : ℕ → AQField} {A : ℤ[T;T⁻¹][X][X]}
    (h : IsQDeformedAPolynomial f A) {r : ℤ[T;T⁻¹]} (hr : IsUnit r) :
    IsQDeformedAPolynomial f (C (C r) * A) := by
  obtain ⟨γ, h1, h2, h3, rfl⟩ := h
  have hr' : IsUnit (C (C (LaurentPolynomial.C r)) : ℤ[T;T⁻¹][T;T⁻¹][X][X]) :=
    ((hr.map LaurentPolynomial.C).map C).map C
  refine ⟨C (C (LaurentPolynomial.C r)) * γ, fun s hs => h1 s (hr'.dvd_mul_left.1 hs), ?_,
    fun β hβ hrec => (natDegree_C_mul_le _ _).trans (h3 β hβ hrec), ?_⟩
  · refine SymColour.isRecursion_iff.2 fun n => ?_
    rw [Polynomial.map_mul, map_C, SymColour.opValue_C_mul, SymColour.isRecursion_iff.1 h2,
      mul_zero]
  · simp [Polynomial.map_mul]

/-- **The polynomial of the trefoil.**  The `Q`-deformed A-polynomials of the symmetrically coloured
invariants of the right-handed trefoil are exactly the unit multiples of the polynomial of the
proofs. -/
theorem isQDeformedAPolynomial_rightTrefoil_iff {P : ℕ → AQField}
    (hP : IsSymmetricColouredHomfly Knot.rightTrefoil P) {A : ℤ[T;T⁻¹][X][X]} :
    IsQDeformedAPolynomial P A ↔ ∃ r : ℤ[T;T⁻¹], IsUnit r ∧ A = C (C r) * SymColour.trefoilA := by
  rw [SymColour.eq_trefoilSeq hP]
  refine ⟨SymColour.eq_of_isQDeformedAPolynomial_trefoilSeq, ?_⟩
  rintro ⟨r, hr, rfl⟩
  exact isQDeformedAPolynomial_C_mul SymColour.isQDeformedAPolynomial_trefoilSeq hr

/-- **The polynomial of the unknot.**  The `Q`-deformed A-polynomials of the symmetrically coloured
invariants of the unknot are exactly the unit multiples of the polynomial of the proofs. -/
theorem isQDeformedAPolynomial_unknot_iff {A : ℤ[T;T⁻¹][X][X]} :
    IsQDeformedAPolynomial symmetricUnknotValue A ↔
      ∃ r : ℤ[T;T⁻¹], IsUnit r ∧ A = C (C r) * SymColour.unknotAPoly := by
  constructor
  · intro h
    obtain ⟨u, hu, rfl⟩ := SymColour.exists_unit_eq_unknotAPoly h
    obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.1 hu
    exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact isQDeformedAPolynomial_C_mul SymColour.isQDeformedAPolynomial_unknot hr

end Published2.Links.SymmetricHomfly
