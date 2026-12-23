/-
The HOMFLY polynomial at `l⁻¹ = q ^ j` and `m = q - q⁻¹`.
-/
import Canon.Lemmas.Homfly.PolynomialValues
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The HOMFLY polynomial at `l⁻¹ = q ^ j` and `m = q - q⁻¹`

For an integer `j` the ring `ℤ[q, q⁻¹]` carries a HOMFLY polynomial with the parameters `q ^ j`
and `q - q⁻¹`, whose skein relation is `q ^ j P(L₊) - q ^ (-j) P(L₋) = (q - q⁻¹) P(L₀)`: the
quantum integer `[j]` is the quotient of `q ^ j - q ^ (-j)` by `q - q⁻¹`.  A ring homomorphism
from `ℤ[l, l⁻¹, m, m⁻¹]` to a field that contains `ℤ[q, q⁻¹]` and sends `l⁻¹` to `q ^ j` and `m`
to `q - q⁻¹` therefore sends the HOMFLY polynomial `P_L(l, m)` of every link into `ℤ[q, q⁻¹]`:
by the uniqueness of HOMFLY polynomials, the image is the value of that polynomial.

## Main results

* `Homfly.T_sub_T_neg_ne_zero`: the Laurent polynomial `q - q⁻¹` is not zero.
* `Homfly.val_unit_T_zpow`: the powers of the unit `q` of `ℤ[q, q⁻¹]`.
* `Homfly.IsHomflyPolynomial.map`: a ring homomorphism carries HOMFLY polynomials to HOMFLY
  polynomials.
* `Homfly.exists_isHomflyPolynomial_T_zpow`: existence with the parameters `q ^ j`, `q - q⁻¹`.
* `Homfly.map_polynomial_eq_of_isHomflyPolynomial`: a ring homomorphism from `ℤ[l, l⁻¹, m, m⁻¹]`
  to a field sends `P_L(l, m)` to the image of the value at `L` of a HOMFLY polynomial whose
  parameters have the images of `l⁻¹` and `m`.
-/

open scoped Manifold

namespace Homfly

open Knot LaurentPolynomial

/-- The Laurent polynomial `q - q⁻¹` with integer coefficients is not zero. -/
theorem T_sub_T_neg_ne_zero : (T 1 - T (-1) : LaurentPolynomial ℤ) ≠ 0 := by
  intro h
  have h2 := congrArg (eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)) h
  rw [map_sub, eval₂_T, eval₂_T, map_zero] at h2
  norm_num at h2

/-- The Laurent polynomial `q - q⁻¹` with integer coefficients is not a zero divisor. -/
theorem isLeftRegular_T_sub_T_neg : IsLeftRegular (T 1 - T (-1) : LaurentPolynomial ℤ) :=
  (IsRegular.of_ne_zero T_sub_T_neg_ne_zero).left

/-- The value of the power `j` of the unit `q` of `ℤ[q, q⁻¹]` is the monomial `q ^ j`. -/
theorem val_unit_T_zpow (j : ℤ) :
    (((isUnit_T (1 : ℤ)).unit ^ j : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T j := by
  have hinv : (((isUnit_T (1 : ℤ)).unit⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      T (-1) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [IsUnit.unit_spec, ← T_add, add_neg_cancel, T_zero]
  induction j using Int.induction_on with
  | zero => rw [zpow_zero, Units.val_one, T_zero]
  | succ k ih => rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add]
  | pred k ih => rw [zpow_sub_one, Units.val_mul, ih, hinv, ← T_add, sub_eq_add_neg]

/-- A ring homomorphism carries a HOMFLY polynomial to a HOMFLY polynomial, with the images of
the parameters, when the image of `z` is not a zero divisor. -/
theorem IsHomflyPolynomial.map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {a : Rˣ}
    {z : R}
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R}
    (h : IsHomflyPolynomial a z P) (hz : IsLeftRegular (f z)) :
    IsHomflyPolynomial (Units.map (f : R →* S) a) (f z) (fun n K => f (P n K)) := by
  refine ⟨fun n K K' hK => congrArg f (h.1 n K K' hK), ?_, fun n m Kp Km K0 hK => ?_, hz⟩
  · show f (P 0 unknot.toSphere) = 1
    rw [h.2.1, map_one]
  · have h1 := congrArg f (h.2.2.1 n m Kp Km K0 hK)
    rw [map_sub, map_mul, map_mul, map_mul] at h1
    rw [← map_inv]
    exact h1

/-- For every integer `j` there is a HOMFLY polynomial with values in `ℤ[q, q⁻¹]` and the
parameters `q ^ j` and `q - q⁻¹`: a function `P` on the oriented links of the 3-sphere with at
least one component that takes the same value on equivalent links, is `1` on the unknot and
satisfies `q ^ j P(L₊) - q ^ (-j) P(L₋) = (q - q⁻¹) P(L₀)` for every skein triple. -/
theorem exists_isHomflyPolynomial_T_zpow (j : ℤ) :
    ∃ P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ →
        LaurentPolynomial ℤ,
      IsHomflyPolynomial ((isUnit_T (1 : ℤ)).unit ^ j) (T 1 - T (-1)) P := by
  have h := QuantumGroup.sub_inv_mul_qInt (R := LaurentPolynomial ℤ) (isUnit_T (1 : ℤ)).unit j
  have h1 := val_unit_T_zpow 1
  have h2 := val_unit_T_zpow (-1)
  rw [zpow_one] at h1
  rw [zpow_neg_one] at h2
  rw [h1, h2] at h
  obtain ⟨F, hF⟩ := LinkPoly.exists_isHomflyPT (R := LaurentPolynomial ℤ)
    ((isUnit_T (1 : ℤ)).unit ^ j) (T 1 - T (-1))
    (QuantumGroup.qInt (R := LaurentPolynomial ℤ) (isUnit_T (1 : ℤ)).unit j)
    (by rw [h, zpow_neg])
  obtain ⟨P, hP, -⟩ := exists_isHomflyPolynomial_of_isHomflyPT
    (IsRegular.of_ne_zero T_sub_T_neg_ne_zero).left hF
  exact ⟨P, hP⟩

/-- Let `σ` be a ring homomorphism from `ℤ[l, l⁻¹, m, m⁻¹]` to a field and `ι` a ring
homomorphism from a commutative ring `A` to the same field, and let `a` be a unit and `z` an
element of `A` with `σ(l⁻¹) = ι(a)` and `σ(m) = ι(z) ≠ 0`.  Then `σ` sends the HOMFLY polynomial
`P_L(l, m)` of a link `L` to the image under `ι` of the value at `L` of every HOMFLY polynomial
with values in `A` and the parameters `a` and `z`. -/
theorem map_polynomial_eq_of_isHomflyPolynomial {A K : Type*} [CommRing A] [Field K]
    (σ : LaurentPolynomial (LaurentPolynomial ℤ) →+* K) (ι : A →+* K) {a : Aˣ} {z : A}
    (hl : σ (C (T (-1))) = ι a) (hm : σ (T 1) = ι z) (hz : ι z ≠ 0)
    {Q : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → A}
    (hQ : IsHomflyPolynomial a z Q) {k : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ) :
    σ (polynomial L) = ι (Q k L) := by
  have h1 := polynomial_isHomflyPolynomial.map σ
    (IsRegular.of_ne_zero (hm ▸ hz)).left
  have ea : Units.map (σ : LaurentPolynomial (LaurentPolynomial ℤ) →* K) laurentV⁻¹ =
      Units.map (ι : A →* K) a :=
    Units.ext hl
  rw [ea, hm] at h1
  exact congrFun (congrFun (h1.ext (hQ.map ι (IsRegular.of_ne_zero hz).left)) k) L

end Homfly
