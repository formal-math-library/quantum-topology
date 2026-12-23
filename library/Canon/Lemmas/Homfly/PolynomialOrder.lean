/-
The coefficients of the negative powers of `m` in the HOMFLY polynomial of a link.
-/
import Canon.Lemmas.Homfly.LinkInvariant
import Canon.Lemmas.Homfly.PolynomialValues
import Canon.Lemmas.Homfly.QuantumSpecialization
import Canon.Lemmas.Homfly.SmoothingCount
import Canon.Lemmas.LinkPoly.HomflyExistence
import Canon.Lemmas.SkeinInduction.KinkBall
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The negative powers of `m` in the HOMFLY polynomial

The coefficient of `m ^ (-j)` in the HOMFLY polynomial of a link, a Laurent polynomial in `l`, is
divisible by `(l⁻¹ - l) ^ j`.  The Laurent polynomials in `m` with this property for every
natural number `j` form a subring, which contains `l`, `l⁻¹`, `m` and `(l⁻¹ - l) m⁻¹`; a
function with the relations of the HOMFLY polynomial exists with values in every ring that has
such elements, and there is only one such function with values in `ℤ[l, l⁻¹, m, m⁻¹]`.

The HOMFLY polynomial of a link with `n + 1` components has no power of `m` below `m ^ (-n)`: the
polynomials of the trivial links are the powers of `(l⁻¹ - l) m⁻¹`, and in a skein triple the
smoothing has at most one component more than the other two links, so the skein relation
`l⁻¹ P(L₊) - l P(L₋) = m P(L₀)` carries the bound from two of the links to the third.

After the substitution `l = e ^ (-h)` the element `l⁻¹ - l` is a power series in `h` without
constant term, so the coefficient of `m ^ (-j)` becomes a power series divisible by `h ^ j`: its
coefficients of `h ^ k` with `k < j` vanish.

## Main results

* `Homfly.pow_dvd_coeff_polynomial`: `(l⁻¹ - l) ^ j` divides the coefficient of `m ^ (-j)`.
* `Homfly.coeff_polynomial_eq_zero_of_lt`: the coefficient of `m ^ j` vanishes for `j < -n`.
* `Homfly.sum_coeff_polynomial_eq_zero`: the coefficient of `h ^ k` of the coefficient of
  `m ^ l` at `l = e ^ (-h)`, written as a sum over the terms of the polynomial, vanishes when
  `k + l < 0`.
-/

open scoped Manifold

open LaurentPolynomial

namespace Homfly

/-- The Laurent polynomials in `m` whose coefficient of `m ^ (-j)` is divisible by
`(l⁻¹ - l) ^ j`, for every natural number `j`, form a subring of `ℤ[l, l⁻¹, m, m⁻¹]`. -/
private def divisibleSubring : Subring (LaurentPolynomial (LaurentPolynomial ℤ)) where
  carrier := {p | ∀ j : ℤ, (T (-1) - T 1 : LaurentPolynomial ℤ) ^ (-j).toNat ∣ p.coeff j}
  mul_mem' := by
    intro p q hp hq j
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    refine Finset.dvd_sum fun m₁ _ => Finset.dvd_sum fun m₂ _ => ?_
    beta_reduce
    split_ifs with h
    · have h1 : (-j).toNat ≤ (-m₁).toNat + (-m₂).toNat := by omega
      have h2 := mul_dvd_mul (hp m₁) (hq m₂)
      rw [← pow_add] at h2
      exact dvd_trans (pow_dvd_pow _ h1) h2
    · exact dvd_zero _
  one_mem' := by
    intro j
    rw [← map_one (C : LaurentPolynomial ℤ →+* _), C_apply]
    split_ifs with h
    · rw [h, neg_zero, Int.toNat_zero, pow_zero]
    · exact dvd_zero _
  add_mem' := by
    intro p q hp hq j
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact dvd_add (hp j) (hq j)
  zero_mem' := fun j => by
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    exact dvd_zero _
  neg_mem' := by
    intro p hp j
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
    exact (dvd_neg).2 (hp j)

/-- A constant, a Laurent polynomial in `l`, lies in the subring. -/
private theorem C_mem_divisibleSubring (r : LaurentPolynomial ℤ) : C r ∈ divisibleSubring := by
  intro j
  rw [C_apply]
  split_ifs with h
  · rw [h, neg_zero, Int.toNat_zero, pow_zero]
    exact one_dvd _
  · exact dvd_zero _

/-- The variable `m` lies in the subring. -/
private theorem T_one_mem_divisibleSubring :
    (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) ∈ divisibleSubring := by
  intro j
  rw [T_apply]
  split_ifs with h
  · rw [← h]
    exact one_dvd _
  · exact dvd_zero _

/-- The element `(l⁻¹ - l) m⁻¹` lies in the subring. -/
private theorem C_mul_T_mem_divisibleSubring :
    (C (T (-1) - T 1) * T (-1) : LaurentPolynomial (LaurentPolynomial ℤ)) ∈ divisibleSubring := by
  intro j
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · rw [← h]
    exact dvd_of_eq (pow_one _)
  · exact dvd_zero _

/-- **Divisibility of the coefficients of the negative powers of `m`.**  The coefficient of
`m ^ (-j)` in the HOMFLY polynomial of a link is divisible by `(l⁻¹ - l) ^ j`. -/
theorem pow_dvd_coeff_polynomial {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) (j : ℕ) :
    (T (-1) - T 1 : LaurentPolynomial ℤ) ^ j ∣ (polynomial L).coeff (-(j : ℤ)) := by
  let a : divisibleSubringˣ :=
    ⟨⟨C (T (-1)), C_mem_divisibleSubring _⟩, ⟨C (T 1), C_mem_divisibleSubring _⟩,
      Subtype.ext (by
        show (C (T (-1)) * C (T 1) : LaurentPolynomial (LaurentPolynomial ℤ)) = 1
        rw [← map_mul, ← T_add]; simp),
      Subtype.ext (by
        show (C (T 1) * C (T (-1)) : LaurentPolynomial (LaurentPolynomial ℤ)) = 1
        rw [← map_mul, ← T_add]; simp)⟩
  let z : divisibleSubring := ⟨T 1, T_one_mem_divisibleSubring⟩
  let δ : divisibleSubring := ⟨C (T (-1) - T 1) * T (-1), C_mul_T_mem_divisibleSubring⟩
  have hδ : z * δ = (a : divisibleSubring) - ((a⁻¹ : divisibleSubringˣ) : divisibleSubring) := by
    refine Subtype.ext ?_
    show (T 1 * (C (T (-1) - T 1) * T (-1)) : LaurentPolynomial (LaurentPolynomial ℤ)) =
      C (T (-1)) - C (T 1)
    rw [mul_left_comm, ← T_add, map_sub]
    simp
  obtain ⟨F, hF⟩ := LinkPoly.exists_isHomflyPT a z δ hδ
  obtain ⟨P, hP, -⟩ := exists_isHomflyPolynomial_of_isHomflyPT (fun x y h => Subtype.ext
    ((isUnit_T 1).isRegular.left (congrArg Subtype.val h))) hF
  have h2 := hP.map divisibleSubring.subtype (isUnit_T 1).isRegular.left
  have ea : Units.map (divisibleSubring.subtype : divisibleSubring →* _) a = laurentV⁻¹ :=
    Units.ext rfl
  rw [ea] at h2
  have h3 := congrFun (congrFun
    (polynomial_isHomflyPolynomial.ext h2) n) L
  have h4 := (P n L).2 (-(j : ℤ))
  rw [neg_neg, Int.toNat_natCast] at h4
  rw [h3]
  exact h4

/-- The coefficient of `m ^ j` in the product of the monomial `r m ^ i` and a Laurent
polynomial. -/
private theorem coeff_C_mul_T_mul (r : LaurentPolynomial ℤ) (i : ℤ)
    (p : LaurentPolynomial (LaurentPolynomial ℤ)) (j : ℤ) :
    (C r * T i * p).coeff j = r * p.coeff (j - i) := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_mul_apply, neg_add_eq_sub]

/-- The coefficient of `m ^ j` in the product of `m` and a Laurent polynomial. -/
private theorem coeff_T_one_mul (p : LaurentPolynomial (LaurentPolynomial ℤ)) (j : ℤ) :
    (T 1 * p).coeff j = p.coeff (j - 1) := by
  have h := coeff_C_mul_T_mul 1 1 p j
  rwa [map_one, one_mul, one_mul] at h

/-- The coefficient of `m ^ j` in the product of a constant and a Laurent polynomial. -/
private theorem coeff_C_mul (r : LaurentPolynomial ℤ)
    (p : LaurentPolynomial (LaurentPolynomial ℤ)) (j : ℤ) :
    (C r * p).coeff j = r * p.coeff j := by
  have h := coeff_C_mul_T_mul r 0 p j
  rwa [T_zero, mul_one, sub_zero] at h

/-- **The lowest power of `m`.**  The HOMFLY polynomial of a link with `n + 1` components has no
power `m ^ j` with `j < -n`; the HOMFLY polynomial of a knot has no negative power of `m`.  This
holds for the trivial links, whose polynomials are the powers of `(l⁻¹ - l) m⁻¹`, and the skein
relation carries it from two links of a skein triple to the third, since the smoothing has at
most one component more. -/
theorem coeff_polynomial_eq_zero_of_lt {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) {j : ℤ}
    (h : j < -(n : ℤ)) : (polynomial L).coeff j = 0 := by
  refine Knot.skein_induction_ball_toSphere
    (Q := fun n K => ∀ j : ℤ, j < -(n : ℤ) → (polynomial K).coeff j = 0) ?_ ?_ ?_ n L j h
  · intro n K K' hK
    show (∀ j : ℤ, j < -(n : ℤ) → (polynomial K).coeff j = 0) ↔
      ∀ j : ℤ, j < -(n : ℤ) → (polynomial K').coeff j = 0
    have e : polynomial K = polynomial K' :=
      polynomial_isHomflyPolynomial.1 n K K' hK.equivalent
    rw [e]
  · intro n
    induction n with
    | zero =>
      intro j hj
      rw [Knot.unlink_one_eq_unknot, polynomial_unknot,
        ← map_one (C : LaurentPolynomial ℤ →+* _), C_apply, if_neg]
      rw [Nat.cast_zero, neg_zero] at hj
      exact hj.ne
    | succ n ih =>
      intro j hj
      have e := polynomial_isHomflyPolynomial.unlink_succ n
      rw [inv_inv] at e
      have e1 : (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) *
          polynomial (Knot.unlink (n + 2)).toSphere =
            C (T (-1) - T 1) * polynomial (Knot.unlink (n + 1)).toSphere := by
        rw [map_sub]
        exact e
      have e2 := congrArg (fun p => p.coeff (j + 1)) e1
      simp only [coeff_T_one_mul, coeff_C_mul, add_sub_cancel_right] at e2
      rw [e2, ih (j + 1) (by push_cast at hj ⊢; omega), mul_zero]
  · intro n m Kp Km K0 hT h0
    have e := polynomial_isHomflyPolynomial.2.2.1 n m Kp Km K0 hT
    rw [inv_inv] at e
    have e1 : C (T (-1)) * polynomial Kp - C (T 1) * polynomial Km = T 1 * polynomial K0 := e
    have hc := hT.numComponents_smoothing
    have key : ∀ j : ℤ, j < -(n : ℤ) →
        T (-1) * (polynomial Kp).coeff j = T 1 * (polynomial Km).coeff j := by
      intro j hj
      have e2 := congrArg (fun p => p.coeff j) e1
      simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_T_one_mul, coeff_C_mul]
        at e2
      rw [h0 (j - 1) (by omega)] at e2
      exact sub_eq_zero.1 e2
    constructor
    · intro hp j hj
      have h1 := key j hj
      rw [hp j hj, mul_zero] at h1
      exact ((isUnit_T 1).mul_right_eq_zero).1 h1.symm
    · intro hm j hj
      have h1 := key j hj
      rw [hm j hj, mul_zero] at h1
      exact ((isUnit_T (-1)).mul_right_eq_zero).1 h1

/-- The power series `e ^ (-h)`, a unit of the ring of power series in `h` over `ℚ`, with
inverse `e ^ h`. -/
private noncomputable def expNeg : (PowerSeries ℚ)ˣ where
  val := PowerSeries.rescale (-1) (PowerSeries.exp ℚ)
  inv := PowerSeries.rescale 1 (PowerSeries.exp ℚ)
  val_inv := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, neg_add_cancel, PowerSeries.rescale_zero_apply,
      PowerSeries.constantCoeff_exp, map_one]
  inv_val := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, add_neg_cancel, PowerSeries.rescale_zero_apply,
      PowerSeries.constantCoeff_exp, map_one]

/-- The powers of `e ^ (-h)` are the power series `e ^ (-j h)`. -/
private theorem val_expNeg_zpow (j : ℤ) :
    ((expNeg ^ j : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) =
      PowerSeries.rescale (-(j : ℚ)) (PowerSeries.exp ℚ) := by
  induction j using Int.induction_on with
  | zero =>
    rw [zpow_zero, Units.val_one, Int.cast_zero, neg_zero, PowerSeries.rescale_zero_apply,
      PowerSeries.constantCoeff_exp, map_one]
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    show _ * PowerSeries.rescale (-1) (PowerSeries.exp ℚ) = _
    rw [PowerSeries.exp_mul_exp_eq_exp_add]
    congr 2
    push_cast
    ring
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    show _ * PowerSeries.rescale 1 (PowerSeries.exp ℚ) = _
    rw [PowerSeries.exp_mul_exp_eq_exp_add]
    congr 2
    push_cast
    ring

/-- The substitution `l = e ^ (-h)` in a Laurent polynomial in `l`. -/
private noncomputable def expSubst : LaurentPolynomial ℤ →+* PowerSeries ℚ :=
  eval₂ (Int.castRingHom (PowerSeries ℚ)) expNeg

/-- The coefficient of `h ^ k` after the substitution `l = e ^ (-h)` is the sum of the numbers
`c (-j) ^ k / k !` over the terms `c l ^ j`. -/
private theorem coeff_expSubst (p : LaurentPolynomial ℤ) (k : ℕ) :
    PowerSeries.coeff k (expSubst p) =
      p.coeff.sum fun j c => (c : ℚ) * ((-(j : ℚ)) ^ k / (k.factorial : ℚ)) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, sum_coeff_add]
  | C_mul_T j c =>
    rw [sum_coeff_C_mul_T, expSubst, eval₂_C_mul_T, val_expNeg_zpow,
      show Int.castRingHom (PowerSeries ℚ) c = PowerSeries.C (c : ℚ) from
        (map_intCast (PowerSeries.C (R := ℚ)) c).symm,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp [div_eq_mul_inv]

/-- After the substitution `l = e ^ (-h)` the element `l⁻¹ - l` has no constant term. -/
private theorem X_dvd_expSubst :
    (PowerSeries.X : PowerSeries ℚ) ∣ expSubst (T (-1) - T 1) := by
  rw [PowerSeries.X_dvd_iff, map_sub, expSubst, eval₂_T, eval₂_T, val_expNeg_zpow,
    val_expNeg_zpow, map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
    PowerSeries.coeff_rescale, pow_zero, pow_zero, sub_self]

/-- **The order in `h` of the coefficients of the negative powers of `m`.**  The coefficient of
`h ^ k` in the coefficient of `m ^ l` of the HOMFLY polynomial of a link at `l = e ^ (-h)`, the
sum of the numbers `c (-j) ^ k / k !` over the terms `c l ^ j m ^ l`, vanishes when `k + l` is
negative. -/
theorem sum_coeff_polynomial_eq_zero {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) {k : ℕ}
    {l : ℤ} (h : (k : ℤ) + l < 0) :
    (((polynomial L).coeff l).coeff.sum fun j c =>
      (c : ℚ) * ((-(j : ℚ)) ^ k / (k.factorial : ℚ))) = 0 := by
  have hl : l = -(((-l).toNat : ℕ) : ℤ) := by omega
  have h1 := map_dvd expSubst (pow_dvd_coeff_polynomial L (-l).toNat)
  rw [← hl, map_pow] at h1
  have h2 := dvd_trans (pow_dvd_pow_of_dvd X_dvd_expSubst (-l).toNat) h1
  rw [← coeff_expSubst]
  exact PowerSeries.X_pow_dvd_iff.1 h2 k (by omega)

end Homfly
