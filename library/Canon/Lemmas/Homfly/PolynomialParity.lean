/-
The powers of `m` in the HOMFLY polynomial of a link have the parity of the number of components.
-/
import Canon.Lemmas.Homfly.LinkInvariant
import Canon.Lemmas.Homfly.PolynomialValues
import Canon.Lemmas.Homfly.SmoothingCount

/-!
# The parity of the powers of `m` in the HOMFLY polynomial

The substitution `m ↦ -m` carries the HOMFLY polynomial `P(L)` of a link with `n + 1` components
to `(-1) ^ n P(L)`: the function `(-1) ^ n P(L)(l, -m)` is `1` on the unknot and satisfies the
skein relation, since the smoothing `L₀` of a skein triple has one component more or one
component less than `L₊`, and there is only one such function.  Hence `P(L)` has no power
`m ^ l` with `l + n` odd; the HOMFLY polynomial of a knot has only even powers of `m`.

## Main results

* `Homfly.coeff_polynomial_eq_zero`: the coefficient of `m ^ l` in the HOMFLY polynomial of a link
  with `n + 1` components vanishes when `l + n` is odd.
-/

open scoped Manifold

open LaurentPolynomial

namespace Homfly

/-- The variable `m` of the ring `ℤ[l, l⁻¹, m, m⁻¹]`, as a unit. -/
private noncomputable def unitM : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ :=
  (isUnit_T (R := LaurentPolynomial ℤ) 1).unit

/-- The powers of the unit `m` are the monomials `m ^ j`. -/
private theorem val_unitM_zpow (j : ℤ) :
    ((unitM ^ j : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
      LaurentPolynomial (LaurentPolynomial ℤ)) = T j := by
  have hinv : ((unitM⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
      LaurentPolynomial (LaurentPolynomial ℤ)) = T (-1) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [unitM, IsUnit.unit_spec, ← T_add, add_neg_cancel, T_zero]
  induction j using Int.induction_on with
  | zero => rw [zpow_zero, Units.val_one, T_zero]
  | succ k ih => rw [zpow_add_one, Units.val_mul, ih, unitM, IsUnit.unit_spec, ← T_add]
  | pred k ih => rw [zpow_sub_one, Units.val_mul, ih, hinv, ← T_add, sub_eq_add_neg]

/-- An even power of `-m` is `m ^ j`. -/
private theorem val_neg_unitM_zpow_of_even {j : ℤ} (hj : Even j) :
    (((-unitM) ^ j : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
      LaurentPolynomial (LaurentPolynomial ℤ)) = T j :=
  (congrArg Units.val (hj.neg_zpow unitM)).trans (val_unitM_zpow j)

/-- An odd power of `-m` is `-m ^ j`. -/
private theorem val_neg_unitM_zpow_of_odd {j : ℤ} (hj : Odd j) :
    (((-unitM) ^ j : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
      LaurentPolynomial (LaurentPolynomial ℤ)) = -T j :=
  (congrArg Units.val (hj.neg_zpow unitM)).trans
    ((Units.val_neg _).trans (congrArg Neg.neg (val_unitM_zpow j)))

/-- The substitution `m ↦ -m` of the ring `ℤ[l, l⁻¹, m, m⁻¹]`. -/
private noncomputable def negM :
    LaurentPolynomial (LaurentPolynomial ℤ) →+* LaurentPolynomial (LaurentPolynomial ℤ) :=
  eval₂ C (-unitM)

/-- The substitution `m ↦ -m` fixes the Laurent polynomials in `l`. -/
private theorem negM_C (a : LaurentPolynomial ℤ) : negM (C a) = C a :=
  eval₂_C _ _ a

/-- The substitution `m ↦ -m` carries `m` to `-m`. -/
private theorem negM_T_one : negM (T 1) = -T 1 := by
  rw [negM, eval₂_T, val_neg_unitM_zpow_of_odd odd_one]

/-- The substitution `m ↦ -m` changes the sign of the coefficient of an odd power of `m`. -/
private theorem coeff_negM_of_odd (p : LaurentPolynomial (LaurentPolynomial ℤ)) {l : ℤ}
    (hl : Odd l) : (negM p).coeff l = -p.coeff l := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, neg_add]
  | C_mul_T j a =>
    rw [negM, eval₂_C_mul_T, coeff_C_mul_T]
    rcases Int.even_or_odd j with hj | hj
    · have hne : j ≠ l := fun h => (Int.not_even_iff_odd.2 hl) (h ▸ hj)
      rw [val_neg_unitM_zpow_of_even hj, coeff_C_mul_T, if_neg hne, neg_zero]
    · have e : C a * -T j = -(C a * T j) := by ring
      rw [val_neg_unitM_zpow_of_odd hj, e, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
        coeff_C_mul_T]

/-- The substitution `m ↦ -m` keeps the coefficient of an even power of `m`. -/
private theorem coeff_negM_of_even (p : LaurentPolynomial (LaurentPolynomial ℤ)) {l : ℤ}
    (hl : Even l) : (negM p).coeff l = p.coeff l := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | C_mul_T j a =>
    rw [negM, eval₂_C_mul_T, coeff_C_mul_T]
    rcases Int.even_or_odd j with hj | hj
    · rw [val_neg_unitM_zpow_of_even hj, coeff_C_mul_T]
    · have hne : j ≠ l := fun h => (Int.not_even_iff_odd.2 hj) (h ▸ hl)
      have e : C a * -T j = -(C a * T j) := by ring
      rw [val_neg_unitM_zpow_of_odd hj, e, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
        coeff_C_mul_T, if_neg hne, neg_zero]

/-- **The substitution `m ↦ -m` in the HOMFLY polynomial.**  The HOMFLY polynomial of a link with
`n + 1` components is `(-1) ^ n` times its image under `m ↦ -m`. -/
private theorem neg_one_pow_mul_negM_polynomial {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) :
    (-1) ^ n * negM (polynomial L) = polynomial L := by
  have hQ : IsHomflyPolynomial laurentV⁻¹ (T 1)
      (fun (n : ℕ)
        (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) =>
          (-1) ^ n * negM (polynomial L)) := by
    refine ⟨fun n K K' hK => ?_, ?_, fun n m Kp Km K0 hT => ?_,
      polynomial_isHomflyPolynomial.2.2.2⟩
    · exact congrArg (fun x => (-1) ^ n * negM x) (polynomial_isHomflyPolynomial.1 n K K' hK)
    · show (-1) ^ 0 * negM (polynomial Knot.unknot.toSphere) = 1
      rw [polynomial_unknot, map_one, pow_zero, one_mul]
    · have hs := congrArg negM (polynomial_isHomflyPolynomial.2.2.1 n m Kp Km K0 hT)
      have e1 : negM (((laurentV⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
          LaurentPolynomial (LaurentPolynomial ℤ))) = ((laurentV⁻¹ :
            (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
              LaurentPolynomial (LaurentPolynomial ℤ)) := negM_C _
      have e2 : negM ((((laurentV⁻¹)⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
          LaurentPolynomial (LaurentPolynomial ℤ))) = (((laurentV⁻¹)⁻¹ :
            (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
              LaurentPolynomial (LaurentPolynomial ℤ)) := negM_C _
      rw [map_sub, map_mul, map_mul, map_mul, e1, e2, negM_T_one] at hs
      have hpow : ((-1 : LaurentPolynomial (LaurentPolynomial ℤ))) ^ m = -(-1) ^ n := by
        rcases hT.numComponents_smoothing with h | h
        · have hm : m = n + 1 := by omega
          rw [hm, pow_succ]
          ring
        · have hn : n = m + 1 := by omega
          rw [hn, pow_succ]
          ring
      show _ * ((-1) ^ n * negM (polynomial Kp)) - _ * ((-1) ^ n * negM (polynomial Km)) =
        T 1 * ((-1) ^ m * negM (polynomial K0))
      rw [hpow]
      linear_combination (-1) ^ n * hs
  exact congrFun (congrFun (hQ.ext polynomial_isHomflyPolynomial) n) L

/-- **The parity of the powers of `m`.**  In the HOMFLY polynomial of a link with `n + 1`
components the coefficient of `m ^ l` vanishes when `l + n` is odd.  For a knot the polynomial
has only even powers of `m`. -/
theorem coeff_polynomial_eq_zero {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) {l : ℤ}
    (h : Odd (l + n)) : (polynomial L).coeff l = 0 := by
  have h1 := neg_one_pow_mul_negM_polynomial L
  have key : (polynomial L).coeff l = -(polynomial L).coeff l := by
    rcases Nat.even_or_odd n with hn | hn
    · have hl : Odd l := by
        rcases h with ⟨a, ha⟩
        rcases hn with ⟨b, hb⟩
        exact ⟨a - b, by omega⟩
      have e : (-1 : LaurentPolynomial (LaurentPolynomial ℤ)) ^ n = 1 := by
        obtain ⟨b, hb⟩ := hn
        rw [hb, ← two_mul, pow_mul]
        norm_num
      rw [e, one_mul] at h1
      have h2 := coeff_negM_of_odd (polynomial L) hl
      rw [h1] at h2
      exact h2
    · have hl : Even l := by
        rcases h with ⟨a, ha⟩
        rcases hn with ⟨b, hb⟩
        exact ⟨a - b, by omega⟩
      have e : (-1 : LaurentPolynomial (LaurentPolynomial ℤ)) ^ n * negM (polynomial L) =
          -negM (polynomial L) := by
        have e0 : (-1 : LaurentPolynomial (LaurentPolynomial ℤ)) ^ n = -1 := by
          obtain ⟨b, hb⟩ := hn
          rw [hb, pow_succ, pow_mul]
          norm_num
        rw [e0]
        ring
      rw [e] at h1
      have h2 := congrArg (fun p : LaurentPolynomial (LaurentPolynomial ℤ) => p.coeff l) h1
      simp only [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] at h2
      rw [coeff_negM_of_even _ hl] at h2
      exact h2.symm
  refine LaurentPolynomial.ext fun a => ?_
  have h3 := congrArg (fun q : LaurentPolynomial ℤ => q.coeff a) key
  simp only [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] at h3
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  omega

end Homfly
