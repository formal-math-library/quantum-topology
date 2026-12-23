/-
The bounds at a root of unity divided by the factors of the parts.
-/
import Canon.Lemmas.LMOV.Assembly.Moebius

/-!
# Dividing by the factors of the parts

In the local ring at a root of unity where `q²` has order `o`, a factor `q⁻ᵇ - qᵇ` is a unit
unless `o` divides `b`, and then `e = qᵒ - q⁻ᵒ` times a unit.  So the bounds on cumulants by
powers of `e` give the regularity of their quotients by these factors.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Assembly.exists_unit_prod_powerDiff`: the product of the factors.
* `LMOV.Assembly.div_mem_rootRing_of_eq_pow_mul`: the quotient.
-/

noncomputable section

namespace LMOV.Assembly

open Homfly Finset Congruence

variable (N : ℕ) [NeZero N]

/-- The uniformiser in the field. -/
theorem coe_skeinE_rootQ (o : ℕ) :
    ((skeinE (rootQ N) o : rootRing N) : AQField) =
      (AQField.q : AQField) ^ o - (((AQField.q ^ o)⁻¹ : AQFieldˣ) : AQField) := by
  rw [skeinE, Subalgebra.coe_sub, ← map_rootQ N, ← map_pow, ← map_inv,
    ← Units.val_pow_eq_pow_val, ← map_pow]
  rfl

/-- The uniformiser is the image of `z`. -/
theorem coe_skeinE_rootQ_eq_adams {o : ℕ} (ho : 0 < o) :
    ((skeinE (rootQ N) o : rootRing N) : AQField) = AQField.adams o genusVariable := by
  rw [coe_skeinE_rootQ, genusVariable, map_sub, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
    map_inv₀, Units.val_pow_eq_pow_val, show AQField.adams o (AQField.q : AQField) =
      (AQField.q : AQField) ^ o from QuiverSeries.adams_var ho.ne' 1]

variable {N}

/-- A factor of a part. -/
theorem exists_unit_powerDiff {b : ℕ} (hb : 0 < b) :
    ∃ u : (rootRing N)ˣ, (((AQField.q ^ b)⁻¹ : AQFieldˣ) : AQField) - (AQField.q : AQField) ^ b =
      ((skeinE (rootQ N) (N / N.gcd 2) : rootRing N) : AQField) ^
        (if N / N.gcd 2 ∣ b then 1 else 0) * ((u : rootRing N) : AQField) := by
  set o := N / N.gcd 2 with ho
  set Q : rootRing N := ↑(rootQ N)
  have hQ : ∀ j : ℕ, ((((rootQ N) ^ j)⁻¹ : (rootRing N)ˣ) : rootRing N) * Q ^ j = 1 := fun j => by
    rw [← Units.val_pow_eq_pow_val, Units.inv_mul]
  have hb' : (((AQField.q ^ b)⁻¹ : AQFieldˣ) : AQField) - (AQField.q : AQField) ^ b =
      (((((rootQ N) ^ b)⁻¹ : (rootRing N)ˣ) : rootRing N) - Q ^ b : rootRing N) := by
    have h := coe_skeinE_rootQ N b
    rw [skeinE, Units.val_pow_eq_pow_val] at h
    rw [← neg_sub ((AQField.q : AQField) ^ b), ← h, ← Subalgebra.coe_neg, neg_sub]
  by_cases hdvd : o ∣ b
  · obtain ⟨m, rfl⟩ := hdvd
    have hm : 0 < m := Nat.pos_of_mul_pos_left hb
    have hζ := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
    have hu : IsUnit (∑ i ∈ range m, (Q ^ (2 * o)) ^ i) := by
      have h := (isUnit_aeval_rootQ_iff hζ
        (f := ∑ i ∈ range m, (Polynomial.X ^ (2 * o)) ^ i)).2 (by
          rw [map_sum]
          simp [(hζ.pow_eq_one_iff_dvd (2 * o)).2 ((dvd_two_mul_iff (NeZero.pos N)).2 dvd_rfl),
            hm.ne'])
      simpa [map_sum] using h
    refine ⟨-(((rootQ N) ^ (o * m))⁻¹ * (rootQ N) ^ o * hu.unit), ?_⟩
    rw [hb', if_pos (dvd_mul_right o m), pow_one, ← Subalgebra.coe_mul]
    congr 1
    rw [Units.val_neg, Units.val_mul, Units.val_mul, IsUnit.unit_spec, skeinE,
      Units.val_pow_eq_pow_val]
    have hg := geom_sum_mul (Q ^ (2 * o)) m
    rw [← pow_mul] at hg
    linear_combination (((((rootQ N) ^ (o * m))⁻¹ : (rootRing N)ˣ) : rootRing N)) * hg -
      ((((rootQ N) ^ (o * m))⁻¹ : (rootRing N)ˣ) : rootRing N) *
        (∑ i ∈ range m, (Q ^ (2 * o)) ^ i) * hQ o + Q ^ (o * m) * hQ (o * m)
  · have hu : IsUnit (Q ^ (2 * b) - 1) :=
      isUnit_rootQ_pow_sub_one fun h => hdvd ((dvd_two_mul_iff (NeZero.pos N)).1 h)
    refine ⟨-(((rootQ N) ^ b)⁻¹ * hu.unit), ?_⟩
    rw [hb', if_neg hdvd, pow_zero, one_mul]
    congr 1
    rw [Units.val_neg, Units.val_mul, IsUnit.unit_spec]
    linear_combination Q ^ b * hQ b

/-- **The product of the factors** is the uniformiser to the number of parts divisible by the
order, times a unit. -/
theorem exists_unit_prod_powerDiff {ι : Type*} (S : Finset ι) {b : ι → ℕ}
    (hb : ∀ c ∈ S, 0 < b c) :
    ∃ u : (rootRing N)ˣ,
      ∏ c ∈ S, ((((AQField.q ^ b c)⁻¹ : AQFieldˣ) : AQField) - (AQField.q : AQField) ^ b c) =
        ((skeinE (rootQ N) (N / N.gcd 2) : rootRing N) : AQField) ^
          (S.filter fun c => N / N.gcd 2 ∣ b c).card * ((u : rootRing N) : AQField) := by
  choose! u hu using fun c (hc : c ∈ S) => exists_unit_powerDiff (N := N) (hb c hc)
  refine ⟨∏ c ∈ S, u c, ?_⟩
  rw [prod_congr rfl hu, prod_mul_distrib, prod_pow_eq_pow_sum, card_filter, Units.coe_prod,
    ← Subalgebra.coe_val, map_prod]

/-- The uniformiser is not zero. -/
theorem coe_skeinE_rootQ_ne_zero {o : ℕ} (ho : 0 < o) :
    ((skeinE (rootQ N) o : rootRing N) : AQField) ≠ 0 := by
  rw [coe_skeinE_rootQ_eq_adams N ho, map_ne_zero, genusVariable, sub_ne_zero]
  intro h
  have h' : (AQField.q : AQField) ^ 2 = 1 := by
    rw [sq]
    nth_rewrite 2 [h]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : Polynomial.aeval (AQField.q : AQField) ((Polynomial.X : Polynomial ℚ) ^ 2) =
      Polynomial.aeval (AQField.q : AQField) (1 : Polynomial ℚ) := by simpa using h'
  simpa using congrArg Polynomial.natDegree (AQField.aeval_q_injective h2)

/-- **A multiple of the power of the uniformiser in the factors, divided by them, is regular.** -/
theorem div_mem_rootRing_of_eq_pow_mul {ι : Type*} (S : Finset ι) {b : ι → ℕ}
    (hb : ∀ c ∈ S, 0 < b c) {x : AQField}
    (h : ∃ y : rootRing N, x = ((skeinE (rootQ N) (N / N.gcd 2) ^
      (S.filter fun c => N / N.gcd 2 ∣ b c).card * y : rootRing N) : AQField)) :
    x / (∏ c ∈ S,
      ((((AQField.q ^ b c)⁻¹ : AQFieldˣ) : AQField) - (AQField.q : AQField) ^ b c)) ∈
        rootRing N := by
  obtain ⟨y, rfl⟩ := h
  obtain ⟨u, hu⟩ := exists_unit_prod_powerDiff (N := N) S hb
  have ho : 0 < N / N.gcd 2 :=
    Nat.div_pos (Nat.gcd_le_left _ (NeZero.pos N)) (Nat.gcd_pos_of_pos_left _ (NeZero.pos N))
  rw [hu, Subalgebra.coe_mul, Subalgebra.coe_pow,
    mul_div_mul_left _ _ (pow_ne_zero _ (coe_skeinE_rootQ_ne_zero ho))]
  convert (y * ((u⁻¹ : (rootRing N)ˣ) : rootRing N)).2 using 1
  have h1 : ((u : rootRing N) : AQField) * ((u⁻¹ : (rootRing N)ˣ) : rootRing N) = 1 := by
    rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
  rw [Subalgebra.coe_mul, div_eq_iff (left_ne_zero_of_mul_eq_one h1), mul_assoc]
  rw [mul_comm ((((u⁻¹ : (rootRing N)ˣ) : rootRing N)) : AQField), h1, mul_one]

end LMOV.Assembly
