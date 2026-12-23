/-
The surgery sum of a Seifert manifold does not depend on the representatives of the weights.
-/
import Canon.Lemmas.FurtherTheory.SeifertWalls
import Canon.Lemmas.FurtherTheory.SeifertWeightFunction

/-!
# The representatives of the weights in the surgery sum

The surgery sum adds the values of `f(β, x)` over the representatives in `[0, l P)^N` of the weights
modulo `l P`.  At the points `x = ∑ (w_m(ρ) - q_m δ) / p_m` of the Weyl group elements of the fibres
the function has the period `l P` in each coordinate, so other representatives give the same sum.

## Main results

* `FurtherTheory.seifertSurgerySum_eq_sum_representatives`
-/

noncomputable section

open Finset
open scoped Real

namespace FurtherTheory

open ChernSimons

variable {n N : ℕ}

/-- At the weights `f(β, x)` has the period `l P` in each coordinate, for suitable `x`. -/
theorem seifertWeightFunction_add_period (k : ℕ) (hl : k + N ≠ 0) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hp : ∀ m, p m ≠ 0) {x : Fin N → ℂ} {z : Fin N → ℤ}
    (hx : ∀ i, 2 * ((∏ m, p m : ℕ) : ℂ) * x i = 2 * z i +
      ((seifertH p q : ℂ) * ((k + N : ℕ) : ℂ) + ((N : ℂ) - 1) * n) * ((∏ m, p m : ℕ) : ℂ))
    (m α : Fin N → ℤ) :
    seifertWeightFunction k p q
        (fun i => (m i : ℂ) + ((k + N : ℕ) : ℂ) * ((∏ m, p m : ℕ) : ℂ) * α i) x =
      seifertWeightFunction k p q (fun i => (m i : ℂ)) x := by
  have hl' : ((k + N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have hP : ((∏ m, p m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun m _ => hp m)
  unfold seifertWeightFunction
  set l : ℂ := ((k + N : ℕ) : ℂ) with hldef
  set P : ℕ := ∏ m, p m
  have hden : ∀ i j, Complex.exp (π * Complex.I / l * (m i + l * P * α i - (m j + l * P * α j))) -
      Complex.exp (-(π * Complex.I / l * (m i + l * P * α i - (m j + l * P * α j)))) =
      Complex.exp (π * Complex.I * P * α i + π * Complex.I * P * α j) *
        (Complex.exp (π * Complex.I / l * (m i - m j)) -
          Complex.exp (-(π * Complex.I / l * (m i - m j)))) := fun i j => by
    rw [mul_sub (Complex.exp _), ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-(P * α j), ?_⟩
      field_simp
      push_cast
      ring
    · refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-(P * α i), ?_⟩
      field_simp
      push_cast
      ring
  have hprod : ∏ i : Fin N, ∏ j ∈ Ioi i,
      Complex.exp (π * Complex.I * P * α i + π * Complex.I * P * α j) ^ ((n : ℤ) - 2) =
        Complex.exp (((n : ℤ) - 2 : ℤ) *
          (((N : ℂ) - 1) * (π * Complex.I * P * ∑ i, (α i : ℂ)))) := by
    simp only [prod_zpow, ← Complex.exp_sum]
    rw [sum_pairs_add, ← mul_sum, Complex.exp_int_mul]
  simp only [hden, mul_zpow, prod_mul_distrib, hprod]
  rw [← Complex.exp_add, ← Complex.exp_add, ← div_div, ← Complex.exp_sub]
  congr 1
  obtain ⟨t, ht⟩ : Even (∑ i, α i ^ 2 - ∑ i, α i) := by
    rw [← sum_sub_distrib]
    exact Finset.even_sum _ fun i _ => by
      rw [sq, ← mul_sub_one]
      exact Int.even_mul_pred_self (α i)
  have htc : ∑ i, (α i : ℂ) ^ 2 = ∑ i, (α i : ℂ) + (t + t) := by
    exact_mod_cast eq_add_of_sub_eq' ht
  have h1 : ∑ i, (m i + l * P * α i) ^ 2 = ∑ i, (m i : ℂ) ^ 2 +
      2 * l * P * ∑ i, (m i : ℂ) * α i + l ^ 2 * P ^ 2 * ∑ i, (α i : ℂ) ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h2 : 2 * ∑ i, (m i + l * P * α i) * x i = 2 * ∑ i, m i * x i + 2 * l * ∑ i, (α i : ℂ) * z i +
      l * (((seifertH p q : ℂ) * l + ((N : ℂ) - 1) * n) * P) * ∑ i, (α i : ℂ) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by linear_combination l * α i * hx i
  refine Complex.exp_eq_exp_iff_exists_int.2
    ⟨-(seifertH p q * ∑ i, m i * α i) + ∑ i, α i * z i - seifertH p q * ((k + N : ℕ) * P * t) +
      ((N : ℤ) - 1) * P * ∑ i, α i, ?_⟩
  rw [h1, htc, show 2 * π * Complex.I / l * ∑ i, (m i + l * P * α i) * x i =
    π * Complex.I / l * (2 * ∑ i, (m i + l * P * α i) * x i) by ring, h2]
  push_cast
  rw [show ((k : ℂ) + N) = l by simp [l]]
  field_simp
  ring

/-- The points of the Weyl group elements of the fibres are among these `x`, for the `δ` with which
the weights are moved. -/
theorem exists_fibrePoint_eq (k : ℕ) (hN : 1 ≤ N) (p : Fin n → ℕ) (q : Fin n → ℤ)
    (hp : ∀ m, p m ≠ 0) (hcop : Pairwise fun i j => Nat.Coprime (p i) (p j))
    (hq : ∀ j, IsCoprime (q j) (p j : ℤ)) (w : Fin n → Equiv.Perm (Fin N)) :
    ∃ z : Fin N → ℤ, ∀ i, 2 * ((∏ m, p m : ℕ) : ℂ) *
        fibrePoint p q ((weightShift N k (seifertH p q * (∏ m, p m : ℕ)) : ℂ) / 2) w i = 2 * z i +
      ((seifertH p q : ℂ) * ((k + N : ℕ) : ℂ) + ((N : ℂ) - 1) * n) * ((∏ m, p m : ℕ) : ℂ) := by
  obtain ⟨e, he⟩ := even_period_parity N k hN p q hp hcop hq
  set d := weightShift N k (seifertH p q * (∏ m, p m : ℕ))
  set P : ℕ := ∏ m, p m with hP
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ℕ, ∀ m, P / p m = c m := ⟨_, fun _ => rfl⟩
  have hH : (seifertH p q : ℂ) = ∑ m, (q m : ℂ) * (c m : ℂ) := by
    rw [seifertH, Int.cast_sum]
    exact sum_congr rfl fun m _ => by rw [hc, Int.cast_mul, Int.cast_natCast]
  refine ⟨fun i => e - seifertH p q * (d + (k + N) * P) - ((N : ℤ) - 1) * n * P -
    ∑ m, c m * (w m i : ℕ), fun i => ?_⟩
  have h : 2 * (P : ℂ) * fibrePoint p q ((d : ℂ) / 2) w i = ((N : ℂ) - 1) * ∑ m, (c m : ℂ) -
      2 * ∑ m, (c m : ℂ) * ((w m i : ℕ) : ℂ) - seifertH p q * d := by
    rw [fibrePoint, hH, mul_sum, mul_sum, mul_sum, sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [← hc, Nat.cast_div (hP ▸ dvd_prod_of_mem p (mem_univ m)) (Nat.cast_ne_zero.2 (hp m))]
    ring
  have he := congrArg (Int.cast (R := ℂ)) he
  simp only [hc] at he
  push_cast [Nat.cast_sub hN] at he ⊢
  linear_combination h + he

open Classical in
/-- **The surgery sum does not depend on the representatives of the weights**, at the points `x` of
the Weyl group elements of the fibres. -/
theorem seifertSurgerySum_eq_sum_representatives (k : ℕ) (hN : 1 ≤ N) (p : Fin n → ℕ)
    (q : Fin n → ℤ) (hp : ∀ m, p m ≠ 0) (hcop : Pairwise fun i j => Nat.Coprime (p i) (p j))
    (hq : ∀ j, IsCoprime (q j) (p j : ℤ)) (w : Fin n → Equiv.Perm (Fin N))
    (r : (Fin N → Fin ((k + N) * ∏ j, p j)) → Fin N → ℤ)
    (hr : ∀ m i, (((k + N) * ∏ j, p j : ℕ) : ℤ) ∣ r m i - (m i : ℕ)) :
    seifertSurgerySum k p q
        (fibrePoint p q ((weightShift N k (seifertH p q * (∏ m, p m : ℕ)) : ℂ) / 2) w) =
      ∑ m with (fun i => (r m i : ℝ)) ∉ seifertWalls N (k + N),
        seifertWeightFunction k p q (fun i => (r m i : ℂ))
          (fibrePoint p q ((weightShift N k (seifertH p q * (∏ m, p m : ℕ)) : ℂ) / 2) w) := by
  obtain ⟨z, hz⟩ := exists_fibrePoint_eq k hN p q hp hcop hq w
  choose a ha using hr
  have hr : ∀ m i, r m i = (m i : ℕ) + (((k + N) * ∏ j, p j : ℕ) : ℤ) * a m i := fun m i =>
    eq_add_of_sub_eq' (ha m i)
  refine sum_congr (filter_congr fun m _ => not_congr ?_) fun m _ => ?_
  · have h := translate_mem_seifertWalls_iff (l := k + N) (by omega) (fun i => ((m i : ℕ) : ℤ)) 0
    have h' := translate_mem_seifertWalls_iff (l := k + N) (by omega) (r m) 0
    simp only [add_zero, Int.cast_natCast] at h h'
    rw [h, h']
    refine exists_congr fun i => exists_congr fun j => and_congr_right fun _ => ?_
    rw [hr, hr, add_sub_add_comm, ← mul_sub, Nat.cast_mul, mul_assoc]
    exact (dvd_add_left (dvd_mul_right _ _)).symm
  · have h := seifertWeightFunction_add_period k (by omega) p q hp hz
      (fun i => ((m i : ℕ) : ℤ)) (a m)
    simp only [hr]
    push_cast at h ⊢
    exact h.symm

end FurtherTheory

end
