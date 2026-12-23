/-
Values of series in the powers of a character of a torus.
-/
import Canon.Lemmas.FurtherNotions.TransferMatrix.TorusValue
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Series in the powers of a character

A series `∑_{n ≥ 0} c_n u^{ny}` with `(∑_n c_n X^n) B(X) = A(X)` for polynomials `A` and `B` expands
the rational function `A(u^y) / B(u^y)`, and has its value where `B(u^y) ≠ 0`.

## Main definitions

* `FurtherNotions.TransferMatrix.powers`: the series `∑_{n ≥ 0} c_n u^{ny}`.

## Main statements

* `FurtherNotions.TransferMatrix.isTorusValue_powers`: the value.
-/

open Polynomial QuantumGroup QuantumGroup.QuantumAffine

namespace FurtherNotions.TransferMatrix

variable {I : Type} [Fintype I]

omit [Fintype I] in
/-- The multiples of a non-zero exponent are distinct. -/
theorem nsmul_injective {y : I → ℤ} (hy : y ≠ 0) : Function.Injective fun n : ℕ => n • y :=
  fun m n h => Nat.cast_injective (R := ℤ)
    (smul_left_injective ℤ hy (by simpa only [natCast_zsmul] using h))

/-- The series `∑_{n ≥ 0} c_n u^{n y}`. -/
noncomputable def powers (y : I → ℤ) (c : ℕ → ℂ) : (I → ℤ) → ℂ :=
  Function.extend (fun n : ℕ => n • y) c 0

omit [Fintype I] in
/-- Its coefficients. -/
theorem powers_apply {y : I → ℤ} (hy : y ≠ 0) (c : ℕ → ℂ) :
    (∀ n : ℕ, powers y c (n • y) = c n) ∧ ∀ z, (∀ n : ℕ, z ≠ n • y) → powers y c z = 0 :=
  ⟨(nsmul_injective hy).extend_apply _ _, fun _ hz =>
    Function.extend_apply' _ _ _ fun ⟨n, hn⟩ => hz n hn.symm⟩

/-- The finite sum `P(u^y)`. -/
noncomputable def finitePowers (y : I → ℤ) (P : ℂ[X]) : (I → ℤ) →₀ ℂ :=
  P.sum fun n a => Finsupp.single (n • y) a

omit [Fintype I] in
/-- A sum over the terms. -/
theorem sum_finitePowers {M : Type*} [AddCommMonoid M] (y : I → ℤ) (P : ℂ[X])
    {f : (I → ℤ) → ℂ → M} (h0 : ∀ z, f z 0 = 0) (h1 : ∀ z a b, f z (a + b) = f z a + f z b) :
    (finitePowers y P).sum f = P.sum fun n a => f (n • y) a := by
  rw [finitePowers, Polynomial.sum, ← Finsupp.sum_finsetSum_index h0 h1]
  exact Finset.sum_congr rfl fun n _ => Finsupp.sum_single_index (h0 _)

omit [Fintype I] in
/-- The product of a series with a finite sum. -/
theorem sum_finitePowers_smul {y : I → ℤ} (hy : y ≠ 0) (c : ℕ → ℂ) (B : ℂ[X]) (z : I → ℤ) :
    ((finitePowers y B).sum fun z' b => b • powers y c (z - z')) =
      powers y (fun n => PowerSeries.coeff n (PowerSeries.mk c * (B : PowerSeries ℂ))) z := by
  obtain ⟨h1, h0⟩ := powers_apply hy c
  rw [sum_finitePowers y B (by simp) fun _ _ _ => add_smul _ _ _]
  by_cases hz : ∃ n : ℕ, z = n • y
  · obtain ⟨n, rfl⟩ := hz
    rw [(powers_apply hy _).1]
    induction B using Polynomial.induction_on' with
    | add p p' hp hp' =>
      rw [Polynomial.sum_add_index _ _ _ (by simp) fun _ _ _ => add_smul _ _ _, hp, hp',
        Polynomial.coe_add, mul_add, map_add]
    | monomial k a =>
      refine (Polynomial.sum_monomial_index a (fun k b => b • powers y c (n • y - k • y))
        (zero_smul _ _)).trans ?_
      rw [← C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C,
        Polynomial.coe_X, mul_left_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
        PowerSeries.coeff_mk, smul_eq_mul]
      congr 1
      split_ifs with hk
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [add_smul, add_sub_cancel_left, h1, Nat.add_sub_cancel_left]
      · refine h0 _ fun l hl => hk ?_
        rw [sub_eq_iff_eq_add, ← add_smul] at hl
        have := nsmul_injective hy hl
        omega
  · rw [(powers_apply hy _).2 z fun n hn => hz ⟨n, hn⟩]
    refine Finset.sum_eq_zero fun k _ => ?_
    dsimp only
    rw [h0 _ fun n hn => hz ⟨n + k, ?_⟩, smul_zero]
    rw [add_smul, ← hn, sub_add_cancel]

omit [Fintype I] in
/-- The coefficients of the finite sum. -/
theorem finitePowers_apply {y : I → ℤ} (hy : y ≠ 0) (P : ℂ[X]) (z : I → ℤ) :
    finitePowers y P z = powers y P.coeff z := by
  classical
  rw [finitePowers, Polynomial.sum, Finsupp.finsetSum_apply]
  by_cases hz : ∃ n : ℕ, z = n • y
  · obtain ⟨n, rfl⟩ := hz
    rw [(powers_apply hy _).1]
    have h (m : ℕ) : m • y = n • y ↔ m = n := (nsmul_injective hy).eq_iff
    simp only [Finsupp.single_apply, h, Finset.sum_ite_eq']
    exact ite_eq_left_iff.2 fun h1 => (Polynomial.notMem_support_iff.1 h1).symm
  · rw [(powers_apply hy _).2 z fun n hn => hz ⟨n, hn⟩]
    exact Finset.sum_eq_zero fun n _ => Finsupp.single_eq_of_ne fun h => hz ⟨n, h⟩

/-- The value of a finite sum. -/
theorem torusSum_finitePowers (y : I → ℤ) (P : ℂ[X]) (u : I → ℂˣ) :
    torusSum (finitePowers y P) u = P.eval ((∏ i, u i ^ y i : ℂˣ) : ℂ) := by
  rw [torusSum_coe, sum_finitePowers y P (fun _ => smul_zero _) fun _ => smul_add _, eval_eq_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [mul_comm, zpow_mul, Finset.prod_pow]

/-- **The value of the expansion of a rational function** of `u^y`. -/
theorem isTorusValue_powers {y : I → ℤ} (hy : y ≠ 0) {c : ℕ → ℂ} {A B : ℂ[X]}
    (h : PowerSeries.mk c * (B : PowerSeries ℂ) = A) {u : I → ℂˣ}
    (hB : B.eval ((∏ i, u i ^ y i : ℂˣ) : ℂ) ≠ 0) :
    IsTorusValue (powers y c) u (A.eval ((∏ i, u i ^ y i : ℂˣ) : ℂ) /
      B.eval ((∏ i, u i ^ y i : ℂˣ) : ℂ)) := by
  refine ⟨finitePowers y A, finitePowers y B, fun z => ?_, ?_, ?_⟩
  · simp only [sum_finitePowers_smul hy, h, Polynomial.coeff_coe, finitePowers_apply hy]
  · rwa [torusSum_finitePowers]
  · rw [torusSum_finitePowers, torusSum_finitePowers, smul_eq_mul, mul_div_cancel₀ _ hB]

end FurtherNotions.TransferMatrix
