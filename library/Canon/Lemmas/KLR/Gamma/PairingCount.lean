import Mathlib.RingTheory.LaurentSeries
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The coefficients of `(1 - q²)⁻ᵐ ∑ q ^ (-f σ)` count monomials

The coefficient of `q ^ M` of the `m`-th power of the inverse of `1 - q²` in `ℤ((q))` is the
number of the exponent vectors `e` on `m` letters with `2 ∑ e = M`
(`LaurentSeries.coeff_inv_one_sub_sq_pow`). Hence the coefficient of `q ^ N` of the product of
this power with a finite sum of powers `q ^ (-f σ)` is the number of the pairs `(σ, e)` with
`2 ∑ e - f σ = N` (`LaurentSeries.coeff_pow_mul_sum_eq_natCard`): the shape of the graded
dimension of a space with a basis of monomials in `m` variables of degree two times elements of
degrees `-f σ`.
-/

open Finset

namespace LaurentSeries

/-- The power series `∑ₙ X ^ (2 n)` is the inverse of `1 - X²`. -/
theorem one_sub_X_sq_mul_mk_even :
    (1 - PowerSeries.X ^ 2) * PowerSeries.mk (fun n => if Even n then (1 : ℤ) else 0) = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mk, PowerSeries.coeff_one]
  rcases n with _ | _ | n
  · simp
  · simp
  · have h : n + 1 + 1 - 2 = n := rfl
    have h' : Even (n + 1 + 1) ↔ Even n := by
      rw [Nat.even_add_one, Nat.even_add_one, not_not]
    simp [h, h']

/-- The inverse of `1 - q²` in the Laurent series is the series `∑ₙ q ^ (2 n)`. -/
theorem eq_coe_mk_even_of_mul_eq_one {d : LaurentSeries ℤ}
    (hd : (1 - HahnSeries.single 2 1) * d = 1) :
    d = ((PowerSeries.mk fun n => if Even n then (1 : ℤ) else 0 : PowerSeries ℤ) :
      LaurentSeries ℤ) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℤ) one_sub_X_sq_mul_mk_even
  rw [map_mul, map_sub, map_one, map_pow, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow,
    one_pow] at h
  have h2 : (2 • (1 : ℤ)) = 2 := rfl
  rw [h2] at h
  calc d = d * ((1 - HahnSeries.single 2 1) * HahnSeries.ofPowerSeries ℤ ℤ
        (PowerSeries.mk fun n => if Even n then (1 : ℤ) else 0)) := by rw [h, mul_one]
    _ = (1 - HahnSeries.single 2 1) * d * HahnSeries.ofPowerSeries ℤ ℤ
        (PowerSeries.mk fun n => if Even n then (1 : ℤ) else 0) := by ring
    _ = _ := by rw [hd, one_mul]

/-- Doubling the exponents: the exponent vectors with `2 ∑ e = n` correspond to the vectors of
even numbers with sum `n`. -/
noncomputable def evenExponentEquiv {m : ℕ} (w : Fin m → ℤ) (hw : ∀ b, w b = 2) (n : ℕ) :
    {e : Fin m →₀ ℕ // ∑ b, (e b : ℤ) * w b = n} ≃
      {l : Fin m →₀ ℕ // l ∈ (finsuppAntidiag univ n).filter fun l => ∀ b, Even (l b)} where
  toFun e := ⟨Finsupp.mapRange (fun a => 2 * a) (mul_zero 2) e.1, by
    have h := e.2
    simp only [hw, ← Finset.sum_mul] at h
    rw [mem_filter, mem_finsuppAntidiag]
    refine ⟨⟨?_, subset_univ _⟩, fun b => ?_⟩
    · have h' : ((∑ b, e.1 b : ℕ) : ℤ) * 2 = n := by
        refine Eq.trans ?_ h
        push_cast
        rfl
      have h'' : ∑ b, Finsupp.mapRange (fun a => 2 * a) (mul_zero 2) e.1 b = 2 * ∑ b, e.1 b := by
        simp only [Finsupp.mapRange_apply, ← Finset.mul_sum]
      exact h''.trans (by omega)
    · rw [Finsupp.mapRange_apply]
      exact even_two_mul _⟩
  invFun l := ⟨Finsupp.mapRange (fun a => a / 2) (Nat.zero_div 2) l.1, by
    have h := l.2
    rw [mem_filter, mem_finsuppAntidiag] at h
    simp only [hw, Finsupp.mapRange_apply]
    have hn : ((∑ b, l.1 b : ℕ) : ℤ) = n := congrArg Nat.cast h.1.1
    rw [← hn]
    push_cast
    refine Finset.sum_congr rfl fun b _ => ?_
    obtain ⟨c, hc⟩ := h.2 b
    rw [hc]
    push_cast
    omega⟩
  left_inv e := by
    ext b
    simp
  right_inv l := by
    have h := l.2
    rw [mem_filter] at h
    ext b
    simp only [Finsupp.mapRange_apply]
    obtain ⟨c, hc⟩ := h.2 b
    omega

/-- No exponent vector has a negative degree. -/
theorem isEmpty_exponents_of_neg {m : ℕ} (w : Fin m → ℤ) (hw : ∀ b, w b = 2) {M : ℤ}
    (hM : M < 0) : IsEmpty {e : Fin m →₀ ℕ // ∑ b, (e b : ℤ) * w b = M} :=
  ⟨fun e => by
    have h := e.2
    simp only [hw] at h
    have h0 : 0 ≤ ∑ b, (e.1 b : ℤ) * 2 := Finset.sum_nonneg fun b _ => by positivity
    omega⟩

/-- The exponent vectors of a given degree are finite in number. -/
theorem finite_exponents {m : ℕ} (w : Fin m → ℤ) (hw : ∀ b, w b = 2) (M : ℤ) :
    Finite {e : Fin m →₀ ℕ // ∑ b, (e b : ℤ) * w b = M} := by
  rcases lt_or_ge M 0 with hM | hM
  · have hE := isEmpty_exponents_of_neg w hw hM
    infer_instance
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hM
    exact Finite.of_equiv _ (evenExponentEquiv w hw n).symm

/-- The coefficient of `q ^ M` of the `m`-th power of the inverse of `1 - q²` is the number of
the exponent vectors `e` on `m` letters with `2 ∑ e = M`. -/
theorem coeff_inv_one_sub_sq_pow {d : LaurentSeries ℤ}
    (hd : (1 - HahnSeries.single 2 1) * d = 1) {m : ℕ} (w : Fin m → ℤ) (hw : ∀ b, w b = 2)
    (M : ℤ) :
    (d ^ m).coeff M = (Nat.card {e : Fin m →₀ ℕ // ∑ b, (e b : ℤ) * w b = M} : ℤ) := by
  rw [eq_coe_mk_even_of_mul_eq_one hd, ← map_pow, PowerSeries.coeff_coe]
  split_ifs with hM
  · have hE := isEmpty_exponents_of_neg w hw hM
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hM)
    rw [Int.natAbs_natCast, Nat.card_congr (evenExponentEquiv w hw n), Nat.card_eq_fintype_card,
      Fintype.card_coe]
    have h1 : (PowerSeries.mk fun n => if Even n then (1 : ℤ) else 0) ^ m =
        ∏ _b : Fin m, PowerSeries.mk fun n => if Even n then (1 : ℤ) else 0 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, PowerSeries.coeff_prod, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [PowerSeries.coeff_mk]
    rw [Finset.prod_ite_zero]
    simp

/-- The powers of the unit `q` of the Laurent series. -/
theorem coe_zpow_eq_single {qL : (LaurentSeries ℤ)ˣ}
    (hq : (qL : LaurentSeries ℤ) = HahnSeries.single 1 1) (z : ℤ) :
    ((qL ^ z : (LaurentSeries ℤ)ˣ) : LaurentSeries ℤ) = HahnSeries.single z 1 := by
  have hinv : ((qL⁻¹ : (LaurentSeries ℤ)ˣ) : LaurentSeries ℤ) = HahnSeries.single (-1) 1 := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hq, HahnSeries.single_mul_single, add_neg_cancel, mul_one]
    rfl
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · rw [zpow_natCast, Units.val_pow_eq_pow_val, hq, HahnSeries.single_pow, one_pow, nsmul_one]
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, hinv, HahnSeries.single_pow,
      one_pow, nsmul_eq_mul, mul_neg_one]

/-- The coefficient of `q ^ N` of `(1 - q²)⁻ᵐ ∑ q ^ (-f σ)`, the sum over the `σ` with a
property `P`, is the number of the pairs of such a `σ` and an exponent vector `e` on `m` letters
with `2 ∑ e - f σ = N`. -/
theorem coeff_pow_mul_sum_eq_natCard {S : Type*} [Fintype S] {m : ℕ} (d : LaurentSeries ℤ)
    (hd : (1 - HahnSeries.single 2 1) * d = 1) (qL : (LaurentSeries ℤ)ˣ)
    (hq : (qL : LaurentSeries ℤ) = HahnSeries.single 1 1) (P : S → Prop) [DecidablePred P]
    (f : S → ℤ) (w : Fin m → ℤ) (hw : ∀ b, w b = 2) (N : ℤ) :
    (d ^ m * ∑ σ : S,
        if P σ then ((qL ^ (-f σ) : (LaurentSeries ℤ)ˣ) : LaurentSeries ℤ) else 0).coeff N =
      (Nat.card {p : S × (Fin m →₀ ℕ) // P p.1 ∧ ∑ b, (p.2 b : ℤ) * w b - f p.1 = N} : ℤ) := by
  have hL : (d ^ m * ∑ σ : S,
      if P σ then ((qL ^ (-f σ) : (LaurentSeries ℤ)ˣ) : LaurentSeries ℤ) else 0).coeff N =
      ∑ σ : S, if P σ then
        (Nat.card {e : Fin m →₀ ℕ // ∑ b, (e b : ℤ) * w b = N + f σ} : ℤ) else 0 := by
    rw [Finset.mul_sum, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with hσ
    · rw [coe_zpow_eq_single hq, ← coeff_inv_one_sub_sq_pow hd w hw]
      have h := HahnSeries.coeff_mul_single_add (r := (1 : ℤ)) (x := d ^ m) (a := N + f σ)
        (b := -f σ)
      rwa [add_neg_cancel_right, mul_one] at h
    · rw [mul_zero, HahnSeries.coeff_zero]
  have hfin := finite_exponents w hw
  let E : {p : S × (Fin m →₀ ℕ) // P p.1 ∧ ∑ b, (p.2 b : ℤ) * w b - f p.1 = N} ≃
      Σ σ : {σ // P σ}, {e : Fin m →₀ ℕ // ∑ b, (e b : ℤ) * w b = N + f σ.1} :=
    { toFun := fun p => ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2, by linarith [p.2.2]⟩⟩
      invFun := fun x => ⟨(x.1.1, x.2.1), x.1.2, by linarith [x.2.2]⟩
      left_inv := fun p => rfl
      right_inv := fun x => rfl }
  rw [hL, Nat.card_congr E, Nat.card_sigma, Nat.cast_sum, ← Finset.sum_filter]
  exact Finset.sum_subtype (univ.filter P) (fun σ => by simp) _

end LaurentSeries
