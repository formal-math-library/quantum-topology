/-
From a longitude modulo the meridian to the divisibility by the denominator of `T₀`.
-/
import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Longitudes modulo a value of the meridian

Let the symmetric part of the quantum torus act on `N`, let `x` be the operator of the meridian and
`k = A + A⁻¹`.  On the quotient of `N` by the image of `x - k` the operators `(j, 1)_T` satisfy a
recursion of order two, so that one of them, applied after `A³ + A⁻³ - x`, decides all.  If it is a
multiple of the quotient map, it is the quotient map, and a combination of `x`, `(1, 1)_T` and
`(1, -1)_T` vanishes on the quotient.  An involution that changes the sign of `x` gives the same for
`x + k`, so the combination is divisible by `x² - k²`.

## Main results

* `DAHA.RankOne.exists_denominator_of_longitude`: **the divisibility**.
-/

open Skein

noncomputable section

namespace DAHA.RankOne

variable {A : ℂˣ} {N : Type*} [AddCommGroup N] [Module ℂ N]
  (ρ : QuantumTorus.symmetricSubalgebra A detForm →ₐ[ℂ] Module.End ℂ N)

/-- The product-to-sum formula for the operators of the torus. -/
theorem apply_threaded_apply (a b c d : ℤ) (v : N) :
    ρ (QuantumTorus.threaded A detForm (a, b)) (ρ (QuantumTorus.threaded A detForm (c, d)) v) =
      (A : ℂ) ^ (a * d - b * c) • ρ (QuantumTorus.threaded A detForm (a + c, b + d)) v +
        (A : ℂ) ^ (b * c - a * d) • ρ (QuantumTorus.threaded A detForm (a - c, b - d)) v := by
  have h : detForm (a, b) (c, d) = a * d - b * c := rfl
  rw [← Module.End.mul_apply, ← map_mul, QuantumTorus.threaded_mul_threaded, map_add, map_smul,
    map_smul, h, neg_sub]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Prod.mk_add_mk, Prod.mk_sub_mk,
    Units.val_zpow_eq_zpow_val]

/-- **A longitude modulo the meridian.** -/
theorem exists_meridian_of_longitude (hA : ∀ n : ℕ, 0 < n → (A : ℂ) ^ n ≠ 1) {m j : ℤ}
    (h : ∀ v : N, ∃ n : N,
      ρ (QuantumTorus.threaded A detForm (j, 1))
          (((A : ℂ) ^ 3 + ((A⁻¹ : ℂˣ) : ℂ) ^ 3) • v -
            ρ (QuantumTorus.threaded A detForm (1, 0)) v) -
        (((-A ^ 3 : ℂˣ) ^ m : ℂˣ) : ℂ) •
          ((A : ℂ) ^ 3 + ((A⁻¹ : ℂˣ) : ℂ) ^ 3 - A - ((A⁻¹ : ℂˣ) : ℂ)) • v =
      ρ (QuantumTorus.threaded A detForm (1, 0)) n - ((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) • n) (w : N) :
    ∃ n : N, (((A⁻¹ : ℂˣ) : ℂ) - A) • ρ (QuantumTorus.threaded A detForm (1, 0)) w +
        (A : ℂ) ^ 2 • ρ (QuantumTorus.threaded A detForm (1, 1)) w -
        ((A⁻¹ : ℂˣ) : ℂ) ^ 2 • ρ (QuantumTorus.threaded A detForm (1, -1)) w =
      ρ (QuantumTorus.threaded A detForm (1, 0)) n - ((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) • n := by
  have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
  have hA2 : (A : ℂ) ^ 2 - 1 ≠ 0 := sub_ne_zero.2 (hA 2 two_pos)
  have hA4 : (A : ℂ) ^ 4 - 1 ≠ 0 := sub_ne_zero.2 (hA 4 (by norm_num))
  rw [Units.val_inv_eq_inv_val] at h ⊢
  set a : ℂ := (A : ℂ) with ha
  set c : ℂ := (((-A ^ 3 : ℂˣ) ^ m : ℂˣ) : ℂ) with hc
  set x := ρ (QuantumTorus.threaded A detForm (1, 0)) with hx
  let S := LinearMap.range (x - (a + a⁻¹) • LinearMap.id)
  have hS {y : N} : S.mkQ y = 0 ↔ ∃ n, y = x n - (a + a⁻¹) • n := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    exact exists_congr fun n => eq_comm
  have hPx (y : N) : S.mkQ (x y) = (a + a⁻¹) • S.mkQ y := by
    rw [← map_smul, ← sub_eq_zero, ← map_sub]
    exact hS.2 ⟨y, rfl⟩
  rw [← hS]
  let L (i : ℤ) (v : N) := S.mkQ (ρ (QuantumTorus.threaded A detForm (i, 1)) v)
  -- the recursion of the longitudes
  have hneg (i k : ℤ) (v : N) : ρ (QuantumTorus.threaded A detForm (1 - i, -k)) v =
      ρ (QuantumTorus.threaded A detForm (i - 1, k)) v := by
    rw [← QuantumTorus.threaded_neg, Prod.neg_mk, neg_sub, neg_neg]
  have h1 (i : ℤ) (v : N) : (a + a⁻¹) • L i v = a • L (i + 1) v + a⁻¹ • L (i - 1) v := by
    rw [← hPx, hx, apply_threaded_apply, zero_sub, hneg, add_comm 1 i]
    simp [L, a]
  have h2 (i : ℤ) (v : N) : L i (x v) = a⁻¹ • L (i + 1) v + a • L (i - 1) v := by
    simp only [L, hx, apply_threaded_apply]
    simp [a]
  -- they are decided by one of them
  have hJ (i : ℤ) (v : N) : a ^ 2 • L (i + 1) v - L i v = ((a ^ 2 - 1) * c) • S.mkQ v := by
    have hj : a ^ 2 • L (j + 1) v - L j v = ((a ^ 2 - 1) * c) • S.mkQ v := by
      have e := hS.2 (h v)
      rw [map_sub, map_smul, map_smul, map_sub, map_sub, map_smul, map_smul] at e
      have e' : (a ^ 3 + a⁻¹ ^ 3) • L j v - L j (x v) -
        c • (a ^ 3 + a⁻¹ ^ 3 - a - a⁻¹) • S.mkQ v = 0 := e
      rw [h2] at e'
      have e1 := h1 j v
      linear_combination (norm := (match_scalars <;> field_simp <;> ring))
        (a ^ 3 / (a ^ 4 - 1)) • e' - (a ^ 5 / (a ^ 4 - 1)) • e1
    induction i using Int.inductionOn' (b := j) with
    | zero => exact hj
    | succ k _ ih =>
      have e := h1 (k + 1) v
      rw [add_sub_cancel_right] at e
      linear_combination (norm := (match_scalars <;> field_simp <;> ring)) ih - a • e
    | pred k _ ih =>
      have e := h1 k v
      rw [sub_add_cancel]
      linear_combination (norm := (match_scalars <;> field_simp <;> ring)) ih + a • e
  -- the factor is one on the quotient
  have hc1 (v : N) : c • S.mkQ v = S.mkQ v := by
    have hm := hPx (ρ (QuantumTorus.threaded A detForm (1, 2)) v)
    rw [hx, apply_threaded_apply, ← ha] at hm
    have h11 := apply_threaded_apply ρ 1 1 1 1 v
    have h10 := apply_threaded_apply ρ 1 1 0 1 v
    have h01 := apply_threaded_apply ρ 0 1 1 1 v
    have h00 := apply_threaded_apply ρ 0 1 0 1 v
    have e1 := hneg 2 0 v
    have e2 := hneg 1 2 v
    have e3 : ρ (QuantumTorus.threaded A detForm (0, 0)) v = (2 : ℂ) • v := by
      rw [← Prod.zero_eq_mk, QuantumTorus.threaded_zero, map_ofNat, two_smul, ← one_add_one_eq_two]
      rfl
    norm_num [-Submodule.mkQ_apply, ← ha] at hm h11 h10 h01 h00 e1 e2
    have e := hJ 0 (a ^ 2 • ρ (QuantumTorus.threaded A detForm (1, 1)) v -
      ρ (QuantumTorus.threaded A detForm (0, 1)) v)
    have e' := hJ 0 v
    simp only [L, zero_add, map_sub, map_smul] at e e'
    rw [h11, h10, h01, h00, e', e1, e3] at e
    simp only [map_add, map_smul, ← hx, hPx] at e
    rw [e2] at hm
    have hcc : (c ^ 2 - 1) • S.mkQ v = 0 := by
      linear_combination (norm := (match_scalars <;> field_simp <;> ring))
        -((a ^ 2 - 1) ^ 2)⁻¹ • e + (a ^ 2 / (a ^ 2 - 1) ^ 2) • hm
    obtain h0 | h0 := smul_eq_zero.1 hcc
    · suffices m = 0 by simp [hc, this]
      have hu : ((-A ^ 3) ^ m) ^ 2 = 1 := Units.ext (by simpa [← hc] using sub_eq_zero.1 h0)
      have h6 : A ^ (6 * m) = 1 := by
        rw [← hu, ← zpow_natCast, zpow_comm, zpow_natCast, neg_sq, ← pow_mul, zpow_mul]
        rfl
      by_contra hm
      refine hA (6 * m).natAbs (by omega) ?_
      rw [ha, ← Units.val_pow_eq_pow_val, pow_natAbs_eq_one.2 h6, Units.val_one]
    · rw [h0, smul_zero]
  have e0 := hJ 0 w
  have e1 := hJ (-1) w
  rw [mul_smul, hc1] at e0 e1
  have e2 : S.mkQ (ρ (QuantumTorus.threaded A detForm (1, -1)) w) = L (-1) w := by
    rw [← neg_neg ((1 : ℤ), (-1 : ℤ)), QuantumTorus.threaded_neg]; rfl
  rw [map_sub, map_add, map_smul, map_smul, map_smul, hPx, e2]
  change _ + a ^ 2 • L 1 w - _ = 0
  rw [zero_add] at e0
  rw [neg_add_cancel] at e1
  linear_combination (norm := (match_scalars <;> field_simp <;> ring)) e0 + a⁻¹ ^ 2 • e1

/-- **The divisibility by the denominator of `T₀`.** -/
theorem exists_denominator_of_longitude (hA : ∀ n : ℕ, 0 < n → (A : ℂ) ^ n ≠ 1) {m j : ℤ}
    (h : ∀ v : N, ∃ n : N,
      ρ (QuantumTorus.threaded A detForm (j, 1))
          (((A : ℂ) ^ 3 + ((A⁻¹ : ℂˣ) : ℂ) ^ 3) • v -
            ρ (QuantumTorus.threaded A detForm (1, 0)) v) -
        (((-A ^ 3 : ℂˣ) ^ m : ℂˣ) : ℂ) •
          ((A : ℂ) ^ 3 + ((A⁻¹ : ℂˣ) : ℂ) ^ 3 - A - ((A⁻¹ : ℂˣ) : ℂ)) • v =
      ρ (QuantumTorus.threaded A detForm (1, 0)) n - ((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ)) • n)
    {σ : N →ₗ[ℂ] N} (hσ : ∀ v, σ (σ v) = v)
    (hρ : ∀ (a b : ℤ) (v : N), σ (ρ (QuantumTorus.threaded A detForm (a, b)) v) =
      ((-1 : ℤˣ) ^ a : ℤˣ) • ρ (QuantumTorus.threaded A detForm (a, b)) (σ v))
    (w : N) :
    ∃ u : N, ((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 + 2) • u -
        ρ (QuantumTorus.threaded A detForm (1, 0))
          (ρ (QuantumTorus.threaded A detForm (1, 0)) u) =
      (((A⁻¹ : ℂˣ) : ℂ) - A) • ρ (QuantumTorus.threaded A detForm (1, 0)) w +
        (A : ℂ) ^ 2 • ρ (QuantumTorus.threaded A detForm (1, 1)) w -
        ((A⁻¹ : ℂˣ) : ℂ) ^ 2 • ρ (QuantumTorus.threaded A detForm (1, -1)) w := by
  have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
  have hA2 : (A : ℂ) ^ 2 + 1 ≠ 0 := fun h0 =>
    hA 4 (by norm_num) (by linear_combination ((A : ℂ) ^ 2 - 1) * h0)
  have hσ1 (b : ℤ) (v : N) : σ (ρ (QuantumTorus.threaded A detForm (1, b)) v) =
      -ρ (QuantumTorus.threaded A detForm (1, b)) (σ v) := by
    simp [hρ]
  obtain ⟨n, hn⟩ := exists_meridian_of_longitude ρ hA h w
  obtain ⟨n', hn'⟩ := exists_meridian_of_longitude ρ hA h (σ w)
  replace hn' := congrArg σ hn'
  simp only [map_sub, map_add, map_smul, hσ1, hσ] at hn'
  rw [Units.val_inv_eq_inv_val] at hn hn' ⊢
  set a : ℂ := (A : ℂ)
  set x := ρ (QuantumTorus.threaded A detForm (1, 0))
  have e : x n - (a + a⁻¹) • n = x (σ n') + (a + a⁻¹) • σ n' := by
    rw [← hn]
    linear_combination (norm := module) -hn'
  have e' := congrArg x e
  refine ⟨(2 * (a + a⁻¹))⁻¹ • (σ n' - n), ?_⟩
  rw [hn]
  simp only [map_sub, map_add, map_smul] at e' ⊢
  linear_combination (norm := (match_scalars <;> field_simp <;> ring))
    (2 * (a + a⁻¹))⁻¹ • e' - (2⁻¹ : ℂ) • e

end DAHA.RankOne
