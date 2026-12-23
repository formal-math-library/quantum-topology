/-
The curves running once along a solid torus, with a Chebyshev colour, on the empty skein.
-/
import Canon.Lemmas.Skein.MeridianRecursion
import Canon.Lemmas.Skein.TorusGenerators
import Canon.WRT.Bracket

/-!
# A Chebyshev colour on the curves of slope `(1, q)`

Let the skein algebra of the torus act on a module, and let `e` be a vector on which the curve of
slope `(0, 1)` acts as the scalar `-(A² + A⁻²)` and the curve of slope `(1, k)` as `(-A³)^(-k)`
times the curve `ℓ` of slope `(1, 0)`.  Then the curve of slope `(1, q)` coloured by the Chebyshev
polynomial `S_n` acts on `e` as `μ_n^(-q)` times `ℓ` with the same colour, where
`μ_n = (-1)ⁿ A^(n(n+2))` is the factor of a full twist on the colour `n`.

The product-to-sum formula gives first the action of the threaded element `(m, k)_T` on `e`: it is
`(-1)^k A^(-mk) (A^(-2k) S_m(ℓ) - A^(2k) S_{m-2}(ℓ))`.

## Main results

* `FurtherTheory.TwistEigenvalue.apply_torusThreaded`: the action of `(m, k)_T`.
* `FurtherTheory.TwistEigenvalue.apply_aeval_S_torusThreaded`: the twist on a coloured core.
-/

open Polynomial Skein

noncomputable section

namespace FurtherTheory.TwistEigenvalue

variable {R : Type*} [CommRing R] {A : Rˣ} {V : Type*} [AddCommGroup V] [Module R V]
  {φ : SkeinAlgebra Surface.torusOrientation R A →ₐ[R] Module.End R V} {e : V}

/-- The product-to-sum formula on a vector. -/
theorem apply_apply_torusThreaded (p q r s : ℤ) (v : V) :
    φ (torusThreaded R A (p, q)) (φ (torusThreaded R A (r, s)) v) =
      (A ^ (p * s - q * r) : Rˣ) • φ (torusThreaded R A (p + r, q + s)) v +
        (A ^ (-(p * s - q * r)) : Rˣ) • φ (torusThreaded R A (p - r, q - s)) v := by
  rw [← Module.End.mul_apply, ← map_mul, torusThreaded_mul_eq, map_add, map_smul, map_smul]
  rfl

/-- The threaded element `(0, k)_T` acts on `e` as the scalar `(-1)^k (A^(2k) + A^(-2k))`. -/
theorem apply_torusThreaded_zero
    (h0 : φ (torusThreaded R A (0, 1)) e = -((A ^ (2 : ℤ) : Rˣ) • e + (A ^ (-2 : ℤ) : Rˣ) • e))
    (k : ℤ) : φ (torusThreaded R A (0, k)) e =
      ((-1) ^ k * A ^ (2 * k) : Rˣ) • e + ((-1) ^ k * A ^ (-(2 * k)) : Rˣ) • e := by
  have hneg : ∀ (u : Rˣ) (v : V), (-u) • v = -(u • v) := fun u v => by
    simp [Units.smul_def]
  refine sub_eq_zero.1 (MeridianRecursion.eq_zero_of_rec (L := φ (torusThreaded R A (0, 1)))
    (d := fun k => φ (torusThreaded R A (0, k)) e -
      (((-1) ^ k * A ^ (2 * k) : Rˣ) • e + ((-1) ^ k * A ^ (-(2 * k)) : Rˣ) • e)) (fun m => ?_)
    ?_ ?_ k)
  · have hc : torusThreaded R A (0, 1 - m) = torusThreaded R A (0, m - 1) := by
      rw [← torusThreaded_neg R A (0, 1 - m)]
      simp
    have h := apply_apply_torusThreaded (φ := φ) 0 1 0 m e
    simp only [zero_mul, mul_zero, sub_zero, neg_zero, zpow_zero, one_smul, add_zero, hc,
      add_comm 1 m] at h
    simp only [map_sub, map_add, h]
    have hs : ∀ u : Rˣ, φ (torusThreaded R A (0, 1)) (u • e) = u • φ (torusThreaded R A (0, 1)) e :=
      fun u => map_smul _ (u : R) e
    rw [hs, hs, h0]
    simp only [smul_neg, smul_add, smul_smul]
    have e1 : (-1 : Rˣ) ^ (m + 1) = -(-1) ^ m := by rw [zpow_add_one, mul_neg_one]
    have e2 : (-1 : Rˣ) ^ (m - 1) = -(-1) ^ m := by
      rw [zpow_sub_one, inv_neg_one, mul_neg_one]
    have e3 : ∀ (i j : ℤ), ((-1) ^ m * A ^ i * A ^ j : Rˣ) = (-1) ^ m * A ^ (i + j) := fun i j => by
      rw [mul_assoc, zpow_add]
    simp only [e1, e2, e3, neg_mul, hneg]
    rw [show 2 * m + -2 = 2 * (m - 1) by ring, show -(2 * m) + 2 = -(2 * (m - 1)) by ring,
      show 2 * m + 2 = 2 * (m + 1) by ring, show -(2 * m) + -2 = -(2 * (m + 1)) by ring]
    abel
  · simp only [mul_zero, zpow_zero, neg_zero, mul_one, one_smul]
    rw [show torusThreaded R A (0, 0) = 2 from (torusThreaded_isThreadedFamily R A).1, map_ofNat,
      Module.End.ofNat_apply, two_smul, sub_self]
  · simp only [zpow_one, mul_one, neg_mul, one_mul, hneg, h0]
    abel

/-- The action of `(m, k)_T` on `e`. -/
theorem apply_torusThreaded
    (h0 : φ (torusThreaded R A (0, 1)) e = -((A ^ (2 : ℤ) : Rˣ) • e + (A ^ (-2 : ℤ) : Rˣ) • e))
    (h1 : ∀ k : ℤ, φ (torusThreaded R A (1, k)) e =
      ((-(A ^ 3)) ^ (-k) : Rˣ) • φ (torusThreaded R A (1, 0)) e) (m k : ℤ) :
    φ (torusThreaded R A (m, k)) e = ((-1) ^ k * A ^ (-(m * k)) : Rˣ) •
      ((A ^ (-(2 * k)) : Rˣ) • φ (aeval (torusThreaded R A (1, 0)) (Chebyshev.S R m)) e -
        (A ^ (2 * k) : Rˣ) • φ (aeval (torusThreaded R A (1, 0)) (Chebyshev.S R (m - 2))) e) := by
  set ℓ := torusThreaded R A (1, 0) with hℓ
  set u : ℤ → V := fun m => φ (aeval ℓ (Chebyshev.S R m)) e with hu
  have hs : ∀ (x : Rˣ) (y) (v : V), φ y (x • v) = x • φ y v := fun x y v => map_smul _ (x : R) v
  have hrec : ∀ n, φ ℓ (u n) = u (n + 1) + u (n - 1) := fun n => by
    simp only [hu]
    rw [Chebyshev.S_add_one R n, map_sub, map_mul, aeval_X, map_sub, map_mul,
      LinearMap.sub_apply, Module.End.mul_apply, sub_add_cancel]
  have key := MeridianRecursion.eq_zero_of_rec (L := φ ℓ)
    (d := fun m => ((-1) ^ k * A ^ (m * k) : Rˣ) • φ (torusThreaded R A (m, k)) e -
      ((A ^ (-(2 * k)) : Rˣ) • u m - (A ^ (2 * k) : Rˣ) • u (m - 2))) (fun m => ?_) ?_ ?_ m
  · have h := sub_eq_zero.1 key
    rw [← h, smul_smul, mul_mul_mul_comm, ← mul_zpow, neg_one_mul, neg_neg, one_zpow, one_mul,
      ← zpow_add, neg_add_cancel, zpow_zero, one_smul]
  · have hc : torusThreaded R A (1 - m, -k) = torusThreaded R A (m - 1, k) := by
      rw [← torusThreaded_neg R A (1 - m, -k)]
      simp
    have h := apply_apply_torusThreaded (φ := φ) 1 0 m k e
    simp only [zero_mul, one_mul, sub_zero, zero_add, zero_sub, hc, add_comm 1 m, ← hℓ] at h
    have e1 : ∀ i j : ℤ, ((-1) ^ k * A ^ i * A ^ j : Rˣ) = (-1) ^ k * A ^ (i + j) := fun i j => by
      rw [mul_assoc, zpow_add]
    simp only [map_sub, hs, h, hrec, smul_add, smul_smul, e1]
    rw [show m * k + k = (m + 1) * k by ring, show m * k + -k = (m - 1) * k by ring,
      show m - 2 + 1 = m + 1 - 2 by ring, show m - 2 - 1 = m - 1 - 2 by ring]
    abel
  · have hm : u (0 - 2) = -u 0 := by
      simp only [hu]
      rw [show (0 : ℤ) - 2 = -0 - 2 by norm_num, Chebyshev.S_neg_sub_two, map_neg, map_neg]
      rfl
    have h2 : u 0 = e := by
      simp only [hu]
      rw [Chebyshev.S_zero, map_one, map_one, Module.End.one_apply]
    rw [apply_torusThreaded_zero h0, hm, h2, zero_mul, zpow_zero, mul_one, smul_add, smul_smul,
      smul_smul, ← mul_assoc, ← mul_assoc, ← mul_zpow, neg_one_mul, neg_neg, one_zpow, one_mul,
      one_mul, smul_neg]
    abel
  · have hm : u (1 - 2) = 0 := by
      simp only [hu]
      rw [show (1 : ℤ) - 2 = -1 by norm_num, Chebyshev.S_neg_one, map_zero, map_zero]
      rfl
    have h2 : u 1 = φ ℓ e := by
      simp only [hu]
      rw [Chebyshev.S_one, aeval_X]
    rw [h1, hm, h2, smul_zero, sub_zero, smul_smul, sub_eq_zero]
    congr 1
    rw [← neg_one_mul (A ^ 3), mul_zpow, mul_mul_mul_comm, ← zpow_add, add_neg_cancel, zpow_zero,
      one_mul, ← zpow_natCast A 3, ← zpow_mul, ← zpow_add]
    congr 1
    push_cast
    ring

/-- **The twist on a coloured core.**  The curve of slope `(1, q)` with the Chebyshev colour `S_n`
acts on `e` as `μ_n^(-q)` times the curve of slope `(1, 0)` with this colour. -/
theorem apply_aeval_S_torusThreaded
    (h0 : φ (torusThreaded R A (0, 1)) e = -((A ^ (2 : ℤ) : Rˣ) • e + (A ^ (-2 : ℤ) : Rˣ) • e))
    (h1 : ∀ k : ℤ, φ (torusThreaded R A (1, k)) e =
      ((-(A ^ 3)) ^ (-k) : Rˣ) • φ (torusThreaded R A (1, 0)) e) (q : ℤ) (n : ℕ) :
    φ (aeval (torusThreaded R A (1, q)) (Chebyshev.S R n)) e =
      (WRT.twistFactor A n ^ (-q) : Rˣ) •
        φ (aeval (torusThreaded R A (1, 0)) (Chebyshev.S R n)) e := by
  set u : ℤ → V := fun m => φ (aeval (torusThreaded R A (1, 0)) (Chebyshev.S R m)) e with hu
  set w : ℤ → V := fun m => φ (aeval (torusThreaded R A (1, q)) (Chebyshev.S R m)) e with hw
  -- the polynomials `C_m = S_m - S_{m-2}`
  have hC : ∀ m : ℤ, w m = w (m - 2) + ((-1) ^ (m * q) * A ^ (-(m * (m * q))) : Rˣ) •
      ((A ^ (-(2 * (m * q))) : Rˣ) • u m - (A ^ (2 * (m * q)) : Rˣ) • u (m - 2)) := fun m => by
    have h := torusThreaded_zsmul R A (u := (1, q)) isCoprime_one_left m
    rw [← torusThreaded_of_isCoprime R A isCoprime_one_left,
      show (m • ((1 : ℤ), q) : ℤ × ℤ) = (m, m * q) by simp,
      show Chebyshev.C R m = Chebyshev.S R m - Chebyshev.S R (m - 2) by
        rw [Chebyshev.C_eq_S_sub_X_mul_S, Chebyshev.S_eq R m]; ring] at h
    rw [← apply_torusThreaded h0 h1 m (m * q), h, map_sub, map_sub, LinearMap.sub_apply,
      add_sub_cancel]
  have hμ : ∀ n : ℕ, (WRT.twistFactor A n ^ (-q) : Rˣ) =
      (-1) ^ (n * q) * A ^ (-(n * (n + 2) * q)) := fun n => by
    rw [WRT.twistFactor, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    congr 1
    · rw [mul_neg, zpow_neg, ← inv_zpow, inv_neg_one]
    · congr 1
      push_cast
      ring
  have h2 : ∀ k : ℤ, φ (aeval (torusThreaded R A (1, k)) (Chebyshev.S R 0)) e = e := fun k => by
    rw [Chebyshev.S_zero, map_one, map_one, Module.End.one_apply]
  induction n using Nat.twoStepInduction with
  | zero =>
    show w 0 = _ • u 0
    simp only [hu, hw, h2, hμ, Nat.cast_zero, zero_mul, neg_zero, zpow_zero, mul_one, one_smul]
  | one =>
    rw [Nat.cast_one, Chebyshev.S_one, aeval_X, aeval_X, h1, WRT.twistFactor]
    simp
  | more n ih _ =>
    show w ((n + 2 : ℕ) : ℤ) = _ • u ((n + 2 : ℕ) : ℤ)
    have e1 : (((n + 2 : ℕ) : ℤ)) - 2 = n := by push_cast; ring
    have ih' : w n = (WRT.twistFactor A n ^ (-q) : Rˣ) • u n := ih
    have e2 : (-1 : Rˣ) ^ (((n + 2 : ℕ) : ℤ) * q) = (-1) ^ ((n : ℤ) * q) := by
      rw [show ((n + 2 : ℕ) : ℤ) * q = n * q + 2 * q by push_cast; ring, zpow_add, zpow_mul _ 2 q]
      simp
    have e3 : ∀ i j : ℤ, ((-1) ^ ((n : ℤ) * q) * A ^ i * A ^ j : Rˣ) =
        (-1) ^ ((n : ℤ) * q) * A ^ (i + j) := fun i j => by rw [mul_assoc, zpow_add]
    rw [hC, e1, ih', hμ, hμ, smul_sub, smul_smul, smul_smul, e2, e3, e3,
      show -(((n + 2 : ℕ) : ℤ) * (((n + 2 : ℕ) : ℤ) * q)) + 2 * (((n + 2 : ℕ) : ℤ) * q) =
        -(n * (n + 2) * q) by push_cast; ring,
      show -(((n + 2 : ℕ) : ℤ) * (((n + 2 : ℕ) : ℤ) * q)) + -(2 * (((n + 2 : ℕ) : ℤ) * q)) =
        -(((n + 2 : ℕ) : ℤ) * (((n + 2 : ℕ) : ℤ) + 2) * q) by ring, add_sub_cancel]

end FurtherTheory.TwistEigenvalue
