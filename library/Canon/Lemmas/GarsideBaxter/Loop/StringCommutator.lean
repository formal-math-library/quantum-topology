/-
The commutator along two mirrored strings.
-/
import Canon.Lemmas.QuantumAffine.LoopExistence.RootTriples

/-!
# The commutator along two strings

Two sequences in an algebra, obtained by lowering from vectors killed by the raising operators of
two mirrored actions of one quantum `sl₂`, keep the commutator `[a_m, b_m] = L_m (K_m⁻¹ - K_m)`,
with an explicit recursion for the factors; these vanish nowhere inside a string.

## Main statements

* `GarsideBaxter.Loop.qInt_mul_succ_sub`: the recursion of the raising coefficients.
* `GarsideBaxter.Loop.commutator_string`: the commutators along the two strings.
-/

namespace GarsideBaxter.Loop

open QuantumGroup _root_.QuantumAffine

/-- The product `[m] [N + 1 - m]` grows by `[N - 2 m]` at each step. -/
theorem qInt_mul_succ_sub {v : ℂˣ} (hv : ¬ IsOfFinOrder v) (m N : ℤ) :
    qInt v m * qInt v (N + 1 - m) + qInt v (N - 2 * m) = qInt v (m + 1) * qInt v (N - m) := by
  have hδ : (v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ) ≠ 0 := by
    rw [Units.val_inv_eq_inv_val]; exact sub_inv_ne_zero_of_not_isOfFinOrder hv
  refine mul_left_cancel₀ (mul_ne_zero hδ hδ) ?_
  rw [mul_add, mul_mul_mul_comm, mul_mul_mul_comm _ _ (qInt v (m + 1)), sub_inv_mul_qInt,
    sub_inv_mul_qInt, sub_inv_mul_qInt, sub_inv_mul_qInt, mul_assoc _ _ (qInt v (N - 2 * m)),
    sub_inv_mul_qInt]
  simp only [Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, zpow_neg, zpow_add₀ v.ne_zero,
    zpow_sub₀ v.ne_zero, zpow_one, two_mul]
  have h1 := zpow_ne_zero m v.ne_zero
  have h2 := zpow_ne_zero N v.ne_zero
  have h3 := v.ne_zero
  field_simp
  ring

/-- The raising coefficient inside a string is not zero. -/
theorem qInt_mul_ne_zero {v : ℂˣ} (hv : ¬ IsOfFinOrder v) {m : ℕ} {N : ℤ} (h : (m : ℤ) < N) :
    qInt v ((m : ℤ) + 1) * qInt v (N - m) ≠ 0 :=
  mul_ne_zero (qInt_ne_zero hv (by omega)) (qInt_ne_zero hv (by omega))

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- **The commutators along two strings.** The vectors `a_{m+1} = f a_m - w_m a_m f` and
`b_{m+1} = e b_m - w_m b_m e`, raised with coefficients `c_m`, keep the commutator
`[a_m, b_m] = L_m (K_m⁻¹ - K_m)`. -/
theorem commutator_string {e f k ki : A} {a b K Ki : ℕ → A} {w : ℕ → ℂˣ} {c L : ℕ → ℂ} {δ : ℂ}
    (hδ : δ ≠ 0) (hc0 : c 0 = 0)
    (hc : ∀ m, δ * c (m + 1) = δ * c m + (((w m)⁻¹ : ℂˣ) : ℂ) - w m)
    (hL : ∀ m, L (m + 1) = -(w m : ℂ) * c (m + 1) * L m)
    (h0 : a 0 * b 0 - b 0 * a 0 = L 0 • (Ki 0 - K 0))
    (hfb0 : f * b 0 - b 0 * f = 0)
    (ha : ∀ m, a (m + 1) = f * a m - (w m : ℂ) • (a m * f))
    (hb : ∀ m, b (m + 1) = e * b m - (w m : ℂ) • (b m * e))
    (hea : ∀ m, e * a (m + 1) - a (m + 1) * e = c (m + 1) • (a m * k))
    (hfb : ∀ m, f * b (m + 1) - b (m + 1) * f = c (m + 1) • (b m * ki))
    (hka : ∀ m, ki * a m = (w m : ℂ) • (a m * ki))
    (hkb : ∀ m, k * b m = (w m : ℂ) • (b m * k))
    (hKf : ∀ m, K m * f = (((w m)⁻¹ : ℂˣ) : ℂ) • (f * K m))
    (hKif : ∀ m, Ki m * f = (w m : ℂ) • (f * Ki m))
    (hKie : ∀ m, Ki m * e = (((w m)⁻¹ : ℂˣ) : ℂ) • (e * Ki m))
    (hKk : ∀ m, K m * k = k * K m) (hKik : ∀ m, Ki m * k = k * Ki m)
    (hKiki : ∀ m, Ki m * ki = Ki (m + 1))
    (hKs : ∀ m, k * K m = K (m + 1)) (hKis : ∀ m, ki * Ki m = Ki (m + 1))
    (hef : e * f - f * e = δ⁻¹ • (k - ki)) (m : ℕ) :
    a m * b m - b m * a m = L m • (Ki m - K m) := by
  suffices main : ∀ m, a m * b m - b m * a m = L m • (Ki m - K m) ∧
      a (m + 1) * b m - b m * a (m + 1) =
        (δ * ((w m : ℂ) * c (m + 1) * L m)) • (f * Ki m) from (main m).1
  intro m
  induction m with
  | zero =>
    refine ⟨h0, ?_⟩
    rw [ha 0, commutator_lower_step (bp := 0) (c := 0) (y := 0) h0 (by simpa using hfb0) (hka 0)
      (hKif 0) (hKf 0) (Units.mul_inv _) (by simp)]
    congr 1
    have e := hc 0
    rw [hc0, mul_zero, zero_add] at e
    linear_combination (-(w 0 : ℂ) * L 0) * e - L 0 * (w 0).mul_inv
  | succ m ih =>
    have hP : a (m + 1) * b (m + 1) - b (m + 1) * a (m + 1) =
        L (m + 1) • (Ki (m + 1) - K (m + 1)) := by
      rw [hb m, commutator_raise_step (δi := δ⁻¹) ih.1 ih.2 (hea m) (hkb m) (hKie m)
        (Units.mul_inv _) hef (hKk m) (hKik m) (inv_mul_cancel_left₀ hδ _), hKis, hKs, hL]
      congr 1
      ring
    refine ⟨hP, ?_⟩
    rw [ha (m + 1), commutator_lower_step (bp := b m) (c := c (m + 1))
      (y := δ * ((w m : ℂ) * c (m + 1) * L m)) hP (hfb m) (hka _) (hKif _) (hKf _)
      (Units.mul_inv _) (by rw [ih.2, smul_mul_assoc, mul_assoc f, hKiki])]
    congr 1
    have e := hc (m + 1)
    have hL' := hL m
    linear_combination (-(w (m + 1) : ℂ) * L (m + 1)) * e - L (m + 1) * (w (m + 1)).mul_inv -
      (δ * (w (m + 1) : ℂ) * c (m + 1)) * hL'

end GarsideBaxter.Loop
