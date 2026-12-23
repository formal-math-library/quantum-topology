/-
Durfee's identities and the sums of the smallest Tait graphs.
-/
import Canon.Lemmas.ColoredJones.Tail.EulerProduct
import Canon.Lemmas.ColoredJones.Tail.NahmLimit
import Canon.Lemmas.ColoredJones.Tail.VertexSum
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Identities of `q`-series for small Nahm sums

All identities are read in the quotient by `q ^ M`, where the sums are finite.

## Main definitions

* `FurtherTheory.NahmSum.modX`: reading a series modulo `q ^ M`.
* `FurtherTheory.NahmSum.qInv`: the inverse of `(q; q)_n`.

## Main results

* `FurtherTheory.NahmSum.sum_durfee`: Durfee's rectangle identity
  `∑_x q ^ (x (x + m)) / ((q)_x (q)_{x + m}) = 1 / (q)_∞`.
* `FurtherTheory.NahmSum.sum_finiteDurfee`: its finite form.
* `FurtherTheory.NahmSum.sum_triangle`: the triple sum of the triangle is `1 / (q)_∞ ^ 2`.
-/

open Finset PowerSeries

namespace FurtherTheory

namespace NahmSum

/-- A series read modulo `q ^ M`. -/
noncomputable def modX (M : ℕ) :
    PowerSeries ℤ →+* PowerSeries ℤ ⧸ Ideal.span {(X : PowerSeries ℤ) ^ M} :=
  Ideal.Quotient.mk _

/-- The inverse of the symbol `(q; q)_n`. -/
noncomputable def qInv (n : ℕ) : PowerSeries ℤ :=
  invOfUnit (qPochhammerSelf (X : PowerSeries ℤ) n) 1

/-- Congruence modulo `q ^ M` is divisibility of the difference. -/
theorem modX_eq_iff {M : ℕ} {f g : PowerSeries ℤ} :
    modX M f = modX M g ↔ (X : PowerSeries ℤ) ^ M ∣ f - g := by
  rw [modX, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]

/-- Congruent series have the same coefficients below `M`. -/
theorem coeff_eq_of_modX_eq {M d : ℕ} {f g : PowerSeries ℤ} (h : modX M f = modX M g)
    (hd : d < M) : coeff d f = coeff d g := by
  have h1 := X_pow_dvd_iff.1 (modX_eq_iff.1 h) d hd
  rwa [map_sub, sub_eq_zero] at h1

/-- A multiple of a high power of `q` is zero. -/
theorem modX_X_pow_mul {M k : ℕ} (h : M ≤ k) (f : PowerSeries ℤ) : modX M (X ^ k * f) = 0 := by
  rw [← map_zero (modX M), modX_eq_iff, sub_zero]
  exact (pow_dvd_pow X h).mul_right f

/-- Series with the same coefficients below `M` are congruent. -/
theorem modX_eq_of_coeff_eq {M : ℕ} {f g : PowerSeries ℤ}
    (h : ∀ d < M, coeff d f = coeff d g) : modX M f = modX M g :=
  modX_eq_iff.2 (X_pow_dvd_iff.2 fun d hd => by rw [map_sub, h d hd, sub_self])

/-- The inverse of the empty symbol. -/
theorem qInv_zero : qInv 0 = 1 := invOfUnit_qPochhammerSelf_zero

/-- One factor cancels against the inverse. -/
theorem one_sub_mul_qInv (n : ℕ) : (1 - (X : PowerSeries ℤ) ^ (n + 1)) * qInv (n + 1) = qInv n :=
  one_sub_X_pow_mul_invOfUnit_qPochhammerSelf n

/-- The symbol times its inverse. -/
theorem qPochhammerSelf_mul_qInv (n : ℕ) : qPochhammerSelf (X : PowerSeries ℤ) n * qInv n = 1 :=
  Diagram.PD.qPochhammerSelf_X_mul_invOfUnit n

/-- `(q)_∞` times `1 / (q)_n` is `1` modulo `q ^ (n + 1)`. -/
theorem modX_qPochhammerInfty_mul_qInv {M n : ℕ} (h : M ≤ n + 1) :
    modX M (qPochhammerInfty X * qInv n) = 1 := by
  rw [← map_one (modX M), modX_eq_iff, ← qPochhammerSelf_mul_qInv n, ← sub_mul]
  exact ((pow_dvd_pow X h).trans (X_pow_dvd_qPochhammerInfty_sub n)).mul_right _

/-- The product from the factor `1 - q ^ (n + 1)` on is `(q)_∞ / (q)_n`. -/
theorem qPochhammerInfty_X_pow (n : ℕ) :
    qPochhammerInfty ((X : PowerSeries ℤ) ^ (n + 1)) = qPochhammerInfty X * qInv n := by
  have h : qPochhammerInfty ((X : PowerSeries ℤ) ^ (n + 1)) * qPochhammerSelf X n =
      qPochhammerInfty X := by
    ext d
    refine coeff_eq_of_modX_eq (M := d + 1) ?_ d.lt_succ_self
    have hp : modX (d + 1) (qPochhammerInfty ((X : PowerSeries ℤ) ^ (n + 1))) =
        modX (d + 1) (∏ i ∈ range (d + 1), (1 - X ^ (n + 1) * X ^ i)) :=
      modX_eq_of_coeff_eq fun j hj => coeff_qPochhammerInfty_eq_coeff_prod _ hj
    have hq : modX (d + 1) (qPochhammerInfty X) =
        modX (d + 1) (qPochhammerSelf X (n + (d + 1))) :=
      modX_eq_iff.2 ((pow_dvd_pow X (by omega)).trans (X_pow_dvd_qPochhammerInfty_sub _))
    rw [map_mul, hp, hq, ← map_mul]
    refine congrArg _ ?_
    induction d + 1 with
    | zero => simp
    | succ k ih =>
      rw [prod_range_succ, mul_right_comm, ih, ← add_assoc, qPochhammerSelf, qPochhammerSelf,
        prod_Icc_succ_top (Nat.le_add_left 1 (n + k)), ← pow_add, show n + 1 + k = n + k + 1 by
          omega]
  rw [← h, mul_assoc, qPochhammerSelf_mul_qInv, mul_one]

/-- **Durfee's rectangle identity.** -/
theorem sum_durfee {M N : ℕ} (hN : M < N) (m : ℕ) :
    modX M (qPochhammerInfty X * ∑ x ∈ range N, X ^ (x * (x + m)) * qInv x * qInv (x + m)) =
      1 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  set S : ℕ → PowerSeries ℤ := fun m =>
    ∑ x ∈ range (n + 1), X ^ (x * (x + m)) * qInv x * qInv (x + m)
  set D : ℕ → PowerSeries ℤ := fun m => S (m + 1) - S m
  -- the differences satisfy `D m ≡ -q ^ (m + 1) * D (m + 1)`
  have hstep : ∀ m, modX M (D m) = modX M (-(X ^ (m + 1) * D (m + 1))) := by
    intro m
    set E : ℕ → PowerSeries ℤ := fun x =>
      X ^ (x * (x + (m + 1))) * qInv x * qInv (x + (m + 1)) -
        X ^ (x * (x + m)) * qInv x * qInv (x + m)
    set B : ℕ → PowerSeries ℤ := fun y =>
      X ^ (y * (y + (m + 2))) * qInv y * qInv (y + (m + 2))
    have hterm : ∀ x, E x = X ^ (m + 1) * (X ^ (x * (x + (m + 1))) * qInv x *
        qInv (x + (m + 1))) -
          if x = 0 then 0 else X ^ (m + 1) * B (x - 1) := by
      intro x
      have h1 := one_sub_mul_qInv (x + m)
      rcases x with _ | y
      · simp only [E, zero_mul, pow_zero, one_mul, zero_add, if_true, sub_zero,
          qInv_zero] at h1 ⊢
        linear_combination h1
      · have h2 := one_sub_mul_qInv y
        simp only [E, B, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
        rw [show y + (m + 2) = y + 1 + (m + 1) by omega]
        have e1 : (y + 1) * (y + 1 + (m + 1)) = (y + 1) * (y + 1 + m) + (y + 1) := by ring
        have e2 : m + 1 + y * (y + 1 + (m + 1)) = (y + 1) * (y + 1 + m) := by ring
        have p1 := congrArg ((X : PowerSeries ℤ) ^ ·) e1
        have p2 := congrArg ((X : PowerSeries ℤ) ^ ·) e2
        simp only [pow_add] at p1 p2
        rw [show y + 1 + m + 1 = y + 1 + (m + 1) by omega,
          show (X : PowerSeries ℤ) ^ (y + 1 + (m + 1)) = X ^ (y + 1) * X ^ (m + 1) from
            pow_add _ _ _] at h1
        linear_combination ((X : PowerSeries ℤ) ^ ((y + 1) * (y + 1 + m)) * qInv (y + 1)) * h1 -
          ((X : PowerSeries ℤ) ^ ((y + 1) * (y + 1 + m)) * qInv (y + 1 + (m + 1))) * h2 +
          (qInv y * qInv (y + 1 + (m + 1))) * p2 +
          (qInv (y + 1) * qInv (y + 1 + (m + 1)) * (1 - (X : PowerSeries ℤ) ^ (m + 1))) * p1
    have hsum : D m = X ^ (m + 1) * S (m + 1) -
        X ^ (m + 1) * (S (m + 2) - B n) := by
      have hB : ∑ x ∈ range (n + 1), (if x = 0 then 0 else X ^ (m + 1) * B (x - 1)) =
          X ^ (m + 1) * (S (m + 2) - B n) := by
        rw [sum_range_succ', if_pos rfl, add_zero]
        simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, ← mul_sum, S]
        rw [sum_range_succ _ n, add_sub_cancel_right]
      show S (m + 1) - S m = _
      rw [← sum_sub_distrib, sum_congr rfl fun x _ => hterm x, sum_sub_distrib, hB, ← mul_sum]
    have hn : modX M (X ^ (m + 1) * B n) = 0 := by
      simp only [B]
      rw [← mul_assoc, ← mul_assoc, ← pow_add, mul_assoc]
      exact modX_X_pow_mul (by nlinarith) _
    rw [hsum, mul_sub, map_sub, map_sub, hn, sub_zero, ← map_sub]
    exact congrArg _ (by simp only [D]; ring)
  have hD : ∀ k m, (X : PowerSeries ℤ) ^ min M k ∣ D m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro m
      have h1 := (pow_dvd_pow X (min_le_left M (k + 1))).trans (modX_eq_iff.1 (hstep m))
      have h2 : (X : PowerSeries ℤ) ^ min M (k + 1) ∣ X ^ (m + 1) * D (m + 1) := by
        refine (pow_dvd_pow X (show min M (k + 1) ≤ m + 1 + min M k by omega)).trans ?_
        rw [pow_add]
        exact mul_dvd_mul_left _ (ih (m + 1))
      have h3 := h1.sub h2
      rwa [sub_neg_eq_add, add_sub_cancel_right] at h3
  have hSS : ∀ k, modX M (S (m + k)) = modX M (S m) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih, modX_eq_iff]
      have := hD M (m + k)
      rwa [min_self] at this
  show modX M (qPochhammerInfty X * S m) = 1
  rw [map_mul, ← hSS M, ← map_mul]
  simp only [S]
  rw [sum_range_succ', mul_add, map_add, mul_sum, map_sum,
    sum_eq_zero fun x _ => ?_, zero_add, zero_mul, pow_zero, one_mul, zero_add, qInv_zero, one_mul]
  · exact modX_qPochhammerInfty_mul_qInv (by omega)
  · rw [show qPochhammerInfty X * (X ^ ((x + 1) * (x + 1 + (m + M))) * qInv (x + 1) *
      qInv (x + 1 + (m + M))) = X ^ ((x + 1) * (x + 1 + (m + M))) * (qPochhammerInfty X *
        qInv (x + 1) * qInv (x + 1 + (m + M))) by ring]
    exact modX_X_pow_mul (by nlinarith) _

/-- **Durfee's identity, finite form.** -/
theorem sum_finiteDurfee (n : ℕ) : ∀ c : ℕ,
    ∑ d ∈ range (n + 1), X ^ (d * (d + c)) * qInv d * qInv (n - d) * qInv (c + d) =
      qInv n * qInv (n + c) := by
  induction n with
  | zero => intro c; simp [qInv_zero]
  | succ n ih =>
    intro c
    set T : ℕ → PowerSeries ℤ := fun d =>
      X ^ (d * (d + c)) * qInv d * qInv (n + 1 - d) * qInv (c + d)
    have hne : (1 - (X : PowerSeries ℤ) ^ (n + 1)) ≠ 0 := by
      intro h
      have := congrArg constantCoeff h
      simp at this
    refine mul_left_cancel₀ hne ?_
    have hsplit : ∀ d ∈ range (n + 1 + 1), (1 - (X : PowerSeries ℤ) ^ (n + 1)) * T d =
        (1 - X ^ (n + 1 - d)) * T d + X ^ (n + 1 - d) * (1 - X ^ d) * T d := by
      intro d hd
      have hd' := mem_range.1 hd
      have e : (X : PowerSeries ℤ) ^ (n + 1) = X ^ (n + 1 - d) * X ^ d := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [e]
      ring
    rw [mul_sum, sum_congr rfl hsplit, sum_add_distrib]
    have h1 : ∑ d ∈ range (n + 1 + 1), (1 - (X : PowerSeries ℤ) ^ (n + 1 - d)) * T d =
        qInv n * qInv (n + c) := by
      rw [sum_range_succ, Nat.sub_self, pow_zero, sub_self, zero_mul, add_zero, ← ih c]
      refine sum_congr rfl fun d hd => ?_
      have hd' := mem_range.1 hd
      have h := one_sub_mul_qInv (n - d)
      simp only [T, show n + 1 - d = n - d + 1 by omega]
      linear_combination (X : PowerSeries ℤ) ^ (d * (d + c)) * qInv d * qInv (c + d) * h
    have h2 : ∑ d ∈ range (n + 1 + 1), X ^ (n + 1 - d) * (1 - (X : PowerSeries ℤ) ^ d) * T d =
        X ^ (n + 1 + c) * (qInv n * qInv (n + (c + 1))) := by
      rw [sum_range_succ', pow_zero, sub_self, mul_zero, zero_mul, add_zero, ← ih (c + 1),
        mul_sum]
      refine sum_congr rfl fun d hd => ?_
      have hd' := mem_range.1 hd
      have h := one_sub_mul_qInv d
      simp only [T, Nat.add_sub_add_right, show c + 1 + d = c + (d + 1) by omega]
      have e : (X : PowerSeries ℤ) ^ (n + 1 + c) * X ^ (d * (d + (c + 1))) =
          X ^ (n - d) * X ^ ((d + 1) * (d + 1 + c)) := by
        rw [← pow_add, ← pow_add]
        congr 1
        obtain ⟨k, rfl⟩ : ∃ k, n = d + k := ⟨n - d, by omega⟩
        rw [Nat.add_sub_cancel_left]
        ring
      linear_combination (X : PowerSeries ℤ) ^ (n - d) * X ^ ((d + 1) * (d + 1 + c)) *
          qInv (n - d) * qInv (c + (d + 1)) * h -
        qInv d * qInv (n - d) * qInv (c + (d + 1)) * e
    rw [h1, h2, show n + (c + 1) = n + c + 1 by omega, show n + 1 + c = n + c + 1 by omega]
    have h3 := one_sub_mul_qInv (n + c)
    have h4 := one_sub_mul_qInv n
    linear_combination -qInv n * h3 - qInv (n + c + 1) * h4

/-- Euler's sum `∑_x z ^ x / (q)_x` at `z = q ^ (n + 1)`. -/
theorem sum_geometric_qInv {M N : ℕ} (hN : M < N) (n : ℕ) :
    modX M (qPochhammerInfty X * ∑ x ∈ range N, X ^ (x * (n + 1)) * qInv x) =
      modX M (qPochhammerSelf X n) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have h : modX M (qPochhammerInfty ((X : PowerSeries ℤ) ^ (n + 1)) *
      ∑ x ∈ range (k + 1), (X ^ (n + 1)) ^ x * qInv x) = modX M 1 := by
    refine modX_eq_of_coeff_eq fun d hd => ?_
    unfold qInv
    rw [coeff_qPochhammerInfty_mul_sum (by simp) (show d < k by omega), coeff_one]
  rw [qPochhammerInfty_X_pow] at h
  simp only [← pow_mul, mul_comm (n + 1)] at h
  have h' := congrArg (modX M (qPochhammerSelf X n) * ·) h
  simp only [← map_mul, mul_one] at h'
  rw [← h']
  refine congrArg _ ?_
  linear_combination (-(qPochhammerInfty X *
    ∑ x ∈ range (k + 1), X ^ (x * (n + 1)) * qInv x)) * qPochhammerSelf_mul_qInv n

/-- Euler's expansion `(q)_∞ / (q)_n = ∑_j (-1) ^ j * q ^ (j (j + 1) / 2 + j n) / (q)_j`. -/
theorem sum_alternating_qInv {M N : ℕ} (hN : M < N) (n : ℕ) :
    modX M (∑ j ∈ range N, (-1) ^ j * X ^ ((j + 1).choose 2 + j * n) * qInv j) =
      modX M (qPochhammerInfty X * qInv n) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  rw [← qPochhammerInfty_X_pow]
  refine modX_eq_of_coeff_eq fun d hd => ?_
  rw [coeff_qPochhammerInfty_eq_coeff_sum _ (show d < k by omega)]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  rw [← pow_mul, mul_assoc ((-1) ^ j) (X ^ j.choose 2), ← pow_add, Nat.choose_succ_succ',
    Nat.choose_one_right]
  congr 3
  ring

/-- The exponent `b c + d (3 d + 1) / 2 + d (b + c) + b + c` of the triangle. -/
def triangleExponent (b c d : ℕ) : ℕ :=
  b * c + (d + 1).choose 2 + d * d + d * (b + c) + b + c

/-- **The triangle**: the triple sum of the triangle is `1 / (q)_∞ ^ 2`. -/
theorem sum_triangle {M N : ℕ} (hN : M < N) :
    modX M (qPochhammerInfty X ^ 2 * ∑ b ∈ range N, ∑ c ∈ range N, ∑ d ∈ range N,
      (-1) ^ d * X ^ triangleExponent b c d *
        (qInv b * qInv c * qInv d * qInv (b + d) * qInv (c + d))) = 1 := by
  set Q := qPochhammerInfty (X : PowerSeries ℤ)
  -- sum over `b`
  have hb : ∀ c d, modX M (Q ^ 2 * ∑ b ∈ range N, X ^ (b * (c + d + 1)) * (qInv b * qInv (b + d))) =
      modX M (∑ j ∈ range N, (-1) ^ j * X ^ ((j + 1).choose 2 + j * d) * qInv j *
        qPochhammerSelf X (c + d + j)) := by
    intro c d
    calc modX M (Q ^ 2 * ∑ b ∈ range N, X ^ (b * (c + d + 1)) * (qInv b * qInv (b + d)))
        = ∑ b ∈ range N, modX M (Q * (X ^ (b * (c + d + 1)) * qInv b)) *
            modX M (Q * qInv (b + d)) := by
          rw [mul_sum, map_sum]
          refine sum_congr rfl fun b _ => ?_
          rw [← map_mul]
          exact congrArg _ (by ring)
      _ = ∑ b ∈ range N, modX M (∑ j ∈ range N, Q * (X ^ (b * (c + d + 1)) * qInv b) *
            ((-1) ^ j * X ^ ((j + 1).choose 2 + j * (b + d)) * qInv j)) := by
          refine sum_congr rfl fun b _ => ?_
          rw [← sum_alternating_qInv hN, ← map_mul, mul_sum]
      _ = ∑ j ∈ range N, modX M ((-1) ^ j * X ^ ((j + 1).choose 2 + j * d) * qInv j) *
            modX M (Q * ∑ b ∈ range N, X ^ (b * (c + d + j + 1)) * qInv b) := by
          simp only [← map_mul, ← map_sum]
          refine congrArg _ ?_
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          simp only [mul_sum]
          refine sum_congr rfl fun b _ => ?_
          rw [show b * (c + d + j + 1) = b * (c + d + 1) + j * b by ring, pow_add _ _ (j * b),
            show (j + 1).choose 2 + j * (b + d) = ((j + 1).choose 2 + j * d) + j * b by ring,
            pow_add _ _ (j * b)]
          ring
      _ = _ := by
          rw [map_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [sum_geometric_qInv hN, ← map_mul]
  -- the double sum over `d` and `j` by `d + j`
  set G : ℕ → ℕ → ℕ → PowerSeries ℤ := fun c d j =>
    (-1) ^ (d + j) * X ^ ((d + j + 1).choose 2 + d * (d + c) + c) *
      (qInv c * qInv d * qInv (c + d) * qInv j * qPochhammerSelf X (c + (d + j)))
  have htri : ∀ c, modX M (∑ d ∈ range N, ∑ j ∈ range N, G c d j) =
      modX M (∑ n ∈ range N, (-1) ^ n * X ^ ((n + 1).choose 2) * qInv n * (X ^ c * qInv c)) := by
    intro c
    have hbox : ∑ n ∈ range N, ∑ d ∈ range (n + 1), G c d (n - d) =
        ∑ p ∈ (range N ×ˢ range N).filter (fun p => p.1 + p.2 < N), G c p.1 p.2 := by
      rw [sum_sigma']
      exact sum_nbij' (fun p => (p.2, p.1 - p.2)) (fun p => ⟨p.1 + p.2, p.1⟩)
        (fun p hp => by simp only [mem_sigma, mem_range] at hp; simp; omega)
        (fun p hp => by simp only [mem_filter, mem_product, mem_range] at hp; simp; omega)
        (fun p hp => by
          simp only [mem_sigma, mem_range] at hp
          exact Sigma.ext (Nat.add_sub_cancel' (by omega)) (heq_of_eq rfl))
        (fun p _ => Prod.ext rfl (Nat.add_sub_cancel_left _ _)) fun _ _ => rfl
    have hn : ∀ n ∈ range N, (-1) ^ n * X ^ ((n + 1).choose 2) * qInv n * (X ^ c * qInv c) =
        ∑ d ∈ range (n + 1), G c d (n - d) := by
      intro n _
      calc (-1) ^ n * X ^ ((n + 1).choose 2) * qInv n * (X ^ c * qInv c)
          = (-1) ^ n * X ^ ((n + 1).choose 2) * (X ^ c * qInv c) *
              (qPochhammerSelf X (n + c) * (qInv n * qInv (n + c))) := by
            linear_combination (-((-1) ^ n * X ^ ((n + 1).choose 2) * qInv n * (X ^ c * qInv c))) *
              qPochhammerSelf_mul_qInv (n + c)
        _ = _ := by
            rw [← sum_finiteDurfee n c, mul_sum, mul_sum]
            refine sum_congr rfl fun d hd => ?_
            have hd' := mem_range.1 hd
            simp only [G, show d + (n - d) = n by omega]
            simp only [pow_add, add_comm c n]
            ring
    have hz : modX M (∑ p ∈ (range N ×ˢ range N).filter (fun p => ¬ p.1 + p.2 < N),
        G c p.1 p.2) = 0 := by
      rw [map_sum]
      refine sum_eq_zero fun p hp => ?_
      have hp' : N ≤ p.1 + p.2 := by have := (mem_filter.1 hp).2; omega
      simp only [G]
      rw [mul_comm ((-1 : PowerSeries ℤ) ^ _), mul_assoc]
      refine modX_X_pow_mul ?_ _
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
      omega
    rw [sum_congr rfl hn, hbox, ← sum_product', ← sum_filter_add_sum_filter_not
      (range N ×ˢ range N) (fun p => p.1 + p.2 < N), map_add, hz, add_zero]
  calc modX M (Q ^ 2 * ∑ b ∈ range N, ∑ c ∈ range N, ∑ d ∈ range N,
        (-1) ^ d * X ^ triangleExponent b c d *
          (qInv b * qInv c * qInv d * qInv (b + d) * qInv (c + d)))
      = ∑ c ∈ range N, ∑ d ∈ range N,
          modX M ((-1) ^ d * X ^ ((d + 1).choose 2 + d * d + d * c + c) *
            (qInv c * qInv d * qInv (c + d))) *
          modX M (Q ^ 2 * ∑ b ∈ range N, X ^ (b * (c + d + 1)) * (qInv b * qInv (b + d))) := by
        simp only [← map_mul, ← map_sum]
        refine congrArg _ ?_
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun c _ => ?_
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun d _ => ?_
        simp only [mul_sum]
        refine sum_congr rfl fun b _ => ?_
        rw [triangleExponent, show b * c + (d + 1).choose 2 + d * d + d * (b + c) + b + c =
          ((d + 1).choose 2 + d * d + d * c + c) + b * (c + d + 1) by ring, pow_add]
        ring
    _ = ∑ c ∈ range N, modX M (∑ d ∈ range N, ∑ j ∈ range N, G c d j) := by
        refine sum_congr rfl fun c _ => ?_
        rw [map_sum]
        refine sum_congr rfl fun d _ => ?_
        rw [hb, ← map_mul, mul_sum]
        refine congrArg _ (sum_congr rfl fun j _ => ?_)
        have e : (d + j + 1).choose 2 = (d + 1).choose 2 + (j + 1).choose 2 + j * d := by
          have h := Nat.add_choose_eq (d + 1) j 2
          simp [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ] at h
          rw [show d + j + 1 = d + 1 + j by ring, h, Nat.choose_succ_succ' j,
            Nat.choose_one_right]
          ring
        simp only [G, e, pow_add, show c + d + j = c + (d + j) by ring]
        ring
    _ = modX M ((∑ n ∈ range N, (-1) ^ n * X ^ ((n + 1).choose 2 + n * 0) * qInv n) *
          ∑ c ∈ range N, X ^ (c * (0 + 1)) * qInv c) := by
        simp only [htri, ← map_sum]
        refine congrArg _ ?_
        rw [sum_comm, sum_mul_sum]
        exact sum_congr rfl fun n _ => sum_congr rfl fun c _ => by simp
    _ = 1 := by
        rw [map_mul, sum_alternating_qInv hN, qInv_zero, mul_one, ← map_mul,
          sum_geometric_qInv hN]
        simp [qPochhammerSelf]

end NahmSum

end FurtherTheory
