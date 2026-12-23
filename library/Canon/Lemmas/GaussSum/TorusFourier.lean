import Canon.Lemmas.GaussSum.TorusSum

/-!
# The finite Fourier transform of the torus sums

The sums `torusZero p q N` and `torusSum p q N` run over the integers `n = p q j ∓ p + q`,
`j = -(N - 1), -(N - 3), …, N - 1`, which are the integers of the window `-L/2 < n ≤ L/2`,
`L = 2 p q N`, in two residue classes modulo `2 p q`.  Detecting a residue class by the characters
of `ℤ / 2 p q` and completing the square in the Gaussian phase turns both sums into sums over the
frequencies `0 < m < p q` with the weights `GaussSum.torusDual p q N m`.

## Main definitions

* `GaussSum.windowMoment K N m`: the second moment `∑ n² g(n - m N)` of the shifted Gaussian
  phase of length `L = 2 K N` over the window `-L/2 < n ≤ L/2`.

## Main results

* `GaussSum.sum_range_residue`: finite Fourier inversion on `ℤ / M`.
* `GaussSum.sum_weight_mul_chirp`: the Fourier transform of a weighted sum of Gaussian phases
  over a residue class of the window.
* `GaussSum.windowMoment_eq`: the second moment of the shifted phases in terms of the Gauss sum
  and the boundary sum.
* `GaussSum.torusZero_eq`: `torusZero p q N = Γ / (2 p q) · ∑ D(m)` with the Gauss sum
  `Γ = chirpSum (2 p q N)` and the dual weights `D(m) = torusDual p q N m`.
* `GaussSum.torusSum_eq`: if `∑ D(m) = 0` then
  `torusSum p q N = N² Γ / (2 p q) · ∑ m² D(m) - 2 N exp (-π i p q N / 2) · ∑ D(m) V(m)` with
  the boundary sums `V(m) = boundarySum m (2 p q) N`.
-/

open Finset

noncomputable section

namespace GaussSum

/-- `exp (π i n) = (-1)^n` for a natural number `n`. -/
theorem exp_pi_mul_I_mul_nat (n : ℕ) :
    Complex.exp (Real.pi * Complex.I * n) = (-1) ^ n := by
  rw [mul_comm, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

/-! ### Windows of consecutive integers -/

section Window

variable {A : Type*} [AddCommGroup A]

/-- Moving a window of `L` consecutive integers one step up adds the value at the new end and
removes the value at the old one. -/
theorem sum_range_int_add_one (f : ℤ → A) (L : ℕ) (a : ℤ) :
    ∑ k ∈ range L, f (a + 1 + k) = ∑ k ∈ range L, f (a + k) + f (a + L) - f a := by
  have h1 := sum_range_succ (fun k : ℕ => f (a + k)) L
  have h2 := sum_range_succ' (fun k : ℕ => f (a + k)) L
  have h3 : ∑ k ∈ range L, f (a + ((k + 1 : ℕ) : ℤ)) = ∑ k ∈ range L, f (a + 1 + k) :=
    sum_congr rfl fun k _ => by
      congr 1
      push_cast
      ring
  rw [h1, h3, Nat.cast_zero, add_zero] at h2
  rw [h2]
  abel

/-- Moving a window of `L` consecutive integers `d` steps down: the sum changes by the values
at the `d` integers below the window minus the values at their translates by `L`. -/
theorem sum_range_int_sub (f : ℤ → A) (L : ℕ) (a : ℤ) (d : ℕ) :
    ∑ k ∈ range L, f (a + k - d) =
      ∑ k ∈ range L, f (a + k) + ∑ u ∈ range d, (f (a - 1 - u) - f (a - 1 - u + L)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := sum_range_int_add_one f L (a - (d + 1))
    have h1 : ∑ k ∈ range L, f (a - (d + 1) + 1 + k) = ∑ k ∈ range L, f (a + k - d) :=
      sum_congr rfl fun k _ => by
        congr 1
        ring
    have h2 : ∑ k ∈ range L, f (a - (d + 1) + k) = ∑ k ∈ range L, f (a + k - (d + 1 : ℕ)) :=
      sum_congr rfl fun k _ => by
        congr 1
        push_cast
        ring
    rw [h1, h2, ih] at h
    rw [sum_range_succ, show a - 1 - (d : ℤ) = a - (d + 1) by ring, ← add_assoc, h]
    abel

/-- The sum of a function of period `L` over `L` consecutive integers does not depend on the
first of them. -/
theorem sum_range_int_of_periodic (f : ℤ → A) (L : ℕ) (hf : ∀ t, f (t + L) = f t) (a : ℤ) :
    ∑ k ∈ range L, f (a + k) = ∑ k ∈ range L, f k := by
  induction a using Int.induction_on with
  | zero => simp
  | succ a ih => rw [sum_range_int_add_one, hf, ih, add_sub_cancel_right]
  | pred a ih =>
    have h := sum_range_int_add_one f L (-(a : ℤ) - 1)
    rw [hf, add_sub_cancel_right, sub_add_cancel, ih] at h
    exact h.symm

end Window

/-! ### Characters of `ℤ / M` -/

/-- Orthogonality of the characters of `ℤ / M`: the sum of `exp (2π i m d / M)` over `m < M` is
`M` if `M` divides `d` and `0` otherwise. -/
theorem sum_exp_two_pi_mul (M : ℕ) (hM : 0 < M) (d : ℤ) :
    ∑ m ∈ range M, Complex.exp (2 * Real.pi * Complex.I * m * d / M) =
      if (M : ℤ) ∣ d then (M : ℂ) else 0 := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hpow : ∀ m : ℕ, Complex.exp (2 * Real.pi * Complex.I * m * d / M) =
      Complex.exp (2 * Real.pi * Complex.I * d / M) ^ m := by
    intro m
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  split_ifs with h
  · obtain ⟨e, rfl⟩ := h
    have h1 : Complex.exp (2 * Real.pi * Complex.I * ((M * e : ℤ) : ℂ) / M) = 1 := by
      rw [Complex.exp_eq_one_iff]
      refine ⟨e, ?_⟩
      push_cast
      field_simp
    rw [h1]
    simp
  · have h1 : Complex.exp (2 * Real.pi * Complex.I * d / M) ≠ 1 := by
      rw [Ne, Complex.exp_eq_one_iff]
      rintro ⟨e, he⟩
      apply h
      refine ⟨e, ?_⟩
      have h2 : (d : ℂ) = ((M * e : ℤ) : ℂ) := by
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
        push_cast
        field_simp at he
        linear_combination he
      exact_mod_cast h2
    have h2 : Complex.exp (2 * Real.pi * Complex.I * d / M) ^ M = 1 := by
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨d, ?_⟩
      field_simp
    rw [geom_sum_eq h1, h2, sub_self, zero_div]

/-- Selecting a residue class: the sum of `G k` over the `k < M N` congruent to `r` modulo `M`
is the sum of `G (r + M i)` over `i < N`, for `r < M`. -/
theorem sum_range_mul_ite_dvd (G : ℕ → ℂ) (M N r : ℕ) (hr : r < M) :
    ∑ k ∈ range (M * N), (if (M : ℤ) ∣ (k : ℤ) - r then G k else 0) =
      ∑ i ∈ range N, G (r + M * i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    congr 1
    rw [sum_eq_single r]
    · rw [if_pos, add_comm]
      exact ⟨N, by push_cast; ring⟩
    · intro s hs hsr
      rw [if_neg]
      intro hdvd
      have h1 : (M : ℤ) ∣ (s : ℤ) - r := by
        have h2 : (((M * N + s : ℕ) : ℤ) - r) = (s - r) + M * N := by push_cast; ring
        rw [h2] at hdvd
        exact (Int.dvd_add_left (dvd_mul_right _ _)).1 hdvd
      have h3 : |(s : ℤ) - r| < M := by
        have := mem_range.1 hs
        rw [abs_lt]
        constructor <;> omega
      have h4 := Int.eq_zero_of_abs_lt_dvd h1 h3
      omega
    · intro h
      exact absurd (mem_range.2 hr) h

/-- Finite Fourier inversion on `ℤ / M`: the sum of `G` over the `k < M N` congruent to `r`
modulo `M` is the average over the frequencies `m < M` of the sums of
`G k exp (2π i m (k - r) / M)`. -/
theorem sum_range_residue (G : ℕ → ℂ) (M N r : ℕ) (hr : r < M) :
    ∑ i ∈ range N, G (r + M * i) =
      1 / M * ∑ m ∈ range M, ∑ k ∈ range (M * N),
        G k * Complex.exp (2 * Real.pi * Complex.I * m * ((k : ℤ) - r : ℤ) / M) := by
  have hM : 0 < M := by omega
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [sum_comm, ← sum_range_mul_ite_dvd G M N r hr, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum, sum_exp_two_pi_mul M hM]
  split_ifs
  · field_simp
  · simp

/-! ### The Fourier transform of a weighted sum of phases over a residue class -/

/-- Completing the square: `g(n) exp (2π i m n / M) = g(n - m N) exp (π i m² N / M)` for the
Gaussian phase `g` of length `M N`. -/
theorem chirp_mul_exp (M N : ℕ) (hN : 0 < N) (n m : ℤ) :
    chirp (M * N) n * Complex.exp (2 * Real.pi * Complex.I * m * n / M) =
      chirp (M * N) (n - m * N) * Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 * N / M) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [chirp, chirp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- The Gaussian phase of length `2 K N` has period `2 K N`. -/
theorem chirp_two_mul_add (K N : ℕ) (t : ℤ) :
    chirp (2 * K * N) (t + (2 * K * N : ℕ)) = chirp (2 * K * N) t :=
  chirp_add_self ⟨K * N, by ring⟩ t

/-- Reflection in the middle of a period: `g(L/2 - u) = exp (-π i L / 4) (-1)^u g(u)` for the
Gaussian phase `g` of length `L = 2 K N`. -/
theorem chirp_half_sub (K N : ℕ) (hK : 0 < K) (hN : 0 < N) (u : ℕ) :
    chirp (2 * K * N) ((K * N : ℕ) - u) =
      Complex.exp (-(Real.pi * Complex.I * (K * N : ℕ) / 2)) * (-1) ^ u * chirp (2 * K * N) u := by
  have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [chirp, chirp, ← exp_pi_mul_I_mul_nat, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- The finite Fourier transform of a weighted sum of Gaussian phases of length `L = 2 K N` over
the integers `n = K (2 i - (N - 1)) + c`, `i < N`, where `|c| < K`.  These are the integers of the
window `-L/2 < n ≤ L/2` in one residue class modulo `2 K`; the frequency `m < 2 K` contributes the
weighted sum over the whole window of the phases shifted by `m N`. -/
theorem sum_weight_mul_chirp (K N : ℕ) (hN : 0 < N) (c : ℤ) (hc : |c| < K) (w : ℤ → ℂ) :
    ∑ i ∈ range N, w (K * (2 * i - (N - 1)) + c) * chirp (2 * K * N) (K * (2 * i - (N - 1)) + c) =
      1 / (2 * K) * ∑ m ∈ range (2 * K),
        (-1) ^ (m * (N - 1)) * Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 * N / (2 * K)) *
          Complex.exp (-(Real.pi * Complex.I * m * c / K)) *
          ∑ k ∈ range (2 * K * N),
            w (k - K * N + 1) * chirp (2 * K * N) (k - K * N + 1 - m * N) := by
  have hK : 0 < K := by
    have := abs_nonneg c
    omega
  have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = c + K - 1 :=
    ⟨(c + K - 1).toNat, Int.toNat_of_nonneg (by have := abs_lt.1 hc; omega)⟩
  have hrK : r < 2 * K := by
    have := abs_lt.1 hc
    omega
  have h1 : ∑ i ∈ range N,
      w (K * (2 * i - (N - 1)) + c) * chirp (2 * K * N) (K * (2 * i - (N - 1)) + c) =
      ∑ i ∈ range N, (fun k : ℕ => w (k - K * N + 1) * chirp (2 * K * N) (k - K * N + 1))
        (r + 2 * K * i) := by
    refine sum_congr rfl fun i _ => ?_
    have h2 : (K : ℤ) * (2 * i - (N - 1)) + c = ((r + 2 * K * i : ℕ) : ℤ) - K * N + 1 := by
      push_cast
      rw [hr]
      ring
    simp only [h2]
  rw [h1]
  refine (sum_range_residue (fun k : ℕ => w (k - K * N + 1) * chirp (2 * K * N) (k - K * N + 1))
    (2 * K) N r hrK).trans ?_
  push_cast
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have h3 := chirp_mul_exp (2 * K) N hN (k - K * N + 1) m
  have h4 : Complex.exp (2 * Real.pi * Complex.I * m * ((k : ℂ) - r) / (2 * K)) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℤ) * ((k - K * N + 1 : ℤ) : ℂ) / (2 * K : ℕ)) *
        Complex.exp (-(Real.pi * Complex.I * m * c / K)) * (-1) ^ (m * (N - 1)) := by
    rw [← exp_pi_mul_I_mul_nat, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hr' : (r : ℂ) = c + K - 1 := by exact_mod_cast hr
    rw [hr']
    push_cast [Nat.cast_sub hN]
    field_simp
    ring
  rw [h4]
  push_cast at h3 ⊢
  linear_combination (w (k - K * N + 1) * Complex.exp (-(Real.pi * Complex.I * m * c / K)) *
    (-1) ^ (m * (N - 1))) * h3

/-! ### Pairing the frequencies `m` and `2 p q - m` -/

/-- Pairing `m` with `2 K - m` in a sum over `m < 2 K`. -/
theorem sum_range_two_mul_pair {A : Type*} [AddCommMonoid A] (T : ℕ → A) (K : ℕ) (hK : 0 < K) :
    ∑ m ∈ range (2 * K), T m = T 0 + T K + ∑ m ∈ Ico 1 K, (T m + T (2 * K - m)) := by
  have h1 := sum_Ico_consecutive T (Nat.zero_le K) (by omega : K ≤ 2 * K)
  have h2 := sum_eq_sum_Ico_succ_bot hK T
  have h3 := sum_eq_sum_Ico_succ_bot (by omega : K < 2 * K) T
  have h4 := sum_Ico_reflect T 1 (by omega : K ≤ 2 * K + 1)
  rw [show 2 * K + 1 - K = K + 1 by omega, show 2 * K + 1 - 1 = 2 * K by omega] at h4
  rw [range_eq_Ico, ← h1, h2, h3, sum_add_distrib, h4]
  abel

/-- The weight `(-1)^{m (N - 1)} exp (π i m² N / (2 K))` is invariant under `m ↦ 2 K - m`. -/
theorem neg_one_pow_mul_exp_sq_reflect (K N m : ℕ) (hK : 0 < K) (hm : m ≤ 2 * K) :
    (-1 : ℂ) ^ ((2 * K - m) * (N - 1)) *
        Complex.exp (Real.pi * Complex.I * ((2 * K - m : ℕ) : ℂ) ^ 2 * N / (2 * K)) =
      (-1) ^ (m * (N - 1)) * Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 * N / (2 * K)) := by
  have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  rw [← exp_pi_mul_I_mul_nat, ← exp_pi_mul_I_mul_nat, ← Complex.exp_add, ← Complex.exp_add,
    Complex.exp_eq_exp_iff_exists_int]
  refine ⟨(K - m) * (N - 1 : ℕ) + N * (K - m), ?_⟩
  push_cast [Nat.cast_sub hm]
  field_simp
  ring

/-- The difference `e(m) = exp (-π i m (q - p) / (p q)) - exp (-π i m (p + q) / (p q))` of the
characters of the two residue classes satisfies
`e(m) + e(2 p q - m) = 4 sin (π m / p) sin (π m / q)`. -/
theorem exp_sub_exp_add_reflect (p q m : ℕ) (hp : 0 < p) (hq : 0 < q) (hm : m ≤ 2 * (p * q)) :
    Complex.exp (-(Real.pi * Complex.I * m * ((q : ℂ) - p) / (p * q))) -
        Complex.exp (-(Real.pi * Complex.I * m * ((p : ℂ) + q) / (p * q))) +
      (Complex.exp (-(Real.pi * Complex.I * ((2 * (p * q) - m : ℕ) : ℂ) * ((q : ℂ) - p) /
          (p * q))) -
        Complex.exp (-(Real.pi * Complex.I * ((2 * (p * q) - m : ℕ) : ℂ) * ((p : ℂ) + q) /
          (p * q)))) =
      ((4 * Real.sin (Real.pi * m / p) * Real.sin (Real.pi * m / q) : ℝ) : ℂ) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  have h1 : Complex.exp (-(Real.pi * Complex.I * ((2 * (p * q) - m : ℕ) : ℂ) * ((q : ℂ) - p) /
      (p * q))) = Complex.exp (((Real.pi : ℂ) * m / p - Real.pi * m / q) * Complex.I) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨(p : ℤ) - q, ?_⟩
    push_cast [Nat.cast_sub hm]
    field_simp
    ring
  have h2 : Complex.exp (-(Real.pi * Complex.I * ((2 * (p * q) - m : ℕ) : ℂ) * ((p : ℂ) + q) /
      (p * q))) = Complex.exp (((Real.pi : ℂ) * m / p + Real.pi * m / q) * Complex.I) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-((p : ℤ) + q), ?_⟩
    push_cast [Nat.cast_sub hm]
    field_simp
    ring
  have h3 : -(Real.pi * Complex.I * m * ((q : ℂ) - p) / (p * q)) =
      -((Real.pi : ℂ) * m / p - Real.pi * m / q) * Complex.I := by
    field_simp
  have h4 : -(Real.pi * Complex.I * m * ((p : ℂ) + q) / (p * q)) =
      -((Real.pi : ℂ) * m / p + Real.pi * m / q) * Complex.I := by
    field_simp
    ring
  have e1 := Complex.two_cos ((Real.pi : ℂ) * m / p - Real.pi * m / q)
  have e2 := Complex.two_cos ((Real.pi : ℂ) * m / p + Real.pi * m / q)
  rw [Complex.cos_sub] at e1
  rw [Complex.cos_add] at e2
  rw [h1, h2, h3, h4]
  push_cast
  linear_combination e2 - e1

/-- Pairing the frequencies `m` and `2 p q - m` in the difference of the Fourier transforms of
the two residue classes `q - p` and `p + q`: if `J` is invariant under `m ↦ 2 p q - m`, the sum
over `m < 2 p q` collapses to the sum of `torusDual p q N m * J m` over `0 < m < p q`. -/
theorem sum_sub_eq_sum_torusDual (p q N : ℕ) (hp : 0 < p) (hq : 0 < q) (J : ℕ → ℂ)
    (hJ : ∀ m, m ≤ 2 * (p * q) → J (2 * (p * q) - m) = J m) :
    ∑ m ∈ range (2 * (p * q)),
        (-1) ^ (m * (N - 1)) *
          Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 * N / (2 * (p * q))) *
          (Complex.exp (-(Real.pi * Complex.I * m * ((q : ℂ) - p) / (p * q))) -
            Complex.exp (-(Real.pi * Complex.I * m * ((p : ℂ) + q) / (p * q)))) * J m =
      ∑ m ∈ Ico 1 (p * q), torusDual p q N m * J m := by
  have hK : 0 < p * q := Nat.mul_pos hp hq
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  rw [sum_range_two_mul_pair _ (p * q) hK]
  have hzero : Complex.exp (-(Real.pi * Complex.I * ((0 : ℕ) : ℂ) * ((q : ℂ) - p) / (p * q))) -
      Complex.exp (-(Real.pi * Complex.I * ((0 : ℕ) : ℂ) * ((p : ℂ) + q) / (p * q))) = 0 := by
    simp
  have hmid : Complex.exp (-(Real.pi * Complex.I * ((p * q : ℕ) : ℂ) * ((q : ℂ) - p) / (p * q))) -
      Complex.exp (-(Real.pi * Complex.I * ((p * q : ℕ) : ℂ) * ((p : ℂ) + q) / (p * q))) = 0 := by
    rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨p, ?_⟩
    push_cast
    field_simp
    ring
  rw [hzero, hmid, mul_zero, zero_mul, mul_zero, zero_mul, add_zero, zero_add]
  refine sum_congr rfl fun m hm => ?_
  have hm' : m ≤ 2 * (p * q) := by
    have := (mem_Ico.1 hm).2
    omega
  have hA := neg_one_pow_mul_exp_sq_reflect (p * q) N m hK hm'
  have hE := exp_sub_exp_add_reflect p q m hp hq hm'
  push_cast at hA
  rw [hJ m hm', hA, torusDual, ← hE]
  have h5 : Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 * N / (2 * p * q)) =
      Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 * N / (2 * (p * q))) := by
    rw [mul_assoc 2]
  rw [h5]
  ring

/-! ### Moments of the phase over the symmetric window -/

/-- The first moment of the Gaussian phase `g` of length `L = 2 K N` over the window
`-L/2 < n ≤ L/2` is `(L/2) g(L/2)`: the terms `n` and `-n` cancel. -/
theorem sum_mul_chirp_window (K N : ℕ) (hK : 0 < K) (hN : 0 < N) :
    ∑ k ∈ range (2 * K * N),
        (((k : ℤ) - K * N + 1 : ℤ) : ℂ) * chirp (2 * K * N) ((k : ℤ) - K * N + 1) =
      (K * N : ℕ) * chirp (2 * K * N) (K * N : ℕ) := by
  have hh : 0 < K * N := Nat.mul_pos hK hN
  have hL : 2 * K * N = 2 * (K * N) - 1 + 1 := by
    rw [mul_assoc]
    omega
  have hsum : ∑ k ∈ range (2 * (K * N) - 1),
      (((k : ℤ) - K * N + 1 : ℤ) : ℂ) * chirp (2 * K * N) ((k : ℤ) - K * N + 1) = 0 := by
    have h1 := sum_range_reflect (fun k : ℕ =>
      (((k : ℤ) - K * N + 1 : ℤ) : ℂ) * chirp (2 * K * N) ((k : ℤ) - K * N + 1)) (2 * (K * N) - 1)
    have h2 : ∑ j ∈ range (2 * (K * N) - 1), (fun k : ℕ =>
        (((k : ℤ) - K * N + 1 : ℤ) : ℂ) * chirp (2 * K * N) ((k : ℤ) - K * N + 1))
          (2 * (K * N) - 1 - 1 - j) =
        -∑ k ∈ range (2 * (K * N) - 1),
          (((k : ℤ) - K * N + 1 : ℤ) : ℂ) * chirp (2 * K * N) ((k : ℤ) - K * N + 1) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.1 hj
      have h3 : ((2 * (K * N) - 1 - 1 - j : ℕ) : ℤ) - K * N + 1 = -((j : ℤ) - K * N + 1) := by
        have h4 : ((2 * (K * N) - 1 - 1 - j : ℕ) : ℤ) = 2 * ((K * N : ℕ) : ℤ) - 1 - 1 - j := by
          omega
        rw [h4]
        push_cast
        ring
      simp only [h3, chirp_neg]
      push_cast
      ring
    rw [h2] at h1
    exact self_eq_neg.1 h1.symm
  have hlast : ((2 * (K * N) - 1 : ℕ) : ℤ) - K * N + 1 = (K * N : ℕ) := by
    have h4 : ((2 * (K * N) - 1 : ℕ) : ℤ) = 2 * ((K * N : ℕ) : ℤ) - 1 := by omega
    rw [h4]
    push_cast
    ring
  rw [hL, sum_range_succ, ← hL, hsum, zero_add, hlast]
  push_cast
  ring

/-- The second moment `∑ n² g(n - m N)` of the Gaussian phase `g` of length `L = 2 K N` shifted
by `m N`, over the integers `n` of the window `-L/2 < n ≤ L/2`. -/
def windowMoment (K N m : ℕ) : ℂ :=
  ∑ k ∈ range (2 * K * N),
    (((k : ℤ) - K * N + 1 : ℤ) : ℂ) ^ 2 * chirp (2 * K * N) ((k : ℤ) - K * N + 1 - m * N)

/-- The second moment of the shifted phases is invariant under `m ↦ 2 K - m`: the shift by
`2 K N` is a period, and the window is symmetric up to its end point. -/
theorem windowMoment_reflect (K N m : ℕ) (hm : m ≤ 2 * K) :
    windowMoment K N (2 * K - m) = windowMoment K N m := by
  have hper := chirp_two_mul_add K N
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℂ, f = fun k : ℕ =>
      (((k : ℤ) - K * N + 1 : ℤ) : ℂ) ^ 2 * chirp (2 * K * N) ((k : ℤ) - K * N + 1 + m * N) :=
    ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℤ → ℂ,
      H = fun n : ℤ => ((n : ℤ) : ℂ) ^ 2 * chirp (2 * K * N) (n - m * N) := ⟨_, rfl⟩
  -- the left side is the sum of `n² g(n + m N)` over the window
  have h1 : windowMoment K N (2 * K - m) = ∑ k ∈ range (2 * K * N), f k := by
    refine sum_congr rfl fun k _ => ?_
    have h2 : (k : ℤ) - K * N + 1 - ((2 * K - m : ℕ) : ℤ) * N =
        (k : ℤ) - K * N + 1 + m * N + (-1 : ℤ) * (2 * K * N : ℕ) := by
      push_cast [Nat.cast_sub hm]
      ring
    rw [hf, h2, chirp_add_int_mul ⟨K * N, by ring⟩]
  -- reflecting the window turns it into the sum of `n² g(n - m N)` over `-L/2 ≤ n < L/2`
  have h3 : ∑ k ∈ range (2 * K * N), f (2 * K * N - 1 - k) =
      ∑ k ∈ range (2 * K * N), H (-(K * N : ℕ) + k) := by
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    have h4 : ((2 * K * N - 1 - k : ℕ) : ℤ) - K * N + 1 = -(-((K * N : ℕ) : ℤ) + k) := by
      have h5 : ((2 * K * N - 1 - k : ℕ) : ℤ) = 2 * ((K * N : ℕ) : ℤ) - 1 - k := by
        rw [mul_assoc] at hk' ⊢
        omega
      rw [h5]
      push_cast
      ring
    have h6 : -(-((K * N : ℕ) : ℤ) + k) + m * N = -(-((K * N : ℕ) : ℤ) + k - m * N) := by ring
    simp only [hf, hH, h4, h6, chirp_neg]
    push_cast
    ring
  -- moving the window one step up exchanges the end points `-L/2` and `L/2`
  have h7 := sum_range_int_add_one H (2 * K * N) (-(K * N : ℕ))
  have h8 : H (-((K * N : ℕ) : ℤ) + (2 * K * N : ℕ)) = H (-((K * N : ℕ) : ℤ)) := by
    have h9 : -((K * N : ℕ) : ℤ) + (2 * K * N : ℕ) - m * N =
        -((K * N : ℕ) : ℤ) - m * N + (2 * K * N : ℕ) := by ring
    simp only [hH, h9, hper]
    push_cast
    ring
  rw [h8, add_sub_cancel_right] at h7
  rw [h1, ← sum_range_reflect, h3, ← h7, windowMoment]
  refine sum_congr rfl fun k _ => ?_
  have h10 : -((K * N : ℕ) : ℤ) + 1 + k = (k : ℤ) - K * N + 1 := by
    push_cast
    ring
  simp only [hH, h10]

/-- The second moment of the phases shifted by `m N`, in terms of the unshifted one, the Gauss
sum and the boundary sum: shifting the window by `m N` moves `m N` integers from its top to its
bottom. -/
theorem windowMoment_eq (K N m : ℕ) (hK : 0 < K) (hN : 0 < N) :
    windowMoment K N m = windowMoment K N 0 + (m : ℂ) ^ 2 * (N : ℂ) ^ 2 * chirpSum (2 * K * N) -
      2 * (2 * K * N : ℕ) * Complex.exp (-(Real.pi * Complex.I * (K * N : ℕ) / 2)) *
        boundarySum m (2 * K) N := by
  have hper := chirp_two_mul_add K N
  obtain ⟨F, hF⟩ : ∃ F : ℤ → ℂ, F = fun n => ((n + m * N : ℤ) : ℂ) ^ 2 * chirp (2 * K * N) n :=
    ⟨_, rfl⟩
  -- the shifted moment is the sum of `F` over the window moved down by `m N`
  have h1 : windowMoment K N m =
      ∑ k ∈ range (2 * K * N), F (-((K * N : ℕ) : ℤ) + 1 + k - (m * N : ℕ)) := by
    refine sum_congr rfl fun k _ => ?_
    have h2 : -((K * N : ℕ) : ℤ) + 1 + k - (m * N : ℕ) = (k : ℤ) - K * N + 1 - m * N := by
      push_cast
      ring
    have h3 : (k : ℤ) - K * N + 1 - m * N + m * N = (k : ℤ) - K * N + 1 := by ring
    simp only [hF, h2, h3]
  -- the sum of `F` over the window itself
  have h4 : ∑ k ∈ range (2 * K * N), F (-((K * N : ℕ) : ℤ) + 1 + k) =
      windowMoment K N 0 + 2 * (m * N) * ((K * N : ℕ) * chirp (2 * K * N) (K * N : ℕ)) +
        (m : ℂ) ^ 2 * (N : ℂ) ^ 2 * chirpSum (2 * K * N) := by
    have h5 := sum_range_int_of_periodic (chirp (2 * K * N)) (2 * K * N) hper
      (-((K * N : ℕ) : ℤ) + 1)
    rw [← sum_mul_chirp_window K N hK hN, chirpSum, ← h5, windowMoment, mul_sum, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have h6 : -((K * N : ℕ) : ℤ) + 1 + k = (k : ℤ) - K * N + 1 := by
      push_cast
      ring
    simp only [hF, h6, Nat.cast_zero, zero_mul, sub_zero]
    push_cast
    ring
  -- the boundary terms
  have h7 : ∑ u ∈ range (m * N), (F (-((K * N : ℕ) : ℤ) + 1 - 1 - u) -
        F (-((K * N : ℕ) : ℤ) + 1 - 1 - u + (2 * K * N : ℕ))) =
      -(2 * (2 * K * N : ℕ)) * Complex.exp (-(Real.pi * Complex.I * (K * N : ℕ) / 2)) *
        ∑ u ∈ range (m * N), ((m * N : ℕ) - (u : ℂ)) * (-1) ^ u * chirp (2 * K * N) u := by
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    have h8 : -((K * N : ℕ) : ℤ) + 1 - 1 - u + (2 * K * N : ℕ) = ((K * N : ℕ) : ℤ) - u := by
      push_cast
      ring
    have h9 : chirp (2 * K * N) (-((K * N : ℕ) : ℤ) + 1 - 1 - u) =
        chirp (2 * K * N) (((K * N : ℕ) : ℤ) - u) := by
      rw [← hper (-((K * N : ℕ) : ℤ) + 1 - 1 - u), h8]
    simp only [hF, h8, h9, chirp_half_sub K N hK hN u]
    push_cast
    ring
  rw [h1, sum_range_int_sub, h4, h7, boundarySum]
  have h10 := chirp_half_sub K N hK hN 0
  simp only [Nat.cast_zero, sub_zero, pow_zero, mul_one, chirp_zero] at h10
  rw [h10]
  push_cast
  ring

/-! ### The torus sums -/

/-- For coprime `p, q ≥ 2` the sum `p + q` is less than the product `p q`. -/
theorem add_lt_mul_of_coprime {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q) :
    p + q < p * q := by
  have h : ¬(p = 2 ∧ q = 2) := by
    rintro ⟨rfl, rfl⟩
    norm_num at hpq
  have h1 : 3 ≤ p ∨ 3 ≤ q := by omega
  rcases h1 with h1 | h1 <;> nlinarith

/-- The finite Fourier transform of the difference of the weighted sums of Gaussian phases over
the integers `n₊` and `n₋` of a torus knot: if the sums `J m` of the weighted phases shifted by
`m N` over the window `-L/2 < n ≤ L/2`, `L = 2 p q N`, are invariant under `m ↦ 2 p q - m`, the
difference is the sum of `torusDual p q N m * J m` over `0 < m < p q`, divided by `2 p q`. -/
theorem sum_torus_weight (p q N : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q)
    (hN : 1 ≤ N) (w : ℤ → ℂ) (J : ℕ → ℂ)
    (hJ : ∀ m, J m = ∑ k ∈ range (2 * (p * q) * N),
      w (k - (p * q : ℕ) * N + 1) * chirp (2 * (p * q) * N) (k - (p * q : ℕ) * N + 1 - m * N))
    (hrefl : ∀ m, m ≤ 2 * (p * q) → J (2 * (p * q) - m) = J m) :
    ∑ i ∈ range N,
        (w (torusNPlus p q N i) * chirp (2 * p * q * N) (torusNPlus p q N i) -
          w (torusNMinus p q N i) * chirp (2 * p * q * N) (torusNMinus p q N i)) =
      1 / (2 * p * q) * ∑ m ∈ Ico 1 (p * q), torusDual p q N m * J m := by
  have hlt := add_lt_mul_of_coprime hp hq hpq
  have hc1 : |(q : ℤ) - p| < (p * q : ℕ) := by
    rw [abs_lt]
    constructor <;> omega
  have hc2 : |(p : ℤ) + q| < (p * q : ℕ) := by
    rw [abs_lt]
    constructor <;> omega
  have h1 := sum_weight_mul_chirp (p * q) N hN ((q : ℤ) - p) hc1 w
  have h2 := sum_weight_mul_chirp (p * q) N hN ((p : ℤ) + q) hc2 w
  simp only [← hJ] at h1 h2
  have e1 : ∀ i : ℕ, ((p * q : ℕ) : ℤ) * (2 * i - (N - 1)) + ((q : ℤ) - p) =
      torusNPlus p q N i := by
    intro i
    rw [torusNPlus]
    push_cast
    ring
  have e2 : ∀ i : ℕ, ((p * q : ℕ) : ℤ) * (2 * i - (N - 1)) + ((p : ℤ) + q) =
      torusNMinus p q N i := by
    intro i
    rw [torusNMinus]
    push_cast
    ring
  simp only [e1, e2] at h1 h2
  rw [sum_sub_distrib, Nat.mul_assoc 2 p q, h1, h2, ← mul_sub, ← sum_sub_distrib,
    ← sum_sub_eq_sum_torusDual p q N (by omega) (by omega) J hrefl]
  push_cast
  rw [mul_assoc 2 (p : ℂ) (q : ℂ)]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  ring

/-- The sum of the differences of the Gaussian phases of a torus knot `T(p, q)` is the Gauss sum
of length `2 p q N`, divided by `2 p q`, times the sum of the dual weights. -/
theorem torusZero_eq (p q N : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q) (hN : 1 ≤ N) :
    torusZero p q N =
      chirpSum (2 * p * q * N) / (2 * p * q) * ∑ m ∈ Finset.Ico 1 (p * q), torusDual p q N m := by
  have hper := chirp_two_mul_add (p * q) N
  have hJ : ∀ m : ℕ, chirpSum (2 * (p * q) * N) = ∑ k ∈ range (2 * (p * q) * N),
      (fun _ : ℤ => (1 : ℂ)) (k - (p * q : ℕ) * N + 1) *
        chirp (2 * (p * q) * N) (k - (p * q : ℕ) * N + 1 - m * N) := by
    intro m
    rw [chirpSum, ← sum_range_int_of_periodic _ _ hper (-((p * q : ℕ) : ℤ) * N + 1 - m * N)]
    refine sum_congr rfl fun k _ => ?_
    rw [one_mul]
    congr 1
    ring
  have h := sum_torus_weight p q N hp hq hpq hN (fun _ => 1) (fun _ => chirpSum (2 * (p * q) * N))
    hJ (fun _ _ => rfl)
  simp only [one_mul] at h
  rw [torusZero, h, ← sum_mul, Nat.mul_assoc 2 p q]
  ring

/-- The weighted sum of a torus knot `T(p, q)` in terms of the dual weights, when their sum
vanishes: a main term with the Gauss sum of length `2 p q N` and the weights `m²`, and a term
with the boundary sums. -/
theorem torusSum_eq (p q N : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q) (hN : 1 ≤ N)
    (h0 : ∑ m ∈ Finset.Ico 1 (p * q), torusDual p q N m = 0) :
    torusSum p q N =
      (N : ℂ) ^ 2 * chirpSum (2 * p * q * N) / (2 * p * q) *
          ∑ m ∈ Finset.Ico 1 (p * q), (m : ℂ) ^ 2 * torusDual p q N m -
        2 * N * Complex.exp (-(Real.pi * Complex.I * (p * q * N : ℕ) / 2)) *
          ∑ m ∈ Finset.Ico 1 (p * q), torusDual p q N m * boundarySum m (2 * p * q) N := by
  have hK : 0 < p * q := Nat.mul_pos (by omega) (by omega)
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h := sum_torus_weight p q N hp hq hpq hN (fun n => (n : ℂ) ^ 2) (windowMoment (p * q) N)
    (fun m => rfl) (fun m hm => windowMoment_reflect (p * q) N m hm)
  have h1 : ∑ m ∈ Ico 1 (p * q), torusDual p q N m * windowMoment (p * q) N m =
      (N : ℂ) ^ 2 * chirpSum (2 * (p * q) * N) *
          ∑ m ∈ Ico 1 (p * q), (m : ℂ) ^ 2 * torusDual p q N m -
        2 * (2 * (p * q) * N : ℕ) * Complex.exp (-(Real.pi * Complex.I * (p * q * N : ℕ) / 2)) *
          ∑ m ∈ Ico 1 (p * q), torusDual p q N m * boundarySum m (2 * (p * q)) N := by
    have h2 : ∑ m ∈ Ico 1 (p * q), torusDual p q N m * windowMoment (p * q) N m =
        ∑ m ∈ Ico 1 (p * q), (torusDual p q N m * windowMoment (p * q) N 0 +
          (N : ℂ) ^ 2 * chirpSum (2 * (p * q) * N) * ((m : ℂ) ^ 2 * torusDual p q N m) -
          2 * (2 * (p * q) * N : ℕ) * Complex.exp (-(Real.pi * Complex.I * (p * q * N : ℕ) / 2)) *
            (torusDual p q N m * boundarySum m (2 * (p * q)) N)) := by
      refine sum_congr rfl fun m _ => ?_
      rw [windowMoment_eq (p * q) N m hK hN]
      ring
    rw [h2, sum_sub_distrib, sum_add_distrib, ← sum_mul, h0, zero_mul, zero_add, ← mul_sum,
      ← mul_sum]
  rw [torusSum, h, h1, Nat.mul_assoc 2 p q]
  push_cast
  field_simp

end GaussSum
