import Canon.Lemmas.GaussSum.Chirp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Summation by parts against alternating quadratic phases: the uniform bounds

The terms `z(u) = (-1)^u exp (-π i u² / L)` of an alternating quadratic-phase sum satisfy
`z(u + 1) = -w(u) z(u)` with `w(u) = exp (-π i (2u + 1) / L)`, a phase that moves slowly with `u`
and stays away from `-1` as long as `u` stays below `L / 2`.  Summation by parts against `z`
therefore replaces a weight `h` by `T h`, where `(T h)(u) = w(u) (a(u + 1) h(u + 1) - a(u) h(u))`
and `a(u) = 1 / (1 + w(u))`, and each application gains a factor of the size of the step
`‖1 - ρ‖ ≤ 2π / L`, `ρ = exp (-2π i / L)`.

This file makes the gain precise for the weights `h₀(x) = K - x`.  The bookkeeping is done with
the class `GaussSum.SlowSeq` of sequences that are bounded together with their first and second
differences at the scales `1`, `ε`, `ε²`; it contains `w`, `a` and `(K - u) (1 - ρ)` and is closed
under products, differences and shifts.

## Main definitions

* `GaussSum.stepPhase`, `GaussSum.stepInv`, `GaussSum.partsOp`: the sequences `w`, `a` and the
  operator `T`.
* `GaussSum.SlowSeq`: slowly varying sequences.

## Main results

* `GaussSum.SlowSeq.mul`: the discrete Leibniz rule.
* `GaussSum.norm_partsOp_partsOp_le`: `T (T h₀)` is of size `‖1 - ρ‖` and `T (T (T h₀))` of size
  `‖1 - ρ‖²`.
* `GaussSum.exists_partsOp_bound`: for `L = M N`, `K = m N` with `2 m < M` these are `O(1 / N)`
  and `O(1 / N²)`, uniformly on `[0, m N]`.
-/

open Complex

noncomputable section

namespace GaussSum

/-- The phase `w(u) = exp (-π i (2u + 1) / L)`: the terms `z(u) = (-1)^u exp (-π i u² / L)` of an
alternating quadratic-phase sum satisfy `z(u + 1) = -w(u) z(u)`. -/
def stepPhase (L u : ℕ) : ℂ :=
  Complex.exp (-(Real.pi * Complex.I * (2 * (u : ℂ) + 1) / L))

/-- The factor `a(u) = 1 / (1 + w(u))` of a summation by parts against the terms `z(u)`. -/
def stepInv (L u : ℕ) : ℂ :=
  (1 + stepPhase L u)⁻¹

/-- The operator `(T h)(u) = w(u) (a(u + 1) h(u + 1) - a(u) h(u))` of a summation by parts:
`a(u) h(u) z(u) - a(u + 1) h(u + 1) z(u + 1) = (h(u) + (T h)(u)) z(u)`. -/
def partsOp (L : ℕ) (h : ℕ → ℂ) (u : ℕ) : ℂ :=
  stepPhase L u * (stepInv L (u + 1) * h (u + 1) - stepInv L u * h u)

/-- The ratio `ρ = exp (-2π i / L)` of consecutive phases `w(u)`. -/
def stepRatio (L : ℕ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I / L))

/-- Consecutive phases differ by the factor `ρ`. -/
theorem stepPhase_succ (L u : ℕ) : stepPhase L (u + 1) = stepRatio L * stepPhase L u := by
  rw [stepPhase, stepPhase, stepRatio, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The phases `w(u)` have modulus `1`. -/
theorem norm_stepPhase (L u : ℕ) : ‖stepPhase L u‖ = 1 := by
  have h : -(Real.pi * Complex.I * (2 * (u : ℂ) + 1) / L) =
      ((-(Real.pi * (2 * (u : ℝ) + 1) / L) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [stepPhase, h, Complex.norm_exp_ofReal_mul_I]

/-- The scale `‖1 - ρ‖` is at most `2π / L`. -/
theorem norm_one_sub_stepRatio_le (L : ℕ) : ‖1 - stepRatio L‖ ≤ 2 * Real.pi / L := by
  have h : -(2 * Real.pi * Complex.I / L) = Complex.I * ((-(2 * Real.pi / L) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [norm_sub_rev, stepRatio, h]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [norm_neg, Real.norm_of_nonneg (by positivity)]

/-- A sequence `f` is slowly varying at scale `ε` on `[0, n]` with constant `C` when it is bounded
by `C` there, its first differences by `C ε` and its second differences by `C ε²`. -/
structure SlowSeq (ε : ℝ) (n : ℕ) (C : ℝ) (f : ℕ → ℂ) : Prop where
  /-- The sequence is bounded by `C`. -/
  norm_le : ∀ u, u ≤ n → ‖f u‖ ≤ C
  /-- The first differences are bounded by `C ε`. -/
  diff_le : ∀ u, u + 1 ≤ n → ‖f (u + 1) - f u‖ ≤ C * ε
  /-- The second differences are bounded by `C ε²`. -/
  diff₂_le : ∀ u, u + 2 ≤ n → ‖f (u + 2) - 2 * f (u + 1) + f u‖ ≤ C * ε ^ 2

namespace SlowSeq

variable {ε : ℝ} {n : ℕ} {A B : ℝ} {f g : ℕ → ℂ}

/-- The constant of a slowly varying sequence is nonnegative. -/
theorem const_nonneg (hf : SlowSeq ε n A f) : 0 ≤ A :=
  (norm_nonneg _).trans (hf.norm_le 0 (Nat.zero_le n))

/-- Slow variation only depends on the values on `[0, n]`. -/
theorem congr (hf : SlowSeq ε n A f) (h : ∀ u, u ≤ n → g u = f u) : SlowSeq ε n A g where
  norm_le u hu := by rw [h u hu]; exact hf.norm_le u hu
  diff_le u hu := by rw [h u (by omega), h (u + 1) hu]; exact hf.diff_le u hu
  diff₂_le u hu := by
    rw [h u (by omega), h (u + 1) (by omega), h (u + 2) hu]; exact hf.diff₂_le u hu

/-- Slow variation passes to a shorter range. -/
theorem mono {n' : ℕ} (hf : SlowSeq ε n A f) (h : n' ≤ n) : SlowSeq ε n' A f where
  norm_le u hu := hf.norm_le u (hu.trans h)
  diff_le u hu := hf.diff_le u (hu.trans h)
  diff₂_le u hu := hf.diff₂_le u (hu.trans h)

/-- The constant of a slowly varying sequence may be enlarged. -/
theorem weaken (hε : 0 ≤ ε) (hf : SlowSeq ε n A f) (h : A ≤ B) : SlowSeq ε n B f where
  norm_le u hu := (hf.norm_le u hu).trans h
  diff_le u hu := (hf.diff_le u hu).trans (mul_le_mul_of_nonneg_right h hε)
  diff₂_le u hu := (hf.diff₂_le u hu).trans (mul_le_mul_of_nonneg_right h (sq_nonneg ε))

/-- The shift of a slowly varying sequence is slowly varying. -/
theorem shift (hf : SlowSeq ε (n + 1) A f) : SlowSeq ε n A fun u => f (u + 1) where
  norm_le u hu := hf.norm_le (u + 1) (by omega)
  diff_le u hu := hf.diff_le (u + 1) (by omega)
  diff₂_le u hu := hf.diff₂_le (u + 1) (by omega)

/-- The difference of two slowly varying sequences is slowly varying. -/
theorem sub (hf : SlowSeq ε n A f) (hg : SlowSeq ε n B g) :
    SlowSeq ε n (A + B) fun u => f u - g u where
  norm_le u hu := (norm_sub_le _ _).trans (add_le_add (hf.norm_le u hu) (hg.norm_le u hu))
  diff_le u hu := by
    have e : f (u + 1) - g (u + 1) - (f u - g u) = f (u + 1) - f u - (g (u + 1) - g u) := by ring
    rw [e, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hf.diff_le u hu) (hg.diff_le u hu))
  diff₂_le u hu := by
    have e : f (u + 2) - g (u + 2) - 2 * (f (u + 1) - g (u + 1)) + (f u - g u) =
        f (u + 2) - 2 * f (u + 1) + f u - (g (u + 2) - 2 * g (u + 1) + g u) := by ring
    rw [e, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hf.diff₂_le u hu) (hg.diff₂_le u hu))

/-- The product of two slowly varying sequences is slowly varying (discrete Leibniz rule). -/
theorem mul (hε : 0 ≤ ε) (hf : SlowSeq ε n A f) (hg : SlowSeq ε n B g) :
    SlowSeq ε n (4 * A * B) fun u => f u * g u where
  norm_le u hu := by
    have hA := hf.const_nonneg
    have hB := hg.const_nonneg
    rw [norm_mul]
    have := mul_le_mul (hf.norm_le u hu) (hg.norm_le u hu) (norm_nonneg _) hA
    nlinarith [mul_nonneg hA hB]
  diff_le u hu := by
    have hA := hf.const_nonneg
    have hB := hg.const_nonneg
    have e : f (u + 1) * g (u + 1) - f u * g u =
        (f (u + 1) - f u) * g (u + 1) + f u * (g (u + 1) - g u) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul (hf.diff_le u hu) (hg.norm_le (u + 1) hu) (norm_nonneg _)
      (mul_nonneg hA hε)
    have h2 := mul_le_mul (hf.norm_le u (by omega)) (hg.diff_le u hu) (norm_nonneg _) hA
    nlinarith [mul_nonneg (mul_nonneg hA hB) hε]
  diff₂_le u hu := by
    have hA := hf.const_nonneg
    have hB := hg.const_nonneg
    have e : f (u + 2) * g (u + 2) - 2 * (f (u + 1) * g (u + 1)) + f u * g u =
        (f (u + 2) - 2 * f (u + 1) + f u) * g (u + 2) +
          2 * ((f (u + 1) - f u) * (g (u + 1 + 1) - g (u + 1))) +
            f u * (g (u + 2) - 2 * g (u + 1) + g u) := by ring
    rw [e]
    have h1 : ‖(f (u + 2) - 2 * f (u + 1) + f u) * g (u + 2)‖ ≤ A * ε ^ 2 * B := by
      rw [norm_mul]
      exact mul_le_mul (hf.diff₂_le u hu) (hg.norm_le (u + 2) hu) (norm_nonneg _)
        (mul_nonneg hA (sq_nonneg ε))
    have h2 : ‖2 * ((f (u + 1) - f u) * (g (u + 1 + 1) - g (u + 1)))‖ ≤
        2 * (A * ε * (B * ε)) := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hf.diff_le u (by omega)) (hg.diff_le (u + 1) (by omega)) (norm_nonneg _)
          (mul_nonneg hA hε)) zero_le_two
    have h3 : ‖f u * (g (u + 2) - 2 * g (u + 1) + g u)‖ ≤ A * (B * ε ^ 2) := by
      rw [norm_mul]
      exact mul_le_mul (hf.norm_le u (by omega)) (hg.diff₂_le u hu) (norm_nonneg _) hA
    calc _ ≤ _ := norm_add₃_le
      _ ≤ A * ε ^ 2 * B + 2 * (A * ε * (B * ε)) + A * (B * ε ^ 2) :=
        add_le_add (add_le_add h1 h2) h3
      _ = 4 * A * B * ε ^ 2 := by ring

end SlowSeq

/-- The phases `w(u)` are slowly varying at scale `‖1 - ρ‖` with constant `1`. -/
theorem slowSeq_stepPhase (L n : ℕ) : SlowSeq ‖1 - stepRatio L‖ n 1 (stepPhase L) where
  norm_le u _ := (norm_stepPhase L u).le
  diff_le u _ := by
    have e : stepPhase L (u + 1) - stepPhase L u = -((1 - stepRatio L) * stepPhase L u) := by
      rw [stepPhase_succ]
      ring
    rw [e, norm_neg, norm_mul, norm_stepPhase, mul_one, one_mul]
  diff₂_le u _ := by
    have e : stepPhase L (u + 2) - 2 * stepPhase L (u + 1) + stepPhase L u =
        (1 - stepRatio L) ^ 2 * stepPhase L u := by
      rw [show u + 2 = u + 1 + 1 from rfl, stepPhase_succ, stepPhase_succ]
      ring
    rw [e, norm_mul, norm_pow, norm_stepPhase, mul_one, one_mul]

/-- The weights `κ(u) = (K - u) (1 - ρ)` are slowly varying on `[0, K + 2]`. -/
theorem slowSeq_weight (L K : ℕ) {c : ℝ} (hc : 1 ≤ c)
    (h : ((K : ℝ) + 2) * ‖1 - stepRatio L‖ ≤ c) :
    SlowSeq ‖1 - stepRatio L‖ (K + 2) c fun u => ((K : ℂ) - u) * (1 - stepRatio L) where
  norm_le u hu := by
    have h1 : ‖(K : ℂ) - u‖ ≤ (K : ℝ) + 2 := by
      have e : (K : ℂ) - u = (((K : ℝ) - u : ℝ) : ℂ) := by push_cast; ring
      have hu' : (u : ℝ) ≤ K + 2 := by exact_mod_cast hu
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;>
        linarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u), (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans h
  diff_le u _ := by
    have e : ((K : ℂ) - ((u + 1 : ℕ) : ℂ)) * (1 - stepRatio L) -
        ((K : ℂ) - u) * (1 - stepRatio L) = -(1 - stepRatio L) := by
      push_cast
      ring
    rw [e, norm_neg]
    exact le_mul_of_one_le_left (norm_nonneg _) hc
  diff₂_le u _ := by
    have e : ((K : ℂ) - ((u + 2 : ℕ) : ℂ)) * (1 - stepRatio L) -
        2 * (((K : ℂ) - ((u + 1 : ℕ) : ℂ)) * (1 - stepRatio L)) +
          ((K : ℂ) - u) * (1 - stepRatio L) = 0 := by
      push_cast
      ring
    rw [e, norm_zero]
    exact mul_nonneg (by linarith) (sq_nonneg _)

/-- The first difference of the factors `a(u)`: `a(u + 1) - a(u) = (1 - ρ) w(u) a(u) a(u + 1)`. -/
theorem stepInv_succ_sub {L u : ℕ} (h0 : 1 + stepPhase L u ≠ 0)
    (h1 : 1 + stepPhase L (u + 1) ≠ 0) :
    stepInv L (u + 1) - stepInv L u =
      (1 - stepRatio L) * stepPhase L u * stepInv L u * stepInv L (u + 1) := by
  have e := stepPhase_succ L u
  rw [stepInv, stepInv, inv_sub_inv h1 h0, e, div_eq_mul_inv, mul_inv]
  ring

/-- The first difference of the factors `a(u)` is at most `‖1 - ρ‖ A²` where they are bounded by
`A`. -/
theorem norm_stepInv_succ_sub_le {L u : ℕ} {A : ℝ} (h0 : 1 + stepPhase L u ≠ 0)
    (h1 : 1 + stepPhase L (u + 1) ≠ 0) (ha0 : ‖stepInv L u‖ ≤ A)
    (ha1 : ‖stepInv L (u + 1)‖ ≤ A) :
    ‖stepInv L (u + 1) - stepInv L u‖ ≤ ‖1 - stepRatio L‖ * A ^ 2 := by
  have hA : 0 ≤ A := (norm_nonneg _).trans ha0
  rw [stepInv_succ_sub h0 h1, norm_mul, norm_mul, norm_mul, norm_stepPhase, mul_one, mul_assoc,
    sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ha0 ha1 (norm_nonneg _) hA) (norm_nonneg _)

/-- The factors `a(u)` are slowly varying on a range where `1 + w(u)` does not vanish and they
are bounded by `A ≥ 1`. -/
theorem slowSeq_stepInv {L n : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hne : ∀ u, u ≤ n → 1 + stepPhase L u ≠ 0) (hle : ∀ u, u ≤ n → ‖stepInv L u‖ ≤ A) :
    SlowSeq ‖1 - stepRatio L‖ n (3 * A ^ 3) (stepInv L) where
  norm_le u hu := (hle u hu).trans (by nlinarith [mul_le_mul hA hA zero_le_one (by linarith)])
  diff_le u hu := by
    refine (norm_stepInv_succ_sub_le (hne u (by omega)) (hne (u + 1) hu) (hle u (by omega))
      (hle (u + 1) hu)).trans ?_
    have hε := norm_nonneg (1 - stepRatio L)
    have h2 : A ^ 2 ≤ 3 * A ^ 3 := by nlinarith [mul_le_mul hA hA zero_le_one (by linarith)]
    nlinarith
  diff₂_le u hu := by
    have d0 := stepInv_succ_sub (hne u (by omega)) (hne (u + 1) (by omega))
    have d1 := stepInv_succ_sub (hne (u + 1) (by omega)) (hne (u + 2) hu)
    have n0 := norm_stepInv_succ_sub_le (hne u (by omega)) (hne (u + 1) (by omega))
      (hle u (by omega)) (hle (u + 1) (by omega))
    have n1 := norm_stepInv_succ_sub_le (hne (u + 1) (by omega)) (hne (u + 2) hu)
      (hle (u + 1) (by omega)) (hle (u + 2) hu)
    have e : stepInv L (u + 2) - 2 * stepInv L (u + 1) + stepInv L u =
        (1 - stepRatio L) * stepInv L (u + 1) * stepPhase L u *
          (-((1 - stepRatio L) * stepInv L (u + 2)) +
            ((stepInv L (u + 1 + 1) - stepInv L (u + 1)) +
              (stepInv L (u + 1) - stepInv L u))) := by
      rw [stepPhase_succ] at d1
      linear_combination d1 - d0
    have hε := norm_nonneg (1 - stepRatio L)
    have hA0 : 0 ≤ A := by linarith
    have h3 : ‖-((1 - stepRatio L) * stepInv L (u + 2)) +
        ((stepInv L (u + 1 + 1) - stepInv L (u + 1)) + (stepInv L (u + 1) - stepInv L u))‖ ≤
        ‖1 - stepRatio L‖ * A + (‖1 - stepRatio L‖ * A ^ 2 + ‖1 - stepRatio L‖ * A ^ 2) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add n1 n0)))
      rw [norm_neg, norm_mul]
      exact mul_le_mul_of_nonneg_left (hle (u + 2) hu) hε
    rw [e, norm_mul, norm_mul, norm_mul, norm_stepPhase, mul_one]
    have h4 : ‖1 - stepRatio L‖ * ‖stepInv L (u + 1)‖ ≤ ‖1 - stepRatio L‖ * A :=
      mul_le_mul_of_nonneg_left (hle (u + 1) (by omega)) hε
    refine (mul_le_mul h4 h3 (norm_nonneg _) (mul_nonneg hε hA0)).trans ?_
    have h5 : A ^ 2 ≤ A ^ 3 := by nlinarith [mul_le_mul hA hA zero_le_one (by linarith)]
    nlinarith [sq_nonneg ‖1 - stepRatio L‖, mul_nonneg (sq_nonneg ‖1 - stepRatio L‖) hA0]

/-- With `h₀(x) = K - x` and `h₁ = -T h₀`, the product `a h₁` is a polynomial in slowly varying
sequences: `a(u) h₁(u) = w(u) a(u) a(u + 1) - κ(u) w(u)² a(u)² a(u + 1)` with
`κ(u) = (K - u) (1 - ρ)`. -/
theorem stepInv_mul_neg_partsOp (L K : ℕ) {u : ℕ} (h0 : 1 + stepPhase L u ≠ 0)
    (h1 : 1 + stepPhase L (u + 1) ≠ 0) :
    stepInv L u * -partsOp L (fun x => (K : ℂ) - x) u =
      stepPhase L u * stepInv L u * stepInv L (u + 1) -
        ((K : ℂ) - u) * (1 - stepRatio L) * stepPhase L u * stepPhase L u * stepInv L u *
          stepInv L u * stepInv L (u + 1) := by
  have hd := stepInv_succ_sub h0 h1
  simp only [partsOp]
  push_cast
  linear_combination (-(stepInv L u * stepPhase L u * ((K : ℂ) - u))) * hd

/-- Two and three summations by parts of the weights `h₀(x) = K - x`: if on `[0, K + 2]` the
numbers `1 + w(u)` do not vanish and their inverses are bounded by `A ≥ 1`, and
`(K + 2) ‖1 - ρ‖ ≤ 5`, then `T (T h₀)` is of size `‖1 - ρ‖` on `[0, K]` and `T (T (T h₀))` of size
`‖1 - ρ‖²` on `[0, K)`. -/
theorem norm_partsOp_partsOp_le {L K : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hne : ∀ u, u ≤ K + 2 → 1 + stepPhase L u ≠ 0) (hle : ∀ u, u ≤ K + 2 → ‖stepInv L u‖ ≤ A)
    (hK : ((K : ℝ) + 2) * ‖1 - stepRatio L‖ ≤ 5) :
    (∀ u : ℕ, u ≤ K →
      ‖partsOp L (fun v => -partsOp L (fun x => (K : ℂ) - x) v) u‖ ≤
        10 ^ 6 * A ^ 9 * ‖1 - stepRatio L‖) ∧
    (∀ u : ℕ, u < K →
      ‖partsOp L (fun w => -partsOp L (fun v => -partsOp L (fun x => (K : ℂ) - x) v) w) u‖ ≤
        24 * A ^ 3 * (10 ^ 6 * A ^ 9) * ‖1 - stepRatio L‖ ^ 2) := by
  set ε := ‖1 - stepRatio L‖ with hε
  have hε0 : 0 ≤ ε := norm_nonneg _
  have hA0 : 0 ≤ A := by linarith
  have hw : ∀ n, SlowSeq ε n 1 (stepPhase L) := slowSeq_stepPhase L
  have ha : SlowSeq ε (K + 2) (3 * A ^ 3) (stepInv L) := slowSeq_stepInv hA hne hle
  have hP : SlowSeq ε (K + 2) (12 * A ^ 3) (fun u => stepInv L u * stepPhase L u) :=
    (ha.mul hε0 (hw _)).weaken hε0 (le_of_eq (by ring))
  set G : ℕ → ℂ := fun x => stepInv L x * -partsOp L (fun x => (K : ℂ) - x) x with hGdef
  have hG : SlowSeq ε (K + 1) (10 ^ 6 * A ^ 9) G := by
    have ha' := ha.mono (Nat.le_succ (K + 1))
    have ha1 : SlowSeq ε (K + 1) (3 * A ^ 3) (fun u => stepInv L (u + 1)) := ha.shift
    have hκ := (slowSeq_weight L K (by norm_num) hK).mono (Nat.le_succ (K + 1))
    have h1 := ((hw (K + 1)).mul hε0 ha').mul hε0 ha1
    have h2 := ((((hκ.mul hε0 (hw _)).mul hε0 (hw _)).mul hε0 ha').mul hε0 ha').mul hε0 ha1
    have h69 : A ^ 6 ≤ A ^ 9 := pow_le_pow_right₀ hA (by norm_num)
    have h9 : 0 ≤ A ^ 9 := by positivity
    refine ((h1.sub h2).weaken hε0 (by nlinarith)).congr fun u hu => ?_
    exact stepInv_mul_neg_partsOp L K (hne u (by omega)) (hne (u + 1) (by omega))
  have e1 : ∀ v, partsOp L (fun v => -partsOp L (fun x => (K : ℂ) - x) v) v =
      stepPhase L v * (G (v + 1) - G v) := fun v => rfl
  constructor
  · intro u hu
    rw [e1, norm_mul, norm_stepPhase, one_mul]
    exact hG.diff_le u (by omega)
  · intro u hu
    have e : partsOp L (fun w => -partsOp L (fun v => -partsOp L (fun x => (K : ℂ) - x) v) w) u =
        -(stepPhase L u * ((stepInv L (u + 1) * stepPhase L (u + 1) -
            stepInv L u * stepPhase L u) * (G (u + 1 + 1) - G (u + 1)) +
          stepInv L u * stepPhase L u * (G (u + 1 + 1) - 2 * G (u + 1) + G u))) := by
      change stepPhase L u * (stepInv L (u + 1) *
        -partsOp L (fun v => -partsOp L (fun x => (K : ℂ) - x) v) (u + 1) - stepInv L u *
          -partsOp L (fun v => -partsOp L (fun x => (K : ℂ) - x) v) u) = _
      rw [e1, e1]
      ring
    have hd1 : ‖G (u + 1 + 1) - G (u + 1)‖ ≤ 10 ^ 6 * A ^ 9 * ε := hG.diff_le (u + 1) (by omega)
    have hd2 : ‖G (u + 1 + 1) - 2 * G (u + 1) + G u‖ ≤ 10 ^ 6 * A ^ 9 * ε ^ 2 :=
      hG.diff₂_le u (by omega)
    have hp1 : ‖stepInv L (u + 1) * stepPhase L (u + 1) - stepInv L u * stepPhase L u‖ ≤
        12 * A ^ 3 * ε := hP.diff_le u (by omega)
    have hp0 : ‖stepInv L u * stepPhase L u‖ ≤ 12 * A ^ 3 := hP.norm_le u (by omega)
    rw [e, norm_neg, norm_mul, norm_stepPhase, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc _ ≤ 12 * A ^ 3 * ε * (10 ^ 6 * A ^ 9 * ε) + 12 * A ^ 3 * (10 ^ 6 * A ^ 9 * ε ^ 2) :=
          add_le_add (mul_le_mul hp1 hd1 (norm_nonneg _) (by positivity))
            (mul_le_mul hp0 hd2 (norm_nonneg _) (by positivity))
      _ = 24 * A ^ 3 * (10 ^ 6 * A ^ 9) * ε ^ 2 := by ring

/-- Uniform bounds for two and three summations by parts of the weights `h₀(x) = m N - x` against
the alternating quadratic phases of length `M N`, for `2 m < M`: there is a constant `C`,
depending on `M` only, such that for `N ≥ 10` the sequence `T (T h₀)` is bounded by `C / N` on
`[0, m N]` and `T (T (T h₀))` by `C / N²` on `[0, m N)`. -/
theorem exists_partsOp_bound (m M : ℕ) (hmM : 2 * m < M) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ N : ℕ, N0 ≤ N →
      (∀ u : ℕ, u ≤ m * N →
        ‖partsOp (M * N) (fun v => -partsOp (M * N) (fun x => ((m * N : ℕ) : ℂ) - x) v) u‖ ≤
          C / N) ∧
      (∀ u : ℕ, u < m * N →
        ‖partsOp (M * N) (fun w => -partsOp (M * N)
          (fun v => -partsOp (M * N) (fun x => ((m * N : ℕ) : ℂ) - x) v) w) u‖ ≤ C / N ^ 2) := by
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  set δ : ℝ := Real.pi / (2 * M) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ Real.pi / 2 := by
    rw [hδ]
    exact div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by linarith)
  set c0 : ℝ := 1 - Real.cos δ with hc0
  have hc0pos : 0 < c0 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hδ0
    rw [Real.cos_zero] at h
    linarith
  have hc0le : c0 ≤ 1 := by
    have h := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hδ1
    linarith
  set A : ℝ := c0⁻¹ with hA
  have hA1 : 1 ≤ A := (one_le_inv₀ hc0pos).2 hc0le
  refine ⟨10 ^ 6 * A ^ 9 * (2 * Real.pi) + 24 * A ^ 3 * (10 ^ 6 * A ^ 9) * (2 * Real.pi) ^ 2, 10,
    fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN10 : (10 : ℝ) ≤ N := by exact_mod_cast hN
  have hLr : ((M * N : ℕ) : ℝ) = M * N := by push_cast; ring
  have hKr : ((m * N : ℕ) : ℝ) = m * N := by push_cast; ring
  have hLpos : (0 : ℝ) < ((M * N : ℕ) : ℝ) := by rw [hLr]; positivity
  have hKL : (2 * (m : ℝ) + 1) * N ≤ (M : ℝ) * N := by
    have h : (2 * m + 1) * N ≤ M * N := Nat.mul_le_mul_right N (by omega)
    exact_mod_cast h
  have hεL := norm_one_sub_stepRatio_le (M * N)
  have hεN : ‖1 - stepRatio (M * N)‖ ≤ 2 * Real.pi / N := by
    refine hεL.trans ?_
    rw [hLr]
    exact div_le_div_of_nonneg_left (by positivity) hN0 (by nlinarith)
  have hε0 : 0 ≤ ‖1 - stepRatio (M * N)‖ := norm_nonneg _
  have hlow : ∀ u, u ≤ m * N + 2 → c0 ≤ ‖1 + stepPhase (M * N) u‖ := by
    intro u hu
    set φ : ℝ := Real.pi * (2 * (u : ℝ) + 1) / ((M * N : ℕ) : ℝ) with hφ
    have hφ0 : 0 ≤ φ := by positivity
    have hφ1 : φ ≤ Real.pi - δ := by
      have hu' : (u : ℝ) ≤ (m : ℝ) * N + 2 := by exact_mod_cast hu
      have e : (Real.pi - Real.pi / (2 * M)) * ((M : ℝ) * N) = Real.pi * (M * N - N / 2) := by
        field_simp
      rw [hφ, div_le_iff₀ hLpos, hδ, hLr, e]
      exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
    have e : stepPhase (M * N) u = Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) := by
      rw [stepPhase, hφ]
      congr 1
      push_cast
      ring
    have hre : (1 + stepPhase (M * N) u).re = 1 + Real.cos φ := by
      rw [e, Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hcos : -Real.cos δ ≤ Real.cos φ := by
      rw [← Real.cos_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hφ0 (by linarith) hφ1
    calc c0 = 1 + -Real.cos δ := by rw [hc0]; ring
      _ ≤ 1 + Real.cos φ := by linarith
      _ = (1 + stepPhase (M * N) u).re := hre.symm
      _ ≤ ‖1 + stepPhase (M * N) u‖ := Complex.re_le_norm _
  have hne : ∀ u, u ≤ m * N + 2 → 1 + stepPhase (M * N) u ≠ 0 := fun u hu h0 => by
    have h := hlow u hu
    rw [h0, norm_zero] at h
    linarith
  have hle : ∀ u, u ≤ m * N + 2 → ‖stepInv (M * N) u‖ ≤ A := fun u hu => by
    rw [stepInv, norm_inv, hA]
    exact inv_anti₀ hc0pos (hlow u hu)
  have hκ : (((m * N : ℕ) : ℝ) + 2) * ‖1 - stepRatio (M * N)‖ ≤ 5 := by
    refine (mul_le_mul_of_nonneg_left hεL (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ hLpos, hKr, hLr]
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.2 hKL),
      mul_nonneg Real.pi_pos.le (by linarith : (0 : ℝ) ≤ N - 4),
      mul_nonneg (by linarith [Real.pi_le_four] : (0 : ℝ) ≤ 4 - Real.pi)
        (by positivity : (0 : ℝ) ≤ M * N)]
  obtain ⟨h1, h2⟩ := norm_partsOp_partsOp_le hA1 hne hle hκ
  have hA0 : 0 ≤ A := by linarith
  constructor
  · intro u hu
    refine (h1 u hu).trans ?_
    rw [le_div_iff₀ hN0]
    have h3 : ‖1 - stepRatio (M * N)‖ * N ≤ 2 * Real.pi := by
      rwa [le_div_iff₀ hN0] at hεN
    have h4 : (0 : ℝ) ≤ 10 ^ 6 * A ^ 9 := by positivity
    have h5 : (0 : ℝ) ≤ 24 * A ^ 3 * (10 ^ 6 * A ^ 9) * (2 * Real.pi) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h4]
  · intro u hu
    refine (h2 u hu).trans ?_
    rw [le_div_iff₀ (by positivity)]
    have h3 : ‖1 - stepRatio (M * N)‖ * N ≤ 2 * Real.pi := by
      rwa [le_div_iff₀ hN0] at hεN
    have h4 : (‖1 - stepRatio (M * N)‖ * N) ^ 2 ≤ (2 * Real.pi) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h3 2
    have h5 : (0 : ℝ) ≤ 24 * A ^ 3 * (10 ^ 6 * A ^ 9) := by positivity
    have h6 : (0 : ℝ) ≤ 10 ^ 6 * A ^ 9 * (2 * Real.pi) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 h5]

end GaussSum
