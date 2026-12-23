/-
Conjugacy classes of Möbius transformations and the trace.
-/
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Conjugacy of Möbius transformations and the trace

Two Möbius transformations other than the identity are conjugate in `PSL(2, ℂ)` exactly when
their matrices in `SL(2, ℂ)` have the same trace up to sign, and the trace tells the normal form.

* `Hyperbolic.exists_mul_eq_mul_companion`: a matrix of `SL(2, ℂ)` other than `1` and `-1` is
  conjugate in `SL(2, ℂ)` to the companion matrix of its trace.
* `Hyperbolic.trace_eq_or_of_moebius_eq_conj`, `Hyperbolic.exists_moebius_eq_conj_of_trace_eq`:
  conjugate Möbius transformations have the same trace up to sign, and conversely when neither
  is the identity.
* `Hyperbolic.exists_moebius_eq_conj_translation_iff`,
  `Hyperbolic.exists_moebius_eq_conj_rotation_iff`,
  `Hyperbolic.exists_moebius_eq_conj_dilation_iff`: a Möbius transformation is conjugate to the
  translation `z ↦ z + 1` exactly when it is not the identity and its trace is `2` or `-2`, to a
  rotation `z ↦ exp (2 θ i) z` other than the identity exactly when its trace is real of absolute
  value less than `2`, and to a map `z ↦ exp u * z` with `re u > 0` exactly when its trace is not
  a real number of absolute value at most `2`.
-/

open Matrix

namespace Hyperbolic


/-- Rescaling an invertible matrix that intertwines two matrices to determinant one. -/
theorem exists_specialLinearGroup_mul_eq_mul {B C P₀ : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : P₀.det ≠ 0) (h : B * P₀ = P₀ * C) :
    ∃ P : SpecialLinearGroup (Fin 2) ℂ, B * (P : Matrix (Fin 2) (Fin 2) ℂ) = P * C := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self P₀.det
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hdet (by rw [hs, mul_zero])
  refine ⟨⟨s⁻¹ • P₀, ?_⟩, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin, hs]
    field_simp
  · change B * (s⁻¹ • P₀) = (s⁻¹ • P₀) * C
    rw [Matrix.mul_smul, Matrix.smul_mul, h]

/-- A matrix of `SL(2, ℂ)` other than `1` and `-1` is conjugate in `SL(2, ℂ)` to the companion
matrix `!![0, -1; 1, t]` of its trace `t`: it has a cyclic vector. -/
theorem exists_mul_eq_mul_companion (B : SpecialLinearGroup (Fin 2) ℂ) (h1 : B ≠ 1)
    (h2 : B ≠ -1) :
    ∃ P : SpecialLinearGroup (Fin 2) ℂ,
      (B : Matrix (Fin 2) (Fin 2) ℂ) * P = P * !![0, -1; 1, B 0 0 + B 1 1] := by
  have hdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
    have h := B.det_coe
    rwa [Matrix.det_fin_two] at h
  have hB : (B : Matrix (Fin 2) (Fin 2) ℂ) = !![B 0 0, B 0 1; B 1 0, B 1 1] :=
    Matrix.eta_fin_two _
  by_cases hc : B 1 0 = 0
  · by_cases hb : B 0 1 = 0
    · -- diagonal, with distinct diagonal entries
      have had : B 1 1 - B 0 0 ≠ 0 := by
        intro h
        have h00 : B 0 0 = B 1 1 := (sub_eq_zero.1 h).symm
        rw [hb, zero_mul, sub_zero, h00] at hdet
        rcases mul_self_eq_one_iff.1 hdet with h11 | h11
        · refine h1 (Subtype.ext ?_)
          rw [hB, hb, hc, h00, h11]
          simp [Matrix.one_fin_two]
        · refine h2 (Subtype.ext ?_)
          rw [hB, hb, hc, h00, h11]
          simp [Matrix.one_fin_two]
      refine exists_specialLinearGroup_mul_eq_mul (P₀ := !![1, B 0 0; 1, B 1 1]) ?_ ?_
      · rw [Matrix.det_fin_two_of]
        simpa using had
      · rw [hB, hb, hc]
        simp only [Matrix.mul_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rw [hb, zero_mul, sub_zero] at hdet
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;>
          first | ring1 | linear_combination hdet | linear_combination -hdet
    · refine exists_specialLinearGroup_mul_eq_mul (P₀ := !![0, B 0 1; 1, B 1 1]) ?_ ?_
      · rw [Matrix.det_fin_two_of]
        simpa using hb
      · rw [hB]
        simp only [Matrix.mul_fin_two]
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;>
          first | ring1 | linear_combination hdet | linear_combination -hdet
  · refine exists_specialLinearGroup_mul_eq_mul (P₀ := !![1, B 0 0; 0, B 1 0]) ?_ ?_
    · rw [Matrix.det_fin_two_of]
      simpa using hc
    · rw [hB]
      simp only [Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;>
          first | ring1 | linear_combination hdet | linear_combination -hdet

/-- Two matrices of `SL(2, ℂ)` with the same trace, both different from `1` and `-1`, are
conjugate in `SL(2, ℂ)`. -/
theorem exists_eq_conj_of_trace_eq {B₁ B₂ : SpecialLinearGroup (Fin 2) ℂ} (h₁ : B₁ ≠ 1)
    (h₁' : B₁ ≠ -1) (h₂ : B₂ ≠ 1) (h₂' : B₂ ≠ -1) (ht : B₂ 0 0 + B₂ 1 1 = B₁ 0 0 + B₁ 1 1) :
    ∃ A : SpecialLinearGroup (Fin 2) ℂ, B₂ = A * B₁ * A⁻¹ := by
  obtain ⟨P₁, hP₁⟩ := exists_mul_eq_mul_companion B₁ h₁ h₁'
  obtain ⟨P₂, hP₂⟩ := exists_mul_eq_mul_companion B₂ h₂ h₂'
  rw [ht] at hP₂
  refine ⟨P₂ * P₁⁻¹, ?_⟩
  have h3 : B₂ * (P₂ * P₁⁻¹) = P₂ * P₁⁻¹ * B₁ := by
    have h4 : P₁⁻¹ * B₁ * P₁ = P₂⁻¹ * B₂ * P₂ := by
      refine Subtype.ext ?_
      simp only [SpecialLinearGroup.coe_mul]
      rw [Matrix.mul_assoc, hP₁, Matrix.mul_assoc, hP₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← SpecialLinearGroup.coe_mul, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
        inv_mul_cancel]
    calc B₂ * (P₂ * P₁⁻¹) = P₂ * (P₂⁻¹ * B₂ * P₂) * P₁⁻¹ := by group
      _ = P₂ * (P₁⁻¹ * B₁ * P₁) * P₁⁻¹ := by rw [h4]
      _ = P₂ * P₁⁻¹ * B₁ := by group
  rw [← h3]
  group

/-- **Lemma 5.2, conjugacy and trace.** Two Möbius transformations other than the identity whose
matrices have the same trace up to sign are conjugate in `PSL(2, ℂ)`. -/
theorem exists_moebius_eq_conj_of_trace_eq {B₁ B₂ : SpecialLinearGroup (Fin 2) ℂ}
    (h₁ : moebius B₁ ≠ 1) (h₂ : moebius B₂ ≠ 1)
    (ht : (B₂ : Matrix (Fin 2) (Fin 2) ℂ).trace = (B₁ : Matrix (Fin 2) (Fin 2) ℂ).trace ∨
      (B₂ : Matrix (Fin 2) (Fin 2) ℂ).trace = -(B₁ : Matrix (Fin 2) (Fin 2) ℂ).trace) :
    ∃ A : SpecialLinearGroup (Fin 2) ℂ, moebius B₂ = moebius A * moebius B₁ * (moebius A)⁻¹ := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at ht
  have hne : ∀ B : SpecialLinearGroup (Fin 2) ℂ, moebius B ≠ 1 → B ≠ 1 ∧ B ≠ -1 := fun B hB =>
    ⟨fun h => hB ((moebius_eq_one_iff B).2 (Or.inl h)),
      fun h => hB ((moebius_eq_one_iff B).2 (Or.inr h))⟩
  have hneg : ∀ B : SpecialLinearGroup (Fin 2) ℂ, moebius (-B) = moebius B := fun B => by
    have h1 : moebius (-B * B⁻¹) = 1 := (moebius_eq_one_iff _).2 (Or.inr (by simp))
    rw [map_mul, map_inv, mul_inv_eq_one] at h1
    exact h1
  rcases ht with ht | ht
  · obtain ⟨A, hA⟩ := exists_eq_conj_of_trace_eq (hne B₁ h₁).1 (hne B₁ h₁).2 (hne B₂ h₂).1
      (hne B₂ h₂).2 ht
    exact ⟨A, by rw [hA, map_mul, map_mul, map_inv]⟩
  · have h₂n : moebius (-B₂) ≠ 1 := by rwa [hneg]
    obtain ⟨A, hA⟩ := exists_eq_conj_of_trace_eq (B₂ := -B₂) (hne B₁ h₁).1 (hne B₁ h₁).2
      (hne _ h₂n).1 (hne _ h₂n).2 (by
        simp only [SpecialLinearGroup.coe_neg, Matrix.neg_apply]
        linear_combination -ht)
    exact ⟨A, by rw [← hneg B₂, hA, map_mul, map_mul, map_inv]⟩

/-- Conjugate Möbius transformations have matrices of the same trace up to sign. -/
theorem trace_eq_or_of_moebius_eq_conj {A B₁ B₂ : SpecialLinearGroup (Fin 2) ℂ}
    (h : moebius B₂ = moebius A * moebius B₁ * (moebius A)⁻¹) :
    (B₂ : Matrix (Fin 2) (Fin 2) ℂ).trace = (B₁ : Matrix (Fin 2) (Fin 2) ℂ).trace ∨
      (B₂ : Matrix (Fin 2) (Fin 2) ℂ).trace = -(B₁ : Matrix (Fin 2) (Fin 2) ℂ).trace := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
  have h1 : moebius (B₂ * (A * B₁ * A⁻¹)⁻¹) = 1 := by
    rw [map_mul, map_inv, map_mul, map_mul, map_inv, ← h, mul_inv_cancel]
  have htr : ((A * B₁ * A⁻¹ : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace =
      (B₁ : Matrix (Fin 2) (Fin 2) ℂ).trace := by
    rw [SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, ← SpecialLinearGroup.coe_mul,
      inv_mul_cancel_left]
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at htr
  rcases (moebius_eq_one_iff _).1 h1 with h2 | h2
  · left
    rw [mul_inv_eq_one] at h2
    rw [h2, htr]
  · right
    rw [mul_inv_eq_iff_eq_mul, neg_one_mul] at h2
    rw [h2]
    simp only [SpecialLinearGroup.coe_neg, Matrix.neg_apply]
    rw [← htr]
    ring

/-- The trace of the matrix of the affine map `z ↦ exp u * z + c`. -/
theorem trace_affineMatrix (u c : ℂ) :
    (affineMatrix u c : Matrix (Fin 2) (Fin 2) ℂ).trace =
      Complex.exp (u / 2) + Complex.exp (-(u / 2)) := by
  rw [Matrix.trace_fin_two]
  rfl

/-- The translation `z ↦ z + 1` is not the identity. -/
theorem moebius_affineMatrix_zero_one_ne_one : moebius (affineMatrix 0 1) ≠ 1 := by
  intro h
  have h1 := congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace =>
    (f (UpperHalfSpace.mk 0 1 one_pos)).z) h
  change (affineMatrix 0 1 • UpperHalfSpace.mk 0 1 one_pos).z = 0 at h1
  rw [affineMatrix_smul_z] at h1
  simp at h1

/-- The map `z ↦ exp u * z` with `exp u ≠ 1` is not the identity. -/
theorem moebius_affineMatrix_ne_one {u : ℂ} (hu : Complex.exp u ≠ 1) :
    moebius (affineMatrix u 0) ≠ 1 := by
  intro h
  have h1 := congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace =>
    (f (UpperHalfSpace.mk 1 1 one_pos)).z) h
  change (affineMatrix u 0 • UpperHalfSpace.mk 1 1 one_pos).z = 1 at h1
  rw [affineMatrix_smul_z] at h1
  simp at h1
  exact hu h1

/-- A Möbius transformation whose matrix has trace other than `2` and `-2` is not the
identity. -/
theorem moebius_ne_one_of_trace_ne {B : SpecialLinearGroup (Fin 2) ℂ}
    (h : (B : Matrix (Fin 2) (Fin 2) ℂ).trace ≠ 2)
    (h' : (B : Matrix (Fin 2) (Fin 2) ℂ).trace ≠ -2) : moebius B ≠ 1 := by
  intro h1
  rcases (moebius_eq_one_iff B).1 h1 with rfl | rfl
  · exact h (by simp)
  · exact h' (by simp)

/-- **Lemma 5.2, parabolic case.** A Möbius transformation is conjugate in `PSL(2, ℂ)` to the
translation `z ↦ z + 1` exactly when it is not the identity and its matrix has trace `2` or
`-2`. -/
theorem exists_moebius_eq_conj_translation_iff (B : SpecialLinearGroup (Fin 2) ℂ) :
    (∃ A : SpecialLinearGroup (Fin 2) ℂ,
        moebius B = moebius A * moebius (affineMatrix 0 1) * (moebius A)⁻¹) ↔
      moebius B ≠ 1 ∧ ((B : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 ∨
        (B : Matrix (Fin 2) (Fin 2) ℂ).trace = -2) := by
  have htr : (affineMatrix 0 1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
    rw [trace_affineMatrix]
    simp
    norm_num
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨fun h1 => moebius_affineMatrix_zero_one_ne_one ?_, ?_⟩
    · rw [h1] at hA
      have h2 : moebius (affineMatrix 0 1) =
          (moebius A)⁻¹ * (moebius A * moebius (affineMatrix 0 1) * (moebius A)⁻¹) * moebius A := by
        group
      rw [h2, ← hA, mul_one, inv_mul_cancel]
    · have h := trace_eq_or_of_moebius_eq_conj hA
      rwa [htr] at h
  · rintro ⟨h1, h2⟩
    exact exists_moebius_eq_conj_of_trace_eq moebius_affineMatrix_zero_one_ne_one h1
      (by rwa [htr])

/-- The rotation `z ↦ exp (2 θ i) z` is the identity exactly when `sin θ = 0`. -/
theorem exp_two_mul_I_eq_one_iff (θ : ℝ) :
    Complex.exp (2 * θ * Complex.I) = 1 ↔ Real.sin θ = 0 := by
  rw [Complex.exp_eq_one_iff, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h := congrArg Complex.im hn
    simp at h
    linarith
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

/-- The trace of the matrix of the rotation `z ↦ exp (2 θ i) z` is `2 cos θ`. -/
theorem trace_affineMatrix_rotation (θ : ℝ) :
    (affineMatrix (2 * θ * Complex.I) 0 : Matrix (Fin 2) (Fin 2) ℂ).trace =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
  have h : (2 * (θ : ℂ) * Complex.I) / 2 = θ * Complex.I := by ring
  rw [trace_affineMatrix, h, ← neg_mul, ← Complex.two_cos]
  push_cast
  rfl

/-- **Lemma 5.2, elliptic case.** A Möbius transformation is conjugate in `PSL(2, ℂ)` to a
rotation `z ↦ exp (2 θ i) z` other than the identity exactly when the trace of its matrix is a
real number of absolute value less than `2`. -/
theorem exists_moebius_eq_conj_rotation_iff (B : SpecialLinearGroup (Fin 2) ℂ) :
    (∃ θ : ℝ, Complex.exp (2 * θ * Complex.I) ≠ 1 ∧ ∃ A : SpecialLinearGroup (Fin 2) ℂ,
        moebius B =
          moebius A * moebius (affineMatrix (2 * θ * Complex.I) 0) * (moebius A)⁻¹) ↔
      (B : Matrix (Fin 2) (Fin 2) ℂ).trace.im = 0 ∧
        |(B : Matrix (Fin 2) (Fin 2) ℂ).trace.re| < 2 := by
  constructor
  · rintro ⟨θ, hθ, A, hA⟩
    have hs : Real.sin θ ≠ 0 := fun h => hθ ((exp_two_mul_I_eq_one_iff θ).2 h)
    have hc : |2 * Real.cos θ| < 2 := by
      have h1 := Real.sin_sq_add_cos_sq θ
      have h2 := mul_self_pos.2 hs
      exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
    have h := trace_eq_or_of_moebius_eq_conj hA
    rw [trace_affineMatrix_rotation] at h
    rcases h with h | h
    · rw [h]
      exact ⟨Complex.ofReal_im _, by rwa [Complex.ofReal_re]⟩
    · rw [h]
      exact ⟨by rw [Complex.neg_im, Complex.ofReal_im, neg_zero],
        by rwa [Complex.neg_re, Complex.ofReal_re, abs_neg]⟩
  · rintro ⟨him, hre⟩
    obtain ⟨hre1, hre2⟩ := abs_lt.1 hre
    set t := (B : Matrix (Fin 2) (Fin 2) ℂ).trace with ht
    have hcos : Real.cos (Real.arccos (t.re / 2)) = t.re / 2 :=
      Real.cos_arccos (by linarith) (by linarith)
    have hs : Real.sin (Real.arccos (t.re / 2)) ≠ 0 := by
      intro h0
      have h1 := Real.sin_sq_add_cos_sq (Real.arccos (t.re / 2))
      rw [h0, hcos] at h1
      nlinarith
    have htr : (affineMatrix (2 * (Real.arccos (t.re / 2) : ℝ) * Complex.I) 0 :
        Matrix (Fin 2) (Fin 2) ℂ).trace = t := by
      rw [trace_affineMatrix_rotation, hcos]
      refine Complex.ext ?_ ?_
      · rw [Complex.ofReal_re]
        ring
      · rw [Complex.ofReal_im, him]
    have hexp : Complex.exp (2 * (Real.arccos (t.re / 2) : ℝ) * Complex.I) ≠ 1 := fun h =>
      hs ((exp_two_mul_I_eq_one_iff _).1 h)
    have hB : moebius B ≠ 1 := by
      refine moebius_ne_one_of_trace_ne (fun h => ?_) (fun h => ?_)
      · rw [ht, h] at hre2
        simp at hre2
      · rw [ht, h] at hre1
        simp at hre1
    exact ⟨_, hexp, exists_moebius_eq_conj_of_trace_eq (moebius_affineMatrix_ne_one hexp) hB
      (Or.inl htr.symm)⟩

/-- If `ζ w = 1` and `|ζ| > 1`, then `ζ + w` is not a real number of absolute value at most
`2`. -/
theorem not_im_eq_zero_and_abs_re_le_of_mul_eq_one {ζ w : ℂ} (h : ζ * w = 1)
    (hζ : 1 < Complex.normSq ζ) : ¬((ζ + w).im = 0 ∧ |(ζ + w).re| ≤ 2) := by
  rintro ⟨him, hre⟩
  obtain ⟨hre1, hre2⟩ := abs_le.1 hre
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  rw [Complex.normSq_apply] at hζ
  simp only [Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.add_re,
    Complex.add_im] at h1 h2 him hre1 hre2
  have hq : w.im = -ζ.im := by linarith
  rw [hq] at h1 h2
  have h0 : ζ.im * (w.re - ζ.re) = 0 := by linarith
  rcases mul_eq_zero.1 h0 with hy | hpx
  · rw [hy] at h1 hζ
    have h3 : (ζ.re - w.re) ^ 2 ≤ 0 := by nlinarith
    have h4 : ζ.re - w.re = 0 := by
      have h5 : (ζ.re - w.re) ^ 2 = 0 := le_antisymm h3 (sq_nonneg _)
      exact pow_eq_zero_iff two_ne_zero |>.1 h5
    have h6 : w.re = ζ.re := by linarith
    rw [h6] at h1
    nlinarith
  · have h6 : w.re = ζ.re := by linarith
    rw [h6] at h1
    nlinarith

/-- Every complex number that is not a real number of absolute value at most `2` is `ζ + w`
for two complex numbers with `ζ w = 1` and `|ζ| > 1`. -/
theorem exists_mul_eq_one_and_add_eq {t : ℂ} (ht : ¬(t.im = 0 ∧ |t.re| ≤ 2)) :
    ∃ ζ w : ℂ, ζ * w = 1 ∧ ζ + w = t ∧ 1 < ‖ζ‖ := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (t ^ 2 - 4)
  have h12 : (t + s) / 2 * ((t - s) / 2) = 1 := by linear_combination (1 / 4 : ℂ) * hs
  have hsum : (t + s) / 2 + (t - s) / 2 = t := by ring
  have hnorm : ‖(t + s) / 2‖ * ‖(t - s) / 2‖ = 1 := by rw [← norm_mul, h12, norm_one]
  rcases lt_trichotomy ‖(t + s) / 2‖ 1 with hlt | heq | hgt
  · refine ⟨(t - s) / 2, (t + s) / 2, by rw [mul_comm, h12], by rw [add_comm, hsum], ?_⟩
    have h0 : 0 < ‖(t + s) / 2‖ := by
      rcases (norm_nonneg ((t + s) / 2)).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul] at hnorm
        exact absurd hnorm zero_ne_one
      · exact h0
    by_contra hle
    have hle' : ‖(t - s) / 2‖ ≤ 1 := not_lt.1 hle
    nlinarith
  · exfalso
    have hconj : (t - s) / 2 = (starRingEnd ℂ) ((t + s) / 2) := by
      have h0 : (t + s) / 2 ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at heq
        exact zero_ne_one heq
      refine mul_left_cancel₀ h0 ?_
      rw [h12, Complex.mul_conj, Complex.normSq_eq_norm_sq, heq]
      norm_num
    have ht2 : t = ((2 * ((t + s) / 2).re : ℝ) : ℂ) := by
      rw [← Complex.add_conj, ← hconj, hsum]
    refine ht ⟨?_, ?_⟩
    · rw [ht2, Complex.ofReal_im]
    · rw [ht2, Complex.ofReal_re, abs_mul, abs_two]
      have := Complex.abs_re_le_norm ((t + s) / 2)
      rw [heq] at this
      linarith
  · exact ⟨(t + s) / 2, (t - s) / 2, h12, hsum, hgt⟩

/-- **Lemma 5.2, loxodromic case.** A Möbius transformation is conjugate in `PSL(2, ℂ)` to a map
`z ↦ exp u * z` with `re u > 0`, that is, to `z ↦ ζ² z` with `ζ = exp (u / 2)` of absolute value
greater than `1`, exactly when the trace of its matrix is not a real number of absolute value
at most `2`. -/
theorem exists_moebius_eq_conj_dilation_iff (B : SpecialLinearGroup (Fin 2) ℂ) :
    (∃ u : ℂ, 0 < u.re ∧ ∃ A : SpecialLinearGroup (Fin 2) ℂ,
        moebius B = moebius A * moebius (affineMatrix u 0) * (moebius A)⁻¹) ↔
      ¬((B : Matrix (Fin 2) (Fin 2) ℂ).trace.im = 0 ∧
        |(B : Matrix (Fin 2) (Fin 2) ℂ).trace.re| ≤ 2) := by
  constructor
  · rintro ⟨u, hu, A, hA⟩
    have hmul : Complex.exp (u / 2) * Complex.exp (-(u / 2)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hnorm : 1 < Complex.normSq (Complex.exp (u / 2)) := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
      have h1 : 1 < Real.exp (u / 2).re := by
        rw [Real.one_lt_exp_iff]
        simp
        linarith
      nlinarith
    have hnot := not_im_eq_zero_and_abs_re_le_of_mul_eq_one hmul hnorm
    have h := trace_eq_or_of_moebius_eq_conj hA
    rw [trace_affineMatrix] at h
    rcases h with h | h
    · rwa [h]
    · rw [h, Complex.neg_im, Complex.neg_re, abs_neg, neg_eq_zero]
      exact hnot
  · intro ht
    obtain ⟨ζ, w, hζw, hsum, hζ⟩ := exists_mul_eq_one_and_add_eq ht
    have hζ0 : ζ ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hζ
      linarith
    have hexp : Complex.exp (2 * Complex.log ζ / 2) = ζ := by
      rw [mul_div_cancel_left₀ _ two_ne_zero, Complex.exp_log hζ0]
    have hexp' : Complex.exp (-(2 * Complex.log ζ / 2)) = w := by
      rw [Complex.exp_neg, hexp]
      exact (eq_inv_of_mul_eq_one_right hζw).symm
    have hre : 0 < (2 * Complex.log ζ).re := by
      rw [Complex.mul_re, Complex.log_re]
      simp
      exact Real.log_pos hζ
    have hu1 : Complex.exp (2 * Complex.log ζ) ≠ 1 := by
      intro h1
      have h2 := congrArg norm h1
      rw [Complex.norm_exp, norm_one] at h2
      have h3 := Real.one_lt_exp_iff.2 hre
      linarith
    have htr : (affineMatrix (2 * Complex.log ζ) 0 : Matrix (Fin 2) (Fin 2) ℂ).trace =
        (B : Matrix (Fin 2) (Fin 2) ℂ).trace := by
      rw [trace_affineMatrix, hexp, hexp', hsum]
    have hB : moebius B ≠ 1 := by
      refine moebius_ne_one_of_trace_ne (fun h => ht ?_) (fun h => ht ?_)
      · rw [h]
        simp
      · rw [h]
        simp
    exact ⟨_, hre, exists_moebius_eq_conj_of_trace_eq (moebius_affineMatrix_ne_one hu1) hB
      (Or.inl htr.symm)⟩

end Hyperbolic
