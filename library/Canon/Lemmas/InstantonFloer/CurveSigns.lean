/-
The orientations of a complex curve in an almost complex manifold of real dimension four.
-/
import Canon.Lemmas.InstantonFloer.CoverFrame

/-!
# The signs of a complex curve

An almost complex structure that induces the orientation turns the vectors of a complex curve and of
its normal planes to the same side of a positive coframe.  This still holds when the structure is
brought to a vector field that is tangent to the curve.

## Main results

* `exists_surfaceCoframe_sign`
-/

open Matrix
open scoped Quaternion

noncomputable section

namespace SingularInstanton

/-- A complex structure of a plane turns all vectors in the same direction. -/
theorem pos_of_mul_self {a b c d σ : ℝ} (h1 : a * a + b * c = -1) (h2 : c * a + d * c = 0)
    (hσ : σ * σ = 1) (hc : 0 < σ * c) {y z : ℝ} (h : y ≠ 0 ∨ z ≠ 0) :
    0 < σ * (y * (c * y + d * z) - z * (a * y + b * z)) := by
  have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hc
  have hd : d = -a := by
    have : c * (a + d) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left hc0]
  refine pos_of_mul_pos_right (a := σ * c) ?_ hc.le
  have h3 : σ * c * (σ * (y * (c * y + d * z) - z * (a * y + b * z))) =
      (c * y - a * z) ^ 2 + z ^ 2 := by
    rw [hd]
    linear_combination (c * (c * y ^ 2 - 2 * a * y * z - b * z ^ 2)) * hσ - z ^ 2 * h1
  rw [h3]
  obtain rfl | hz := eq_or_ne z 0
  · have h4 : y ≠ 0 := h.resolve_right fun h => h rfl
    rw [mul_zero, sub_zero]
    positivity
  · positivity

/-- **The orientations of a complex curve** and of its normal planes. -/
theorem exists_sign_of_mul_self {N : Matrix (Fin 4) (Fin 4) ℝ} (hN : N * N = -1)
    (h0 : ∀ i j : Fin 4, i.val / 2 = 1 → j.val / 2 = 0 → N i j = 0)
    (hp : ∀ x y : Fin 4 → ℝ, 0 ≤ (Matrix.of ![x, N *ᵥ x, y, N *ᵥ y]).det) :
    ∃ σ : ℝ, σ * σ = 1 ∧
      (∀ y z, y ≠ 0 ∨ z ≠ 0 →
        0 < σ * (y * (N 1 0 * y + N 1 1 * z) - z * (N 0 0 * y + N 0 1 * z))) ∧
      ∀ y z, 0 ≤ σ * (y * (N 3 2 * y + N 3 3 * z) - z * (N 2 2 * y + N 2 3 * z)) := by
  have e1 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  have h20 := h0 2 0 rfl rfl
  have h21 := h0 2 1 rfl rfl
  have h30 := h0 3 0 rfl rfl
  have h31 := h0 3 1 rfl rfl
  have hp1 := hp (Pi.single 0 1) (Pi.single 2 1)
  have hN1 (i j : Fin 4) := congrFun (congrFun hN i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_four] at hN1
  have n00 := hN1 0 0
  have n01 := hN1 0 1
  have n10 := hN1 1 0
  have n11 := hN1 1 1
  have n22 := hN1 2 2
  have n23 := hN1 2 3
  have n32 := hN1 3 2
  have n33 := hN1 3 3
  simp [h20, h21, h30, h31] at n00 n01 n10 n11 n22 n23 n32 n33
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, h20, h30] at hp1
  have hc : N 1 0 ≠ 0 := fun h => by
    rw [h, mul_zero, add_zero] at n00
    linarith [mul_self_nonneg (N 0 0)]
  have hc' : N 3 2 ≠ 0 := fun h => by
    rw [h, mul_zero, add_zero] at n22
    linarith [mul_self_nonneg (N 2 2)]
  have h1 (σ : ℝ) (hσ : σ * σ = 1) (h2 : 0 < σ * N 1 0) (h3 : 0 < σ * N 3 2) :
      ∃ σ : ℝ, σ * σ = 1 ∧
        (∀ y z, y ≠ 0 ∨ z ≠ 0 →
          0 < σ * (y * (N 1 0 * y + N 1 1 * z) - z * (N 0 0 * y + N 0 1 * z))) ∧
        ∀ y z, 0 ≤ σ * (y * (N 3 2 * y + N 3 3 * z) - z * (N 2 2 * y + N 2 3 * z)) := by
    refine ⟨σ, hσ, fun y z => pos_of_mul_self n00 n10 hσ h2, fun y z => ?_⟩
    by_cases h : y ≠ 0 ∨ z ≠ 0
    · exact (pos_of_mul_self n22 n32 hσ h3 h).le
    · obtain ⟨rfl, rfl⟩ := by simpa using h
      simp
  obtain h2 | h2 := hc.lt_or_gt
  · have h3 : N 3 2 < 0 := hc'.lt_of_le (by nlinarith)
    exact h1 (-1) (by norm_num) (by linarith) (by linarith)
  · have h3 : 0 < N 3 2 := hc'.symm.lt_of_le (by nlinarith)
    exact h1 1 (by norm_num) (by linarith) (by linarith)

variable {S U : Set (ℝ × ℍ[ℝ])} {s₀ : Fin 4 → ℝ} {ζ : ℝ → ℍ[ℝ] → ℂ} {p₀ : ℝ × ℍ[ℝ]}

/-- A functional that does not vanish on the tangent plane of the surface belongs to a positive
coframe. -/
theorem exists_det_surfaceCoframe_pos (hζ : IsSurfaceFunctionOn S U ζ) (hp₀ : p₀ ∈ S ∩ U)
    {e : Fin 4 → ℝ} (he : surfaceDeriv ζ p₀ e = 0) (hs : s₀ ⬝ᵥ e ≠ 0) :
    ∃ s₁, 0 < (surfaceCoframe s₀ s₁ ζ p₀).det := by
  let r (c : Fin 4 → ℝ) : Fin 4 → ℝ := surfaceCoframe s₀ c ζ p₀ 2
  let r' (c : Fin 4 → ℝ) : Fin 4 → ℝ := surfaceCoframe s₀ c ζ p₀ 3
  have hr (c : Fin 4 → ℝ) : r 0 ⬝ᵥ c = (surfaceDeriv ζ p₀ c).re :=
    congrFun (surfaceCoframe_mulVec c) 2
  have hr' (c : Fin 4 → ℝ) : r' 0 ⬝ᵥ c = (surfaceDeriv ζ p₀ c).im :=
    congrFun (surfaceCoframe_mulVec c) 3
  obtain ⟨m, hm⟩ := hζ.2.2.2 p₀ hp₀ 1
  obtain ⟨n, hn⟩ := hζ.2.2.2 p₀ hp₀ Complex.I
  have h1 : LinearIndependent ℝ ![s₀, r 0, r' 0] := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    have h2 (c : Fin 4 → ℝ) : g 0 * (s₀ ⬝ᵥ c) + g 1 * (surfaceDeriv ζ p₀ c).re +
        g 2 * (surfaceDeriv ζ p₀ c).im = 0 := by
      have := congrArg (· ⬝ᵥ c) hg
      simpa [Fin.sum_univ_three, add_dotProduct, smul_dotProduct, hr, hr'] using this
    have h3 : g 0 = 0 := by simpa [he, hs] using h2 e
    have h4 : g 1 = 0 := by simpa [hm, h3] using h2 m
    have h5 : g 2 = 0 := by simpa [hn, h3] using h2 n
    intro i
    fin_cases i <;> assumption
  obtain ⟨s₁, hs₁⟩ := exists_linearIndependent_cons_of_lt_finrank h1 (by simp)
  have h2 : (surfaceCoframe s₀ s₁ ζ p₀).det ≠ 0 := by
    have h3 : (surfaceCoframe s₀ s₁ ζ p₀).row =
        Fin.cons s₁ ![s₀, r 0, r' 0] ∘ Equiv.swap (0 : Fin 4) 1 := by
      ext i : 1
      fin_cases i <;> rfl
    refine ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_rows_iff_isUnit.1 ?_)).ne_zero
    rw [h3]
    exact hs₁.comp _ (Equiv.injective _)
  obtain h3 | h3 := h2.lt_or_gt
  · refine ⟨-s₁, ?_⟩
    have h4 : surfaceCoframe s₀ (-s₁) ζ p₀ =
        diagonal ![1, -1, 1, 1] * surfaceCoframe s₀ s₁ ζ p₀ := by
      ext i j
      rw [diagonal_mul]
      fin_cases i <;> simp [surfaceCoframe]
    rw [h4, det_mul, det_diagonal]
    simpa [Fin.prod_univ_four] using h3
  · exact ⟨s₁, h3⟩

/-- The matrix of an almost complex structure in a coframe of a complex curve. -/
theorem exists_sign_conj {F J : Matrix (Fin 4) (Fin 4) ℝ} (hF : 0 < F.det) (hJ : J * J = -1)
    (hp : IsPositive J)
    (h0 : ∀ i j : Fin 4, i.val / 2 = 1 → j.val / 2 = 0 → (F * J * F⁻¹) i j = 0) :
    ∃ σ : ℝ, σ * σ = 1 ∧
      (∀ y z, y ≠ 0 ∨ z ≠ 0 → 0 < σ * (y * ((F * J * F⁻¹) 1 0 * y + (F * J * F⁻¹) 1 1 * z) -
        z * ((F * J * F⁻¹) 0 0 * y + (F * J * F⁻¹) 0 1 * z))) ∧
      ∀ y z, 0 ≤ σ * (y * ((F * J * F⁻¹) 3 2 * y + (F * J * F⁻¹) 3 3 * z) -
        z * ((F * J * F⁻¹) 2 2 * y + (F * J * F⁻¹) 2 3 * z)) := by
  have hu := hF.ne'.isUnit
  have h1 : F⁻¹⁻¹ = F := Matrix.nonsing_inv_nonsing_inv _ hu
  have h2 : F⁻¹.det ≠ 0 := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hF.ne'
  have h3 := changeBasis_mul_self h2 hJ
  rw [h1] at h3
  refine exists_sign_of_mul_self h3 h0 fun x y => ?_
  have h4 : Matrix.of ![x, (F * J * F⁻¹) *ᵥ x, y, (F * J * F⁻¹) *ᵥ y] =
      Matrix.of ![F⁻¹ *ᵥ x, J *ᵥ (F⁻¹ *ᵥ x), F⁻¹ *ᵥ y, J *ᵥ (F⁻¹ *ᵥ y)] * Fᵀ := by
    have h5 (a b c d : Fin 4 → ℝ) : Matrix.of ![a, b, c, d] * Fᵀ =
        Matrix.of ![F *ᵥ a, F *ᵥ b, F *ᵥ c, F *ᵥ d] := by
      ext i j
      fin_cases i <;> simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
    rw [h5]
    simp [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu]
  rw [h4, det_mul, det_transpose]
  exact mul_nonneg (hp.det_planes_nonneg hJ _ _) hF.le

/-- The signs of a multiple of an almost complex structure plus an endomorphism that carries the
first vector to a multiple of the second one. -/
theorem sign_smul_add_single {N : Matrix (Fin 4) (Fin 4) ℝ} {σ a m : ℝ}
    (h1 : ∀ y z, y ≠ 0 ∨ z ≠ 0 →
      0 < σ * (y * (N 1 0 * y + N 1 1 * z) - z * (N 0 0 * y + N 0 1 * z)))
    (h2 : ∀ y z, 0 ≤ σ * (y * (N 3 2 * y + N 3 3 * z) - z * (N 2 2 * y + N 2 3 * z)))
    (ha : 0 ≤ a) (hm : 0 ≤ σ * m) (ham : 0 < a ∨ 0 < σ * m) {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : a • N + Matrix.single 1 0 m = M) :
    (∀ y z, 0 ≤ σ * (y * (M 1 0 * y + M 1 1 * z) - z * (M 0 0 * y + M 0 1 * z))) ∧
      (∀ y z, y ≠ 0 → 0 < σ * (y * (M 1 0 * y + M 1 1 * z) - z * (M 0 0 * y + M 0 1 * z))) ∧
      ∀ y z, 0 ≤ σ * (y * (M 3 2 * y + M 3 3 * z) - z * (M 2 2 * y + M 2 3 * z)) := by
  have h3 (y z : ℝ) : σ * (y * (M 1 0 * y + M 1 1 * z) - z * (M 0 0 * y + M 0 1 * z)) =
      a * (σ * (y * (N 1 0 * y + N 1 1 * z) - z * (N 0 0 * y + N 0 1 * z))) + σ * m * y ^ 2 := by
    subst hM
    simp
    ring
  have h4 (y z : ℝ) : σ * (y * (M 3 2 * y + M 3 3 * z) - z * (M 2 2 * y + M 2 3 * z)) =
      a * (σ * (y * (N 3 2 * y + N 3 3 * z) - z * (N 2 2 * y + N 2 3 * z))) := by
    subst hM
    simp
    ring
  have h5 (y z : ℝ) :
      0 ≤ σ * (y * (N 1 0 * y + N 1 1 * z) - z * (N 0 0 * y + N 0 1 * z)) := by
    by_cases h : y ≠ 0 ∨ z ≠ 0
    · exact (h1 y z h).le
    · obtain ⟨rfl, rfl⟩ := by simpa using h
      simp
  refine ⟨fun y z => ?_, fun y z hy => ?_, fun y z => ?_⟩
  · rw [h3]
    exact add_nonneg (mul_nonneg ha (h5 y z)) (by positivity)
  · rw [h3]
    obtain h | h := ham
    · exact add_pos_of_pos_of_nonneg (mul_pos h (h1 y z (.inl hy))) (by positivity)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (h5 y z)) (by positivity)
  · rw [h4]
    exact mul_nonneg ha (h2 y z)

/-- A field that is the part of `J(∂/∂t)` tangent to the sphere is tangent to each complex curve to
which the time is tangent. -/
theorem surfaceDeriv_vecCons {J : Matrix (Fin 4) (Fin 4) ℝ}
    (h0 : surfaceDeriv ζ p₀ (Pi.single 0 1) = 0)
    (h1 : surfaceDeriv ζ p₀ (J *ᵥ Pi.single 0 1) = 0) {v : Fin 3 → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hv : ∀ k : Fin 3, J k.succ 0 = r * v k) : surfaceDeriv ζ p₀ (vecCons 0 v) = 0 := by
  rw [mulVec_single_zero hv, surfaceDeriv_add_right, surfaceDeriv_smul_right,
    surfaceDeriv_smul_right, h0, smul_zero, zero_add, smul_eq_zero] at h1
  exact h1.resolve_left hr

/-- **The signs of a complex curve** for an almost complex structure that is brought to a vector
field. -/
theorem exists_surfaceCoframe_sign (hζ : IsSurfaceFunctionOn S U ζ) (hp₀ : p₀ ∈ S ∩ U)
    {J : Matrix (Fin 4) (Fin 4) ℝ} (hJ : J * J = -1) (hp : IsPositive J)
    (hT : ∀ c, surfaceDeriv ζ p₀ c = 0 → surfaceDeriv ζ p₀ (J *ᵥ c) = 0) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : 0 < a + b) {v : Fin 3 → ℝ}
    (hv : b ≠ 0 → surfaceDeriv ζ p₀ (Pi.single 0 1) = 0 ∧
      ∃ r > 0, ∀ k : Fin 3, J k.succ 0 = r * v k) :
    ∃ (s₀ s₁ : Fin 4 → ℝ) (σ : ℝ), 0 < (surfaceCoframe s₀ s₁ ζ p₀).det ∧ σ * σ = 1 ∧
      ∀ M, surfaceCoframe s₀ s₁ ζ p₀ * (a • J + b • timeTo v) * (surfaceCoframe s₀ s₁ ζ p₀)⁻¹ = M →
        (∀ y z, 0 ≤ σ * (y * (M 1 0 * y + M 1 1 * z) - z * (M 0 0 * y + M 0 1 * z))) ∧
        (∀ y z, y ≠ 0 → 0 < σ * (y * (M 1 0 * y + M 1 1 * z) - z * (M 0 0 * y + M 0 1 * z))) ∧
        ∀ y z, 0 ≤ σ * (y * (M 3 2 * y + M 3 3 * z) - z * (M 2 2 * y + M 2 3 * z)) := by
  by_cases hb0 : b = 0
  · subst hb0
    have ha' : 0 < a := by simpa using hab
    obtain ⟨c, hc, h1, h2⟩ := exists_dotProduct_eq_zero
      (surfaceCoframe 0 0 ζ p₀ 2) (surfaceCoframe 0 0 ζ p₀ 3)
    have h3 : surfaceDeriv ζ p₀ c = 0 := by
      have h4 := surfaceCoframe_mulVec (s₀ := 0) (s₁ := 0) (ζ := ζ) (p := p₀) c
      exact Complex.ext ((congrFun h4 2).symm.trans h1) ((congrFun h4 3).symm.trans h2)
    obtain ⟨s₁, hs₁⟩ := exists_det_surfaceCoframe_pos hζ hp₀ h3 (by simpa using hc : c ⬝ᵥ c ≠ 0)
    obtain ⟨σ, hσ, h4, h5⟩ := exists_sign_conj hs₁ hJ hp fun i j =>
      surfaceCoframe_conj_apply hs₁.ne' hT
    refine ⟨c, s₁, σ, hs₁, hσ, fun M hM => ?_⟩
    refine sign_smul_add_single h4 h5 ha (m := 0) (by simp) (.inl ha') ?_
    rw [← hM]
    simp
  · obtain ⟨h1, r, hr, h2⟩ := hv hb0
    have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    obtain ⟨s₁, hs₁⟩ := exists_det_surfaceCoframe_pos (s₀ := Pi.single 0 1) hζ hp₀ h1 (by simp)
    obtain ⟨σ, hσ, h4, h5⟩ := exists_sign_conj hs₁ hJ hp fun i j =>
      surfaceCoframe_conj_apply hs₁.ne' hT
    set F := surfaceCoframe (Pi.single 0 1) s₁ ζ p₀ with hF
    have h3 := mulVec_single_zero h2
    have h7 : F *ᵥ vecCons 0 v = ![0, s₁ ⬝ᵥ vecCons 0 v, 0, 0] := by
      rw [hF, surfaceCoframe_mulVec, surfaceDeriv_vecCons h1 (hT _ h1) hr.ne' h2]
      simp
    have h8 : Pi.single 0 1 ᵥ* F⁻¹ = Pi.single 0 1 := by
      have h9 : Pi.single 0 1 ᵥ* F = Pi.single 0 1 := by
        rw [single_one_vecMul]
        rfl
      conv_lhs => rw [← h9]
      rw [vecMul_vecMul, Matrix.mul_nonsing_inv _ hs₁.ne'.isUnit, vecMul_one]
    generalize s₁ ⬝ᵥ vecCons 0 v = m at h7
    have h9 : 0 < σ * m := by
      have h10 : F *ᵥ Pi.single 0 1 = ![1, s₁ 0, 0, 0] := by
        rw [hF, surfaceCoframe_mulVec, h1]
        simp
      have h11 : (F * J * F⁻¹) *ᵥ ![1, s₁ 0, 0, 0] = ![J 0 0, J 0 0 * s₁ 0 + r * m, 0, 0] := by
        rw [← h10, mulVec_mulVec, Matrix.nonsing_inv_mul_cancel_right _ _ hs₁.ne'.isUnit,
          ← mulVec_mulVec, h3, mulVec_add, mulVec_smul, mulVec_smul, h7, h10]
        simp
      have h12 := congrFun h11 0
      have h13 := congrFun h11 1
      have h14 := h4 1 (s₁ 0) (.inl one_ne_zero)
      simp [mulVec, dotProduct, Fin.sum_univ_four] at h12 h13
      rw [mul_one, mul_one, h12, h13] at h14
      nlinarith
    refine ⟨_, s₁, σ, hs₁, hσ, fun M hM => ?_⟩
    refine sign_smul_add_single h4 h5 ha (m := b * m) ?_ (.inr ?_) ?_
    · rw [mul_left_comm]
      exact (mul_pos hb' h9).le
    · rw [mul_left_comm]
      exact mul_pos hb' h9
    · rw [← hM, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, timeTo, mul_vecMulVec, vecMulVec_mul, h7, h8]
      congr 1
      ext i j
      rw [Matrix.smul_apply, vecMulVec_apply, Matrix.single_apply]
      fin_cases i <;> fin_cases j <;> simp

end SingularInstanton
