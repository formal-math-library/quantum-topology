/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Model.Circle
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Model.PingPong

/-!
# The symmetric polygon model in `PSL₂(ℝ)`

On the circle of `8 n` steps the rotation by four steps, its product with the half turn of the
side and the half turn of the axis satisfy the axioms of `CircleModel`.  The band is the arc
between the steps `1` and `3`: they are the repelling and the attracting fixed points of the
translation, with eigenvectors `quarterVec n 1` and `quarterVec n 3`.

## Main definitions

* `GarsideBaxter.HigherTeichmuller.axisShift`: the translation along the band.
* `GarsideBaxter.HigherTeichmuller.quarterModel`: the model.
-/

open Matrix FockGoncharov Projectivization Set GarsideBaxter.Anosov
open scoped MatrixGroups LinearAlgebra.Projectivization Pointwise

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

/-- Minus the identity is trivial in `PSL₂(ℝ)`. -/
theorem coe_neg_one : ((-1 : SL(2, ℝ)) : PSL(2, ℝ)) = 1 :=
  (QuotientGroup.eq_one_iff _).2 <| Matrix.SpecialLinearGroup.mem_center_iff.2
    ⟨-1, by norm_num, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- A matrix of determinant one is `-1` when it negates two independent vectors. -/
theorem eq_neg_one_of_mulVec {A : SL(2, ℝ)} {v w : Fin 2 → ℝ}
    (hd : crossValue v w ≠ 0) (hv : (A : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = -v)
    (hw : (A : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w = -w) : A = -1 := by
  have v0 := congrFun hv 0
  have v1 := congrFun hv 1
  have w0 := congrFun hw 0
  have w1 := congrFun hw 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.neg_apply] at v0 v1 w0 w1
  simp only [crossValue] at hd
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]
  refine mul_right_cancel₀ hd ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.neg_apply, Matrix.one_apply, Fin.isValue,
      zero_ne_one, one_ne_zero, if_true, if_false, neg_zero, zero_mul]
  · linear_combination (w 1) * v0 - (v 1) * w0
  · linear_combination (-(w 0)) * v0 + (v 0) * w0
  · linear_combination (w 1) * v1 - (v 1) * w1
  · linear_combination (-(w 0)) * v1 + (v 0) * w1

variable {n : ℕ}

/-! ### Eigenvectors -/

/-- The translation along the band, in `SL₂(ℝ)`. -/
def axisShift (n : ℕ) : SL(2, ℝ) :=
  turn n 4 * sideFlip n

/-- The eigenvalue of `axisShift` at the step `3`. -/
def axisFactor (n : ℕ) : ℝ :=
  Real.sin (3 * step n) / (Real.exp (sideScale n) * Real.cos (step n))

/-- The half turn of a side on the vectors over steps one and three. -/
theorem sideFlip_mulVec [NeZero n] {c d : ℝ} (hcd : c = 1 ∧ d = 3 ∨ c = 3 ∧ d = 1) :
    (sideFlip n : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ quarterVec n c =
      (Real.sin (c * step n) / (Real.exp (sideScale n) * Real.cos (d * step n))) •
        quarterVec n (-d) := by
  have hc := (sin_cos_step_ne_zero (n := n) (c := c) (by tauto)).2.1
  have hd := (sin_cos_step_ne_zero (n := n) (c := d) (by tauto)).2.1
  have hσ := (Real.exp_pos (sideScale n)).ne'
  have hsq : Real.exp (sideScale n) * Real.exp (sideScale n) =
      Real.tan (c * step n) * Real.tan (d * step n) := by
    rw [← Real.exp_add, ← two_mul, exp_sideScale]
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [one_mul]
    exact mul_comm _ _
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_mul_div_comm,
    eq_div_iff (mul_ne_zero hc hd)] at hsq
  refine funext fun i => ?_
  fin_cases i
  · simp [sideFlip, scaleFlip, quarterVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      neg_mul, Real.exp_neg]
    generalize c * step n = γ at *
    generalize d * step n = δ at *
    field_simp
    linear_combination hsq
  · simp [sideFlip, scaleFlip, quarterVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      neg_mul, Real.exp_neg]
    generalize c * step n = γ at *
    generalize d * step n = δ at *
    field_simp

/-- The vector over step `3` is expanded by the translation along the axis. -/
theorem axisShift_mulVec_three [NeZero n] :
    (axisShift n : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ quarterVec n 3 =
      axisFactor n • quarterVec n 3 := by
  rw [axisShift, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
    sideFlip_mulVec (Or.inr ⟨rfl, rfl⟩), Matrix.mulVec_smul, turn_mulVec, axisFactor, one_mul]
  norm_num

/-- The vector over step `1` is contracted by the translation along the axis. -/
theorem axisShift_mulVec_one [NeZero n] :
    (axisShift n : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ quarterVec n 1 =
      (axisFactor n)⁻¹ • quarterVec n 1 := by
  have hsq : (axisFactor n)⁻¹ =
      Real.sin (1 * step n) / (Real.exp (sideScale n) * Real.cos (3 * step n)) := by
    obtain ⟨hs, hc, -⟩ := sin_cos_step_ne_zero (n := n) (c := 1) (Or.inl rfl)
    obtain ⟨hs', hc', -⟩ := sin_cos_step_ne_zero (n := n) (c := 3) (Or.inr rfl)
    rw [one_mul] at hs hc ⊢
    have hσ := (Real.exp_pos (sideScale n)).ne'
    have h := exp_sideScale (n := n)
    rw [two_mul, Real.exp_add, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
      div_mul_div_comm, eq_div_iff (mul_ne_zero hc hc')] at h
    rw [axisFactor, inv_div, div_eq_div_iff hs' (mul_ne_zero hσ hc')]
    linear_combination h
  rw [axisShift, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
    sideFlip_mulVec (Or.inl ⟨rfl, rfl⟩), Matrix.mulVec_smul, turn_mulVec, hsq]
  norm_num

/-- The translation along the axis expands by a factor greater than one. -/
theorem one_lt_axisFactor (hn : 2 ≤ n) : 1 < axisFactor n := by
  have : NeZero n := ⟨by omega⟩
  have hθ := step_pos (n := n)
  have h6 : 6 * step n < Real.pi / 2 := by
    rw [← period_mul_step (n := n)]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hlt : Real.sin (2 * step n) < Real.sin (2 * (3 * step n)) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  rw [Real.sin_two_mul, Real.sin_two_mul] at hlt
  obtain ⟨-, hc, -⟩ := sin_cos_step_ne_zero (n := n) (c := 1) (Or.inl rfl)
  have hc₁ : 0 < Real.cos (step n) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc₃ : 0 < Real.cos (3 * step n) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hs₁ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith)
  have hs₃ := Real.sin_pos_of_pos_of_lt_pi (show 0 < 3 * step n by linarith) (by linarith)
  rw [axisFactor, one_lt_div (mul_pos (Real.exp_pos _) hc₁)]
  refine lt_of_pow_lt_pow_left₀ 2 hs₃.le ?_
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add, ← two_mul, exp_sideScale,
    Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_mul_div_comm, div_mul_eq_mul_div,
    div_lt_iff₀ (mul_pos hc₁ hc₃)]
  nlinarith [mul_lt_mul_of_pos_left hlt (mul_pos hs₃ hc₁)]

/-- The half turn of the axis takes the vector over step `1` to minus that over step `3`. -/
theorem axisFlip_mulVec_one [NeZero n] :
    (axisFlip n : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ quarterVec n 1 = -quarterVec n 3 := by
  have ht := Real.tan_mul_cos (show Real.cos (step n) ≠ 0 by
    simpa using (sin_cos_step_ne_zero (n := n) (c := 1) (Or.inl rfl)).2.1)
  have h : (scaleFlip (Real.log (Real.tan (step n))) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
      quarterVec n (1 + -2) = -quarterVec n 1 := by
    have h0 := (tan_mul_step_pos (n := n)).1
    refine funext fun i => ?_
    fin_cases i
    · simp [scaleFlip, quarterVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Real.exp_log h0, Real.exp_neg]
      norm_num [ht]
    · simp [scaleFlip, quarterVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Real.exp_log h0, Real.exp_neg]
      norm_num
      have hs := (sin_cos_step_ne_zero (n := n) (c := 1) (Or.inl rfl)).1
      rw [one_mul] at hs
      rw [Real.cot_eq_cos_div_sin, div_mul_cancel₀ _ hs]
  rw [axisFlip, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, turn_mulVec, h, Matrix.mulVec_neg,
    turn_mulVec]
  norm_num

/-- The half turn of the axis takes the vector over step `3` to that over step `1`. -/
theorem axisFlip_mulVec_three [NeZero n] :
    (axisFlip n : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ quarterVec n 3 = quarterVec n 1 := by
  have h := congrArg ((axisFlip n : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ·) (axisFlip_mulVec_one (n := n))
  simp only [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, axisFlip_mul_self,
    Matrix.mulVec_neg, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
    Matrix.neg_mulVec, Matrix.one_mulVec, neg_inj] at h
  exact h.symm

/-- The axis half turn reverses the translation. -/
theorem axisShift_mul_axisFlip_sq [NeZero n] :
    axisShift n * axisFlip n * (axisShift n * axisFlip n) = -1 := by
  have hA : ∀ c d : ℝ, ∀ v w : Fin 2 → ℝ, c * d = 1 →
      (axisShift n : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w = c • w →
      (axisShift n : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = d • v →
      (axisFlip n : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = w →
      (axisFlip n : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w = -v →
      ((axisShift n * axisFlip n * (axisShift n * axisFlip n) : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = -v := by
    intro c d v w hcd hw hv hJv hJw
    simp only [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hJv, hw,
      Matrix.mulVec_smul, hJw, Matrix.mulVec_neg, hv, smul_neg, smul_smul, hcd, one_smul]
  have hf : axisFactor n ≠ 0 := by
    obtain ⟨hs, -, -⟩ := sin_cos_step_ne_zero (n := n) (c := 3) (Or.inr rfl)
    obtain ⟨-, hc, -⟩ := sin_cos_step_ne_zero (n := n) (c := 1) (Or.inl rfl)
    rw [one_mul] at hc
    exact div_ne_zero hs (mul_ne_zero (Real.exp_pos _).ne' hc)
  refine eq_neg_one_of_mulVec (v := quarterVec n 3) (w := quarterVec n 1) ?_
    (hA (axisFactor n)⁻¹ (axisFactor n) _ _ (inv_mul_cancel₀ hf) axisShift_mulVec_one
      axisShift_mulVec_three axisFlip_mulVec_three axisFlip_mulVec_one) ?_
  · have h := Real.sin_pos_of_pos_of_lt_pi (mul_pos two_pos (step_pos (n := n)))
      (by linarith [three_step_lt (n := n), step_pos (n := n), Real.pi_pos])
    rw [show 2 * step n = 3 * step n - 1 * step n by ring, Real.sin_sub] at h
    simp only [crossValue, quarterVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (by linarith : (0:ℝ) < _).ne'
  · have h := hA (axisFactor n) (axisFactor n)⁻¹ (quarterVec n 1) (-quarterVec n 3)
      (mul_inv_cancel₀ hf) (by rw [Matrix.mulVec_neg, axisShift_mulVec_three, smul_neg])
      axisShift_mulVec_one axisFlip_mulVec_one (by rw [Matrix.mulVec_neg, axisFlip_mulVec_three])
    exact h

/-! ### Arcs -/

/-- Every point has a step in a given window of one period. -/
theorem exists_quarterPoint [NeZero n] (a : ℝ) (x : ℙ ℝ (Fin 2 → ℝ)) :
    ∃ t ∈ Ico a (a + 8 * n), quarterPoint n t = x := by
  obtain ⟨φ, rfl⟩ := exists_circlePoint_eq x
  have hp : (0 : ℝ) < 8 * n := mul_pos (by norm_num) (Nat.cast_pos.2 (NeZero.pos n))
  refine ⟨toIcoMod hp a (φ / step n), toIcoMod_mem_Ico hp a _, ?_⟩
  rw [toIcoMod, zsmul_eq_mul, show φ / step n - (toIcoDiv hp a (φ / step n) : ℝ) * (8 * n) =
    φ / step n + 8 * n * ((-toIcoDiv hp a (φ / step n) : ℤ) : ℝ) by push_cast; ring,
    quarterPoint_add_period, quarterPoint, div_mul_cancel₀ _ step_pos.ne']

/-- In a positively ordered triple the middle step comes before the last one. -/
theorem lt_of_isInPositiveOrder [NeZero n] {a b c : ℝ}
    (h : IsInPositiveOrder ![quarterPoint n a, quarterPoint n b, quarterPoint n c])
    (hb : b ∈ Ico a (a + 8 * n)) (hc : c ∈ Ico a (a + 8 * n)) : b < c := by
  obtain ⟨θ, hθ, hspan, hx⟩ := isInPositiveOrder_iff_exists_angle.1 h
  have hpt : ∀ i, quarterPoint n (a + (θ i - θ 0) / step n) = ![quarterPoint n a,
      quarterPoint n b, quarterPoint n c] i := by
    intro i
    obtain ⟨m, hm⟩ := circlePoint_eq_iff.1 (show circlePoint (θ 0) = circlePoint (a * step n) from
      (hx 0).symm)
    rw [hx i, quarterPoint, add_mul, div_mul_cancel₀ _ (step_pos (n := n)).ne', hm,
      show θ 0 + m * Real.pi + (θ i - θ 0) = θ i + m * Real.pi by ring]
    exact (circlePoint_eq_iff.2 ⟨m, rfl⟩).symm
  have hmem : ∀ i, a + (θ i - θ 0) / step n ∈ Ico a (a + 8 * n) := fun i => by
    have h₀ := hθ.monotone (Fin.zero_le i)
    refine ⟨le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 h₀) (step_pos (n := n)).le), ?_⟩
    have hlt : (θ i - θ 0) / step n < 8 * n := (div_lt_iff₀ step_pos).2 (by
      rw [period_mul_step]; linarith [hspan 0 i])
    linarith
  have h₁ := quarterPoint_injOn a hb (hmem 1) (hpt 1).symm
  have h₂ := quarterPoint_injOn a hc (hmem 2) (hpt 2).symm
  rw [h₁, h₂]
  have h12 : θ 1 < θ 2 := hθ (show (1 : Fin (Nat.succ 0).succ.succ) < 2 by decide)
  have := div_lt_div_of_pos_right (show θ 1 - θ 0 < θ 2 - θ 0 by linarith) (step_pos (n := n))
  linarith

/-- Disjoint sets of steps within one period give disjoint sets of points. -/
theorem disjoint_image_quarterPoint [NeZero n] {s t : Set ℝ} (a : ℝ)
    (hs : s ⊆ Ico a (a + 8 * n)) (ht : t ⊆ Ico a (a + 8 * n)) (h : Disjoint s t) :
    Disjoint (quarterPoint n '' s) (quarterPoint n '' t) := by
  rw [Set.disjoint_left]
  rintro - ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
  exact Set.disjoint_left.1 h hp (quarterPoint_injOn a (ht hq) (hs hp) hqp ▸ hq)

/-- A rotation translates a set of steps. -/
theorem turn_smul_image (u : ℝ) (s : Set ℝ) :
    turn n u • quarterPoint n '' s = quarterPoint n '' ((· + u) '' s) := by
  simp only [← Set.image_smul, Set.image_image, turn_smul]

/-- The translation maps the arc from `3` to `8 n - 3` between `3` and `5`. -/
theorem axisShift_smul_mem (hn : 3 ≤ n) {t : ℝ} (ht : t ∈ Ioo 3 (8 * n - 3 : ℝ)) :
    ∃ t' ∈ Ioo (3 : ℝ) 5, axisShift n • quarterPoint n t = quarterPoint n t' := by
  have : NeZero n := ⟨by omega⟩
  have hm : ∀ u : ℝ, u ∈ Icc 3 (8 * n - 3 : ℝ) → u ∈ Ioo 0 (8 * n : ℝ) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h₃ : (3 : ℝ) ≤ 8 * n - 3 := by linarith [ht.1, ht.2]
  refine ⟨sideTime n t + 4, ⟨?_, ?_⟩, ?_⟩
  · have := sideTime_strictMonoOn (hm 3 ⟨le_rfl, h₃⟩) (hm t (Ioo_subset_Icc_self ht)) ht.1
    rw [sideTime_three] at this
    linarith
  · have := sideTime_strictMonoOn (hm t (Ioo_subset_Icc_self ht)) (hm _ ⟨h₃, le_rfl⟩) ht.2
    rw [sideTime_period_sub, sideTime_three] at this
    linarith
  · rw [axisShift, mul_smul, sideFlip_smul (hm t (Ioo_subset_Icc_self ht)), turn_smul]

/-- The translation keeps the band. -/
theorem axisShift_smul_band [NeZero n] : axisShift n • openArc n 1 3 = openArc n 1 3 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  refine Set.Subset.antisymm (Set.smul_set_subset_iff.2 fun x hx => ?_) fun x hx => ?_
  · obtain ⟨t, ht, rfl⟩ := hx
    have hm : ∀ u : ℝ, u ∈ Icc 1 3 → u ∈ Ioo 0 (8 * n : ℝ) := fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [axisShift, mul_smul, sideFlip_smul (hm t (Ioo_subset_Icc_self ht)), turn_smul]
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · have := sideTime_strictMonoOn (hm 1 (by simp)) (hm t (Ioo_subset_Icc_self ht)) ht.1
      rw [sideTime_one] at this
      linarith
    · have := sideTime_strictMonoOn (hm t (Ioo_subset_Icc_self ht)) (hm 3 (by simp)) ht.2
      rw [sideTime_three] at this
      linarith
  · obtain ⟨t, ht, rfl⟩ := hx
    have hm : ∀ u : ℝ, u ∈ Icc (8 * n - 3 : ℝ) (8 * n - 1) → u ∈ Ioo 0 (8 * n : ℝ) := fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hu : t - 4 + 8 * n ∈ Ioo (8 * n - 3 : ℝ) (8 * n - 1) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨quarterPoint n (sideTime n (t - 4 + 8 * n)), ⟨_, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · have := sideTime_strictMonoOn (hm _ ⟨le_rfl, by linarith⟩) (hm _ (Ioo_subset_Icc_self hu))
        hu.1
      rw [sideTime_period_sub, sideTime_three] at this
      linarith
    · have := sideTime_strictMonoOn (hm _ (Ioo_subset_Icc_self hu)) (hm _ ⟨by linarith, le_rfl⟩)
        hu.2
      rw [sideTime_period_sub, sideTime_one] at this
      linarith
    · rw [← sideFlip_smul (hm _ (Ioo_subset_Icc_self hu))]
      show axisShift n • _ = _
      rw [axisShift, mul_smul, smul_smul (sideFlip n), sideFlip_mul_self,
        ← Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk (-1 : SL(2, ℝ)), coe_neg_one, one_smul,
        turn_smul,
        show t - 4 + 8 * n + 4 = t + 8 * n * ((1 : ℤ) : ℝ) by push_cast; ring,
        quarterPoint_add_period]

/-- An arc disjoint from the band does not contain an end of the band. -/
theorem notMem_of_disjoint_band [NeZero n] {M : SL(2, ℝ)}
    (hM : Disjoint (M • openArc n 1 3) (openArc n 1 3)) :
    quarterPoint n 1 ∉ M • openArc n 1 3 ∧ quarterPoint n 3 ∉ M • openArc n 1 3 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  obtain ⟨z, hz, hz1⟩ : ∃ z ∈ Ioo (1 : ℝ) 3, M⁻¹ • quarterPoint n z ≠ quarterPoint n 1 := by
    by_contra! hall
    have := quarterPoint_injOn (n := n) 2 (⟨le_rfl, by linarith⟩ :
        (2 : ℝ) ∈ Ico (2 : ℝ) (2 + 8 * n))
      (⟨by norm_num, by linarith⟩ : (5 / 2 : ℝ) ∈ Ico (2 : ℝ) (2 + 8 * n))
      (MulAction.injective M⁻¹ ((hall 2 (by norm_num)).trans (hall (5 / 2) (by norm_num)).symm))
    norm_num at this
  obtain ⟨s, hs, hs2⟩ := exists_quarterPoint (n := n) 1 (M⁻¹ • quarterPoint n z)
  have hs3 : 3 ≤ s := le_of_not_gt fun hlt => by
    rcases eq_or_lt_of_le hs.1 with rfl | h1
    · exact hz1 hs2.symm
    · exact Set.disjoint_left.1 hM ⟨_, ⟨s, ⟨h1, hlt⟩, rfl⟩, by
        show M • quarterPoint n s = quarterPoint n z
        rw [hs2, smul_inv_smul]⟩ ⟨z, hz, rfl⟩
  refine ⟨?_, ?_⟩ <;> rintro ⟨-, ⟨t₀, ht₀, rfl⟩, hend⟩
  · obtain ⟨u, hu, hu2⟩ := exists_quarterPoint (n := n) 1 (M • quarterPoint n ((t₀ + 3) / 2))
    have hord : IsInPositiveOrder (quarterPoint n ∘ ![t₀, (t₀ + 3) / 2, s]) :=
      isInPositiveOrder_quarterPoint
        (Fin.strictMono_iff_lt_succ.2 fun i => by
          fin_cases i <;> simp <;> linarith [ht₀.2])
        (fun i j => by
          fin_cases i <;> fin_cases j <;> simp <;>
            first | exact NeZero.pos n | linarith [ht₀.1, ht₀.2, hs.2])
    have hlt := lt_of_isInPositiveOrder (a := 1) (b := u) (c := z) (by
      convert IsInPositiveOrder.smul hord M using 1
      funext i
      fin_cases i
      · exact hend.symm
      · exact hu2
      · show quarterPoint n z = M • quarterPoint n s
        rw [hs2, smul_inv_smul]) hu ⟨hz.1.le, by linarith [hz.2]⟩
    rcases eq_or_lt_of_le hu.1 with h | h
    · have := MulAction.injective M ((hend.trans (by rw [h])).trans hu2)
      have := quarterPoint_injOn (n := n) 1 ⟨ht₀.1.le, by linarith [ht₀.2]⟩
        ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ this
      linarith [ht₀.2]
    · exact Set.disjoint_left.1 hM
        ⟨_, ⟨(t₀ + 3) / 2, ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩, rfl⟩, rfl⟩
        ⟨u, ⟨h, by linarith [hz.2]⟩, hu2⟩
  · obtain ⟨u, hu, hu2⟩ := exists_quarterPoint (n := n) 3 (M • quarterPoint n ((t₀ + 1) / 2))
    have hord : IsInPositiveOrder (quarterPoint n ∘ ![t₀, s, (t₀ + 1) / 2 + 8 * n]) :=
      isInPositiveOrder_quarterPoint
        (Fin.strictMono_iff_lt_succ.2 fun i => by
          fin_cases i <;> simp <;> linarith [ht₀.1, ht₀.2, hs.2])
        (fun i j => by
          fin_cases i <;> fin_cases j <;> simp <;>
            first | exact NeZero.pos n | linarith [ht₀.1, ht₀.2, hs.2])
    have hlt := lt_of_isInPositiveOrder (a := 3) (b := z + 8 * n) (c := u) (by
      convert IsInPositiveOrder.smul hord M using 1
      funext i
      fin_cases i
      · exact hend.symm
      · show quarterPoint n (z + 8 * n) = M • quarterPoint n s
        rw [hs2, smul_inv_smul,
          show z + 8 * n = z + 8 * n * ((1 : ℤ) : ℝ) by push_cast; ring,
          quarterPoint_add_period]
      · show quarterPoint n u = M • quarterPoint n ((t₀ + 1) / 2 + 8 * n)
        rw [show (t₀ + 1) / 2 + 8 * n = (t₀ + 1) / 2 + 8 * n * ((1 : ℤ) : ℝ) by push_cast; ring,
          quarterPoint_add_period]
        exact hu2) ⟨by linarith [hz.1], by linarith [hz.2]⟩ hu
    refine Set.disjoint_left.1 hM
      ⟨_, ⟨(t₀ + 1) / 2, ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩, rfl⟩, rfl⟩
      ⟨u - 8 * n, ⟨by linarith [hz.1], by linarith [hu.2]⟩, ?_⟩
    show quarterPoint n (u - 8 * n) = M • quarterPoint n ((t₀ + 1) / 2)
    rw [← hu2, show u - 8 * n = u + 8 * n * ((-1 : ℤ) : ℝ) by push_cast; ring,
      quarterPoint_add_period]

/-- The axis half turn maps the steps off the band into the band. -/
theorem axisFlip_smul_quarterPoint_mem [NeZero n] {t : ℝ} (ht : t ∈ Ioo (3 : ℝ) (8 * n + 1)) :
    axisFlip n • quarterPoint n t ∈ openArc n 1 3 := by
  have hm : ∀ u : ℝ, u ∈ Icc (3 : ℝ) (8 * n + 1) → u ∈ Ioo 2 (2 + 8 * n : ℝ) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have htI := Ioo_subset_Icc_self ht
  refine ⟨axisTime n t, ⟨?_, ?_⟩, (axisFlip_smul (hm t htI)).symm⟩
  · have := axisTime_strictMonoOn (hm 3 ⟨le_rfl, by linarith [ht.1, ht.2]⟩) (hm t htI) ht.1
    rwa [axisTime_three] at this
  · have := axisTime_strictMonoOn (hm t htI)
      (hm (8 * n + 1) ⟨by linarith [ht.1, ht.2], le_rfl⟩) ht.2
    rwa [axisTime_period_add_one] at this

/-- The axis half turn maps an arc disjoint from the band into the band. -/
theorem axisFlip_smul_subset [NeZero n] {M : SL(2, ℝ)}
    (hM : Disjoint (M • openArc n 1 3) (openArc n 1 3)) :
    axisFlip n • M • openArc n 1 3 ⊆ openArc n 1 3 := by
  obtain ⟨h₁, h₃⟩ := notMem_of_disjoint_band hM
  rintro - ⟨x, hx, rfl⟩
  obtain ⟨t, ht, rfl⟩ := exists_quarterPoint (n := n) 1 x
  have ht3 : 3 < t := by
    refine lt_of_not_ge fun hle => ?_
    rcases eq_or_lt_of_le ht.1 with rfl | h
    · exact h₁ hx
    rcases eq_or_lt_of_le hle with rfl | h'
    · exact h₃ hx
    · exact Set.disjoint_left.1 hM hx ⟨t, ⟨h, h'⟩, rfl⟩
  exact axisFlip_smul_quarterPoint_mem ⟨ht3, by linarith [ht.2]⟩

/-- The rotation of the model. -/
theorem coe_turn_four_pow (i : ℕ) :
    ((turn n 4 : SL(2, ℝ)) : PSL(2, ℝ)) ^ i = (turn n (4 * i) : SL(2, ℝ)) := by
  induction i with
  | zero => simp [turn_zero]
  | succ i ih =>
    rw [pow_succ, ih, ← QuotientGroup.mk_mul, ← turn_add]
    push_cast
    ring_nf

/-- The symmetric model of the surface of genus `(n + 1) / 2`. -/
def quarterModel (n : ℕ) (hodd : Odd n) (h3 : 3 ≤ n) :
    CircleModel PSL(2, ℝ) (ℙ ℝ (Fin 2 → ℝ)) n where
  rot := (turn n 4 : SL(2, ℝ))
  hyp := (axisShift n : SL(2, ℝ))
  flip := (axisFlip n : SL(2, ℝ))
  band := openArc n 1 3
  side := quarterPoint n '' Ico 3 7
  mid := quarterPoint n 2
  odd := hodd
  three_le := h3
  rot_pow := by
    have : NeZero n := ⟨by omega⟩
    rw [coe_turn_four_pow, show (4 : ℝ) * ((2 * n : ℕ) : ℝ) = 8 * n by push_cast; ring,
      turn_period, coe_neg_one]
  inv_rot_mul_hyp_sq := by
    rw [axisShift, QuotientGroup.mk_mul, inv_mul_cancel_left, ← QuotientGroup.mk_mul,
      sideFlip_mul_self, coe_neg_one]
  flip_mul_flip := by rw [← QuotientGroup.mk_mul, axisFlip_mul_self, coe_neg_one]
  flip_mul_hyp := by
    have : NeZero n := ⟨by omega⟩
    rw [eq_inv_iff_mul_eq_one, mul_eq_one_comm, ← mul_assoc, ← mul_assoc]
    simp only [← QuotientGroup.mk_mul, mul_assoc]
    rw [← mul_assoc (axisShift n) (axisFlip n), axisShift_mul_axisFlip_sq, coe_neg_one]
  disjoint_side i hi hi' := by
    have : NeZero n := ⟨by omega⟩
    rw [coe_turn_four_pow]
    show Disjoint _ (turn n (4 * i) • quarterPoint n '' Ico 3 7)
    rw [turn_smul_image]
    have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have h2 : (i : ℝ) + 1 ≤ 2 * n := by exact_mod_cast hi'
    refine disjoint_image_quarterPoint 3 (Ico_subset_Ico le_rfl (by linarith)) ?_ ?_
    · rintro - ⟨t, ht, rfl⟩
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [Set.disjoint_left]
      rintro - ht ⟨t, ht', rfl⟩
      linarith [ht.2, ht'.1]
  band_subset := by
    rintro x ⟨t, ht, rfl⟩
    rw [Set.mem_inv_smul_set_iff]
    show turn n 4 • quarterPoint n t ∈ _
    rw [turn_smul]
    exact ⟨t + 4, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
  hyp_smul_band :=
    have : NeZero n := ⟨by omega⟩
    axisShift_smul_band
  hyp_smul_mem x hx := by
    have : NeZero n := ⟨by omega⟩
    obtain ⟨t, ht, rfl⟩ := exists_quarterPoint (n := n) (3 + 4 * n) x
    have ht7 : 7 + 4 * (n : ℝ) ≤ t := le_of_not_gt fun hlt => hx <| by
      rw [coe_turn_four_pow]
      show _ ∈ turn n (4 * n) • quarterPoint n '' Ico 3 7
      rw [turn_smul_image]
      exact ⟨t, ⟨t - 4 * n, ⟨by linarith [ht.1], by linarith⟩, by ring⟩, rfl⟩
    have hu : t - 4 * n - 4 ∈ Ioo 0 (8 * n : ℝ) := ⟨by linarith, by linarith [ht.2]⟩
    have hinv : (turn n (4 * ((n + 1 : ℕ) : ℝ)))⁻¹ = turn n (-(4 * ((n + 1 : ℕ) : ℝ))) :=
      (eq_inv_of_mul_eq_one_left (by rw [← turn_add, neg_add_cancel, turn_zero])).symm
    rw [coe_turn_four_pow, ← QuotientGroup.mk_inv, hinv, ← QuotientGroup.mk_mul,
      Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk,
      mul_smul, turn_smul, axisShift, mul_smul,
      show t + -(4 * ((n + 1 : ℕ) : ℝ)) = t - 4 * n - 4 by push_cast; ring, sideFlip_smul hu,
      turn_smul]
    have hn : (3 : ℝ) ≤ n := by exact_mod_cast h3
    have hm : ∀ u : ℝ, u ∈ Icc (3 : ℝ) (8 * n - 1) → u ∈ Ioo 0 (8 * n : ℝ) := fun u hu =>
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · have := sideTime_strictMonoOn.monotoneOn (hm 3 ⟨le_rfl, by linarith⟩) hu (by linarith)
      rw [sideTime_three] at this
      linarith
    · have := sideTime_strictMonoOn hu (hm (8 * n - 1) ⟨by linarith, le_rfl⟩)
        (by linarith [ht.2])
      rw [sideTime_period_sub, sideTime_one] at this
      linarith
  eq_zero_of_hyp_zpow := by
    have : NeZero n := ⟨by omega⟩
    have hn : (3 : ℝ) ≤ n := by exact_mod_cast h3
    have key : ∀ k : ℕ, ((axisShift n : SL(2, ℝ)) : PSL(2, ℝ)) ^ (k + 1) •
        ((turn n 4 : SL(2, ℝ)) : PSL(2, ℝ)) • openArc n 1 3 ⊆ openArc n 3 5 := by
      intro k
      induction k with
      | zero =>
        rintro - ⟨-, ⟨-, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
        obtain ⟨t', ht', h⟩ := axisShift_smul_mem h3 (t := t + 4)
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
        refine ⟨t', ht', ?_⟩
        simp only [zero_add, pow_one, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk, turn_smul,
          h]
      | succ k ih =>
        rw [pow_succ', mul_smul]
        refine (Set.smul_set_mono ih).trans ?_
        rintro - ⟨-, ⟨t, ht, rfl⟩, rfl⟩
        obtain ⟨t', ht', h⟩ := axisShift_smul_mem h3 (t := t)
          ⟨ht.1, by linarith [ht.2]⟩
        exact ⟨t', ht', by simp only [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk, h]⟩
    have hne : ∀ k : ℕ, ((axisShift n : SL(2, ℝ)) : PSL(2, ℝ)) ^ (k + 1) •
        ((turn n 4 : SL(2, ℝ)) : PSL(2, ℝ)) • openArc n 1 3 ≠
          ((turn n 4 : SL(2, ℝ)) : PSL(2, ℝ)) • openArc n 1 3 := by
      intro k h
      have h6 : ((turn n 4 : SL(2, ℝ)) : PSL(2, ℝ)) • quarterPoint n 2 ∈
          ((turn n 4 : SL(2, ℝ)) : PSL(2, ℝ)) • openArc n 1 3 :=
        Set.smul_mem_smul_set ⟨2, by norm_num, rfl⟩
      rw [← h] at h6
      obtain ⟨t, ht, ht'⟩ := key k h6
      have he : quarterPoint n t = quarterPoint n 6 := by
        rw [ht']
        show turn n 4 • quarterPoint n 2 = _
        rw [turn_smul]
        norm_num
      have := quarterPoint_injOn 3 ⟨ht.1.le, by linarith [ht.2]⟩
        ⟨by norm_num, by linarith⟩ he
      linarith [ht.2]
    intro q hq
    match q with
    | Int.ofNat 0 => rfl
    | Int.ofNat (k + 1) => exact absurd (by rwa [Int.ofNat_eq_natCast, zpow_natCast] at hq) (hne k)
    | Int.negSucc k =>
      refine absurd ?_ (hne k)
      rw [zpow_negSucc, inv_smul_eq_iff] at hq
      exact hq.symm
  flip_smul_subset a ha := by
    have : NeZero n := ⟨by omega⟩
    induction a using QuotientGroup.induction_on with
    | H M =>
      rw [mul_smul]
      exact axisFlip_smul_subset ha
  mid_mem := ⟨2, by norm_num, rfl⟩

end GarsideBaxter.HigherTeichmuller
