/-
Nearly complex tangent planes of two moved surfaces.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.NearlyComplex
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Moved surfaces with nearly complex tangent planes

A surface in a vector space with a complex structure is moved in two ways, and the tangent planes of
both moved surfaces are nearly complex, for two other structures.  Then the difference of the two
motions nearly satisfies the linearised equation.

## Main results

* `FarFloer.Taubes.norm_apply_le_of_moved`: the inequality at a point.
-/

open Complex Set

noncomputable section

namespace FarFloer.Taubes

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {M ε g : ℝ}

section Moved

variable {V D D₁ D₂ A A₁ A₂ : ℂ →L[ℝ] ℝ × F} {P P₁ P₂ : F × F →L[ℝ] F} {n n₁ n₂ : ℝ × F}

/-- The derivative of a moved surface. -/
theorem norm_moved_sub_le (hM : 0 ≤ M) (hε : 0 ≤ ε) (hεM : M * ε ≤ 1) (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hn : ‖n‖ ≤ ε * g) (hD : ∀ c, ‖D c‖ ≤ ε * g * ‖V c‖)
    (hP : ∀ a b, ‖P (a, b) - (a + b)‖ ≤ ‖n‖ * (‖a‖ + M * ‖b‖))
    (hA : ∀ c, A c = ((V c).1 + (D c).1, P ((V c).2, (D c).2))) (c : ℂ) :
    ‖A c - V c‖ ≤ 3 * (ε * g * ‖V c‖) := by
  have h0 : 0 ≤ ε * g * ‖V c‖ := by positivity
  have h1 : A c - V c = ((D c).1, P ((V c).2, (D c).2) - ((V c).2 + (D c).2) + (D c).2) := by
    rw [hA]
    exact Prod.ext (add_sub_cancel_left _ _) (by dsimp; abel)
  rw [h1]
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · exact (norm_fst_le (D c)).trans ((hD c).trans (by linarith))
  have h2 : M * ‖D c‖ ≤ ‖V c‖ := by
    have h3 := mul_le_mul_of_nonneg_left (hD c) hM
    have h4 : M * ε * g ≤ 1 := mul_le_one₀ hεM hg hg1
    nlinarith [mul_le_mul_of_nonneg_right h4 (norm_nonneg (V c))]
  have h3 : ‖(V c).2‖ + M * ‖(D c).2‖ ≤ 2 * ‖V c‖ := by
    have := mul_le_mul_of_nonneg_left (norm_snd_le (D c)) hM
    linarith [norm_snd_le (V c)]
  refine (norm_add_le _ _).trans ((add_le_add ((hP _ _).trans (mul_le_mul hn h3 (by positivity)
    (by positivity))) ((norm_snd_le _).trans (hD c))).trans_eq ?_)
  ring

/-- The difference of the derivatives of two moved surfaces. -/
theorem norm_moved_sub_moved_le (hM : 1 ≤ M) (hε : 0 ≤ ε) (hg1 : g ≤ 1)
    (hn₁ : ‖n₁‖ ≤ ε * g) (hD₂ : ∀ c, ‖D₂ c‖ ≤ ε * g * ‖V c‖)
    (hP₁ : ∀ a b, ‖P₁ (a, b) - (a + b)‖ ≤ ‖n₁‖ * (‖a‖ + M * ‖b‖))
    (hP : ∀ a b, ‖P₂ (a, b) - P₁ (a, b)‖ ≤ ‖n₂ - n₁‖ * (ε * ‖a‖ + M * ‖b‖))
    (hA₁ : ∀ c, A₁ c = ((V c).1 + (D₁ c).1, P₁ ((V c).2, (D₁ c).2)))
    (hA₂ : ∀ c, A₂ c = ((V c).1 + (D₂ c).1, P₂ ((V c).2, (D₂ c).2))) (c : ℂ) :
    ‖A₂ c - A₁ c - (D₂ - D₁) c‖ ≤ 2 * M * ε * (‖n₂ - n₁‖ * ‖V c‖ + ‖(D₂ - D₁) c‖) := by
  have hM0 : 0 < M := one_pos.trans_le hM
  have h0 : 0 ≤ ‖n₂ - n₁‖ * ‖V c‖ := by positivity
  have h1 : A₂ c - A₁ c - (D₂ - D₁) c = (0, (P₂ ((V c).2, (D₂ c).2) - P₁ ((V c).2, (D₂ c).2)) +
      (P₁ (0, ((D₂ - D₁) c).2) - (0 + ((D₂ - D₁) c).2))) := by
    have h2 : P₁ (0, ((D₂ - D₁) c).2) = P₁ ((V c).2, (D₂ c).2) - P₁ ((V c).2, (D₁ c).2) := by
      rw [← map_sub]
      simp
    rw [hA₁, hA₂, h2]
    refine Prod.ext ?_ ?_
    · simp
    · dsimp
      abel
  have h2 : ε * ‖(V c).2‖ + M * ‖(D₂ c).2‖ ≤ 2 * M * ε * ‖V c‖ := by
    have h3 := mul_le_mul_of_nonneg_left ((norm_snd_le _).trans (hD₂ c)) hM0.le
    have h4 := mul_le_mul_of_nonneg_left (norm_snd_le (V c)) hε
    have h5 : 0 ≤ M * ε * ‖V c‖ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hg1 h5, mul_le_mul_of_nonneg_right hM
      (show 0 ≤ ε * ‖V c‖ by positivity)]
  have h3 : ‖n₁‖ * (‖(0 : F)‖ + M * ‖((D₂ - D₁) c).2‖) ≤ 2 * M * ε * ‖(D₂ - D₁) c‖ := by
    have h4 : ‖n₁‖ ≤ ε := hn₁.trans (mul_le_of_le_one_right hε hg1)
    rw [norm_zero, zero_add]
    refine (mul_le_mul h4 (mul_le_mul_of_nonneg_left (norm_snd_le _) hM0.le) (by positivity)
      hε).trans ?_
    have : 0 ≤ M * ε * ‖(D₂ - D₁) c‖ := by positivity
    linarith
  rw [h1, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  refine (norm_add_le _ _).trans ((add_le_add ((hP _ _).trans (mul_le_mul_of_nonneg_left h2
    (norm_nonneg _))) ((hP₁ _ _).trans h3)).trans_eq ?_)
  ring

end Moved

/-- Endomorphisms that are determined on the image of a complex structure. -/
theorem norm_apply_sub_apply_le {R Ξ K K₂ : F →L[ℝ] F} {u u₂ : F} {x θ : ℝ} (hM : 1 ≤ M)
    (hε : 0 ≤ ε) (hεM : 5 * M * ε ≤ 1) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hx : 0 ≤ x)
    (hR : ∀ u, R (K₂ (K₂ u)) = -R u) (hΞ : ∀ u, Ξ (K (K u)) = -Ξ u) (hRΞ : ‖R - Ξ‖ ≤ ε * x + θ)
    (hΞM : ‖Ξ‖ ≤ M * x) (hK : ‖K‖ ≤ M) (hK₂ : ‖K₂ - K‖ ≤ M * (ε * g)) (hu : ‖K u‖ ≤ M * g)
    (hu₂ : ‖u₂‖ ≤ 2 * M) (huu : ‖u₂ - u‖ ≤ 3 * (ε * g * M)) :
    ‖R u₂ - Ξ u‖ ≤ 11 * M ^ 4 * (ε * (x * g)) + 4 * M ^ 2 * (θ * g) := by
  have hM0 : 0 < M := one_pos.trans_le hM
  have hεg : ε * g ≤ ε := mul_le_of_le_one_right hε hg1
  have hθ : 0 ≤ ε * x + θ := (norm_nonneg _).trans hRΞ
  have h1 : ‖K₂ u₂ - K u‖ ≤ 5 * M ^ 2 * (ε * g) := by
    have h2 : K₂ u₂ - K u = (K₂ - K) u₂ + K (u₂ - u) := by simp
    rw [h2]
    refine (norm_add_le _ _).trans ((add_le_add (((K₂ - K).le_opNorm _).trans (mul_le_mul hK₂ hu₂
      (norm_nonneg _) (by positivity))) ((K.le_opNorm _).trans (mul_le_mul hK huu (norm_nonneg _)
        hM0.le))).trans_eq ?_)
    ring
  have h2 : ‖K₂ u₂‖ ≤ 2 * M * g := by
    have h3 : 5 * M ^ 2 * (ε * g) ≤ M * g := by
      have := mul_le_mul_of_nonneg_right hεM (show 0 ≤ M * g by positivity)
      linarith
    calc ‖K₂ u₂‖ = ‖K u + (K₂ u₂ - K u)‖ := by rw [add_sub_cancel]
      _ ≤ M * g + M * g := (norm_add_le _ _).trans (add_le_add hu (h1.trans h3))
      _ = 2 * M * g := by ring
  have h3 : ‖K₂‖ ≤ 2 * M := by
    calc ‖K₂‖ = ‖K + (K₂ - K)‖ := by rw [add_sub_cancel]
      _ ≤ M + M * (ε * g) := (norm_add_le _ _).trans (add_le_add hK hK₂)
      _ ≤ 2 * M := by nlinarith
  have h4 : R u₂ - Ξ u =
      -((R - Ξ) (K₂ (K₂ u₂)) + Ξ ((K₂ - K) (K₂ u₂)) + Ξ (K (K₂ u₂ - K u))) := by
    have h5 : R u₂ = -R (K₂ (K₂ u₂)) := by rw [hR, neg_neg]
    have h6 : Ξ u = -Ξ (K (K u)) := by rw [hΞ, neg_neg]
    rw [h5, h6]
    simp only [sub_apply, map_sub]
    abel
  have h5 : ‖(R - Ξ) (K₂ (K₂ u₂))‖ ≤ (ε * x + θ) * (2 * M * (2 * M * g)) :=
    ((R - Ξ).le_opNorm _).trans (mul_le_mul hRΞ ((K₂.le_opNorm _).trans (mul_le_mul h3 h2
      (norm_nonneg _) (by positivity))) (norm_nonneg _) hθ)
  have h6 : ‖Ξ ((K₂ - K) (K₂ u₂))‖ ≤ M * x * (M * (ε * g) * (2 * M * g)) :=
    (Ξ.le_opNorm _).trans (mul_le_mul hΞM (((K₂ - K).le_opNorm _).trans (mul_le_mul hK₂ h2
      (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity))
  have h7 : ‖Ξ (K (K₂ u₂ - K u))‖ ≤ M * x * (M * (5 * M ^ 2 * (ε * g))) :=
    (Ξ.le_opNorm _).trans (mul_le_mul hΞM ((K.le_opNorm _).trans (mul_le_mul hK h1
      (norm_nonneg _) hM0.le)) (norm_nonneg _) (by positivity))
  rw [h4, norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h5 h6))
    h7).trans ?_)
  have h8 : 0 ≤ ε * (x * g) := by positivity
  have h9 : M ^ 2 * (ε * (x * g)) ≤ M ^ 4 * (ε * (x * g)) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) h8
  have h10 : M ^ 3 * (ε * (x * g)) * g ≤ M ^ 4 * (ε * (x * g)) := by
    refine (mul_le_of_le_one_right (by positivity) hg1).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) h8)
  linarith

/-- The difference of the structures at the points of two moved surfaces. -/
theorem norm_structure_sub_le {S₁ S₂ S₃ : ℝ × F →L[ℝ] ℝ × F} {T : F →L[ℝ] ℝ × F →L[ℝ] ℝ × F}
    {R Ξ : F →L[ℝ] F} {w w₂ : ℝ × F} {y n : F} {d b : ℝ} (hM : 1 ≤ M) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hg1 : g ≤ 1) (hT : ‖T‖ ≤ M) (hn : ‖n‖ ≤ d) (hy : ‖y - n‖ ≤ ε * d)
    (hS₃ : ‖S₃ - S₁ - T y‖ ≤ ε * ‖y‖) (hS₂ : ∀ w, S₂ w - S₃ w = (0, R w.2)) (hw₂ : ‖w₂‖ ≤ 2 * M)
    (hww : ‖w₂ - w‖ ≤ 3 * (ε * g * M)) (hR : ‖R w₂.2 - Ξ w.2‖ ≤ b) :
    ‖S₂ w₂ - S₁ w₂ - (T n w + (0, Ξ w.2))‖ ≤ 9 * M ^ 2 * (ε * d) + b := by
  have hM0 : 0 < M := one_pos.trans_le hM
  have hd : 0 ≤ d := (norm_nonneg _).trans hn
  have h1 : S₂ w₂ - S₁ w₂ - (T n w + (0, Ξ w.2)) = (S₃ - S₁ - T y) w₂ + T (y - n) w₂ +
      T n (w₂ - w) + (0, R w₂.2 - Ξ w.2) := by
    have h2 : ((0, R w₂.2 - Ξ w.2) : ℝ × F) = S₂ w₂ - S₃ w₂ - (0, Ξ w.2) := by
      rw [hS₂]
      simp
    rw [h2]
    simp only [sub_apply, map_sub]
    abel
  have hy2 : ‖y‖ ≤ 2 * d := by
    have h2 := norm_add_le (y - n) n
    rw [sub_add_cancel] at h2
    linarith [mul_le_of_le_one_left hd hε1]
  have h2 : ‖(S₃ - S₁ - T y) w₂‖ ≤ ε * (2 * d) * (2 * M) :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hS₃.trans
      (mul_le_mul_of_nonneg_left hy2 hε)) hw₂ (norm_nonneg _) (by positivity))
  have h3 : ‖T (y - n) w₂‖ ≤ M * (ε * d) * (2 * M) :=
    (T.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul hT hy (norm_nonneg _) hM0.le) hw₂
      (norm_nonneg _) (by positivity))
  have h4 : ‖T n (w₂ - w)‖ ≤ M * d * (3 * (ε * M)) := by
    refine (T.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul hT hn (norm_nonneg _) hM0.le)
      (hww.trans ?_) (norm_nonneg _) (by positivity))
    have := mul_le_mul_of_nonneg_right hg1 (show 0 ≤ ε * M by positivity)
    linarith
  have h5 : ‖((0, R w₂.2 - Ξ w.2) : ℝ × F)‖ ≤ b := by
    rwa [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  rw [h1]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h2 h3)) h4)) h5).trans ?_)
  have h6 := mul_le_mul_of_nonneg_right (le_self_pow₀ hM two_ne_zero) (mul_nonneg hε hd)
  linarith

section Complex

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {V : ℂ →L[ℝ] W} {S : W →L[ℝ] W}
  (hM : 1 ≤ M) (hSM : ‖S‖ ≤ M) (hSV : ∀ c, S (V c) = V (I * c))
include hM hSM hSV

/-- A map that is complex linear for a bounded structure. -/
theorem norm_apply_le_of_complex (c : ℂ) : ‖V c‖ ≤ 2 * M * ‖V 1‖ * ‖c‖ := by
  have h1 : ‖V I‖ ≤ M * ‖V 1‖ := by
    rw [← mul_one I, ← hSV]
    exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_right hSM (norm_nonneg _))
  have h2 : ‖V 1‖ + ‖V I‖ ≤ 2 * M * ‖V 1‖ := by
    linarith [mul_le_mul_of_nonneg_right hM (norm_nonneg (V 1))]
  refine (norm_apply_le_mul V c).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

theorem norm_mul_norm_le_of_complex (c : ℂ) : ‖V 1‖ * ‖c‖ ≤ 2 * M * ‖V c‖ := by
  obtain rfl | hc := eq_or_ne c 0
  · simp
  have h1 := norm_apply_le_of_complex (V := V.comp (c • .id ℝ ℂ)) hM hSM (fun a => by
    simp [hSV, mul_left_comm]) c⁻¹
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    mul_inv_cancel₀ hc, mul_one, norm_inv] at h1
  calc ‖V 1‖ * ‖c‖ ≤ 2 * M * ‖V c‖ * ‖c‖⁻¹ * ‖c‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = 2 * M * ‖V c‖ := inv_mul_cancel_right₀ (norm_ne_zero_iff.2 hc) _

end Complex

private theorem norm_apply_le_of_moved_one {V D₁ D₂ A₁ A₂ : ℂ →L[ℝ] ℝ × F} {P₁ P₂ : F × F →L[ℝ] F}
    {S S₁ S₂ S₃ : ℝ × F →L[ℝ] ℝ × F} {T : F →L[ℝ] ℝ × F →L[ℝ] ℝ × F} {L : ℝ × F →L[ℝ] ℂ}
    {R Ξ K K₂ : F →L[ℝ] F} {n₁ n₂ : ℝ × F} {y : F} {x θ β : ℝ} {c₁ c₂ : ℂ} (hM : 1 ≤ M)
    (hε : 0 ≤ ε) (hεM : 24 * M ^ 3 * ε ≤ 1) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hx : 0 ≤ x) (hθ : 0 ≤ θ)
    (hV0 : V 1 ≠ 0) (hVM : ‖V 1‖ ≤ M) (hL : ∀ c, L (V c) = 0) (hLM : ∀ w, ‖L w‖ ≤ M * ‖w‖)
    (hSM : ‖S‖ ≤ M) (hTM : ‖T‖ ≤ M) (hSV : ∀ c, S (V c) = V (I * c)) (hn₁ : ‖n₁‖ ≤ ε * g)
    (hn₂ : ‖n₂‖ ≤ ε * g) (hD₁ : ∀ c, ‖D₁ c‖ ≤ ε * g * ‖V c‖) (hD₂ : ∀ c, ‖D₂ c‖ ≤ ε * g * ‖V c‖)
    (hP₁ : ∀ a b, ‖P₁ (a, b) - (a + b)‖ ≤ ‖n₁‖ * (‖a‖ + M * ‖b‖))
    (hP₂ : ∀ a b, ‖P₂ (a, b) - (a + b)‖ ≤ ‖n₂‖ * (‖a‖ + M * ‖b‖))
    (hP : ∀ a b, ‖P₂ (a, b) - P₁ (a, b)‖ ≤ ‖n₂ - n₁‖ * (ε * ‖a‖ + M * ‖b‖))
    (hA₁ : ∀ c, A₁ c = ((V c).1 + (D₁ c).1, P₁ ((V c).2, (D₁ c).2)))
    (hA₂ : ∀ c, A₂ c = ((V c).1 + (D₂ c).1, P₂ ((V c).2, (D₂ c).2)))
    (hy : ‖y - (n₂ - n₁).2‖ ≤ ε * ‖n₂ - n₁‖) (hS₁ : ‖S₁ - S‖ ≤ ε)
    (hS₃ : ‖S₃ - S₁ - T y‖ ≤ ε * ‖y‖) (hS₂ : ∀ w, S₂ w - S₃ w = (0, R w.2))
    (hR : ∀ u, R (K₂ (K₂ u)) = -R u) (hΞ : ∀ u, Ξ (K (K u)) = -Ξ u) (hRΞ : ‖R - Ξ‖ ≤ ε * x + θ)
    (hΞM : ‖Ξ‖ ≤ M * x) (hK : ‖K‖ ≤ M) (hK₂ : ‖K₂ - K‖ ≤ M * (ε * g)) (hu : ‖K (V 1).2‖ ≤ M * g)
    (h₁ : ‖S₁ (A₁ 1) - A₁ c₁‖ ≤ β) (h₂ : ‖S₂ (A₂ 1) - A₂ c₂‖ ≤ β) :
    ‖L (S ((D₂ - D₁) 1) - (D₂ - D₁) I + (T (n₂ - n₁).2 (V 1) + (0, Ξ (V 1).2)))‖ ≤
      7000 * M ^ 8 * (ε * (‖n₂ - n₁‖ + ‖(D₂ - D₁) 1‖ + ‖(D₂ - D₁) I‖ + x * g) + θ * g + β) := by
  have hM0 : 0 < M := one_pos.trans_le hM
  have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM
  have hMM : M ≤ M ^ 3 := le_self_pow₀ hM (by norm_num)
  have hε1 : 24 * ε ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hM3 hε]
  have hεM1 : 24 * M * ε ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hMM hε]
  have hεg : ε * g ≤ ε := mul_le_of_le_one_right hε hg1
  set s := ‖V 1‖
  set d := ‖n₂ - n₁‖
  have hs0 : 0 < s := norm_pos_iff.2 hV0
  have hV := norm_apply_le_of_complex hM hSM hSV
  have hA₁' := norm_moved_sub_le hM0.le hε (by linarith) hg hg1 hn₁ hD₁ hP₁ hA₁
  have hA₂' := norm_moved_sub_le hM0.le hε (by linarith) hg hg1 hn₂ hD₂ hP₂ hA₂
  have hA' := norm_moved_sub_moved_le hM hε hg1 hn₁ hD₂ hP₁ hP hA₁ hA₂
  have hMs : M ≤ M ^ 2 := le_self_pow₀ hM two_ne_zero
  have hsub {A : ℂ →L[ℝ] ℝ × F} (hA : ∀ c, ‖A c - V c‖ ≤ 3 * (ε * g * ‖V c‖)) (c : ℂ) :
      ‖A c - V c‖ ≤ 6 * M ^ 2 * ε * s * ‖c‖ := by
    have h1 := mul_le_mul hεg (hV c) (norm_nonneg _) hε
    have h2 := mul_le_mul_of_nonneg_right hMs (show 0 ≤ ε * s * ‖c‖ by positivity)
    linarith [hA c]
  have hD (c : ℂ) : ‖(D₂ - D₁) c‖ ≤ 2 * ε * ‖V c‖ := by
    have h1 := mul_le_mul_of_nonneg_right hεg (norm_nonneg (V c))
    have h2 : ‖(D₂ - D₁) c‖ ≤ ‖D₂ c‖ + ‖D₁ c‖ := norm_sub_le _ _
    linarith [hD₁ c, hD₂ c]
  have hVI : ‖V I‖ ≤ M * s := by
    rw [← mul_one I, ← hSV]
    exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_right hSM (norm_nonneg _))
  have hw : ‖A₂ 1 - V 1‖ ≤ 3 * (ε * g * M) :=
    (hA₂' 1).trans (by gcongr)
  have hw₂ : ‖A₂ 1‖ ≤ 2 * M := by
    have h1 := norm_add_le (A₂ 1 - V 1) (V 1)
    rw [sub_add_cancel] at h1
    have h2 := mul_le_mul_of_nonneg_right hεg hM0.le
    have h3 := mul_le_mul_of_nonneg_right hε1 hM0.le
    linarith
  have hb := norm_apply_sub_apply_le hM hε (by linarith) hg hg1 hx hR hΞ hRΞ hΞM hK hK₂ hu
    ((norm_snd_le _).trans hw₂) ((norm_snd_le (A₂ 1 - V 1)).trans hw)
  have he : _ ≤ 9 * M ^ 2 * (ε * d) + _ := norm_structure_sub_le hM hε (by linarith) hg1 hTM
    (norm_snd_le (n₂ - n₁)) hy hS₃ hS₂ hw₂ hw hb
  have hq : ‖T (n₂ - n₁).2 (V 1) + (0, Ξ (V 1).2)‖ ≤ M ^ 2 * d + M ^ 3 * (x * g) := by
    have h1 : ‖T (n₂ - n₁).2 (V 1)‖ ≤ M * d * M := (T.le_opNorm₂ _ _).trans (mul_le_mul
      (mul_le_mul hTM (norm_snd_le _) (norm_nonneg _) hM0.le) hVM (norm_nonneg _) (by positivity))
    have h2 : ‖Ξ (V 1).2‖ ≤ M * x * (M * (M * g)) := by
      rw [← norm_neg, ← hΞ]
      exact (Ξ.le_opNorm _).trans (mul_le_mul hΞM ((K.le_opNorm _).trans (mul_le_mul hK hu
        (norm_nonneg _) hM0.le)) (norm_nonneg _) (by positivity))
    refine (norm_add_le _ _).trans ((add_le_add h1 ?_).trans_eq (b := M * d * M +
      M * x * (M * (M * g))) (by ring))
    rwa [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  have key := norm_apply_le_of_nearlyComplex (M := 2 * M) (ε := 6 * M ^ 2 * ε) (s := s) (n := d)
    (m := D₂ - D₁) (S := S) (by linarith) (by positivity) (by linarith) hs0 (norm_nonneg _) ?_ hL
    (fun w => (hLM w).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    (fun w => (S.le_opNorm w).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    ((hSV 1).trans (by rw [mul_one])) (norm_mul_norm_le_of_complex hM hSM hSV) ?_ (hsub hA₁')
    (hsub hA₂') ?_ ?_ ?_ he hq h₁ h₂
  · set μ₁ := ‖(D₂ - D₁) 1‖
    set μ₂ := ‖(D₂ - D₁) I‖
    refine key.trans ?_
    have hβ : 0 ≤ β := (norm_nonneg _).trans h₁
    have k1 (i : ℕ) (hi : i ≤ 8) {a : ℝ} (ha : 0 ≤ a) : M ^ i * a ≤ M ^ 8 * a :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM hi) ha
    have hd : 0 ≤ ε * d := by positivity
    have hxg : 0 ≤ ε * (x * g) := by positivity
    have hθg : 0 ≤ θ * g := by positivity
    have hμ : 0 ≤ ε * (μ₁ + μ₂) := by positivity
    have k2 : M ^ 5 * (ε * (d * s)) ≤ M ^ 8 * (ε * d) := by
      have h1 := mul_le_mul_of_nonneg_left hVM (show 0 ≤ M ^ 5 * (ε * d) by positivity)
      linarith [k1 6 (by norm_num) hd]
    have k3 {a : ℝ} (ha : 0 ≤ a) : 0 ≤ M ^ 8 * a := by positivity
    linarith [k1 5 (by norm_num) hd, k1 7 (by norm_num) hd, k1 7 (by norm_num) hxg,
      k1 5 (by norm_num) hθg, k1 3 (by norm_num) hβ, k1 5 (by norm_num) hμ, k3 hd, k3 hxg, k3 hθg,
      k3 hμ, k3 hβ]
  · have h1 := norm_sub_le n₂ n₁
    linarith
  · have := mul_le_mul_of_nonneg_right hM hs0.le
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hVI hε
    have h2 := mul_le_mul_of_nonneg_right hMs (show 0 ≤ ε * s by positivity)
    have h3 := mul_le_mul_of_nonneg_right hM (show 0 ≤ ε * s by positivity)
    have h4 : _ ≤ 2 * ε * s := hD 1
    have h5 : 0 ≤ M ^ 2 * (ε * s) := by positivity
    linarith [hD I]
  · intro c
    have h1 := mul_le_mul_of_nonneg_left (hV c) (show 0 ≤ 2 * M * ε * d by positivity)
    have h2 := mul_le_mul_of_nonneg_right hMs (show 0 ≤ ε * ‖(D₂ - D₁) c‖ by positivity)
    have h3 : 0 ≤ M ^ 2 * ε * (d * s * ‖c‖) := by positivity
    have h4 : 0 ≤ M ^ 2 * (ε * ‖(D₂ - D₁) c‖) := by positivity
    linarith [hA' c]
  · intro w
    have h1 : ‖S₁ w - S w‖ ≤ ε * ‖w‖ :=
      ((S₁ - S).le_opNorm w).trans (mul_le_mul_of_nonneg_right hS₁ (norm_nonneg _))
    have h2 := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hM)
      (show 0 ≤ ε * ‖w‖ by positivity)
    have h3 : 0 ≤ ε * ‖w‖ := by positivity
    linarith

/-- **Two moved surfaces with nearly complex tangent planes.**  The surface with the derivative `V`
is complex for the structure `S`.  Two surfaces near it, moved by `n₁` and `n₂`, are nearly complex
for structures near `S`, which differ nearly by `Ξ`.  Then the difference of `n₁` and `n₂` nearly
solves the linear equation, up to tangent vectors of the surface. -/
theorem norm_apply_le_of_moved {V D₁ D₂ A₁ A₂ : ℂ →L[ℝ] ℝ × F} {P₁ P₂ : F × F →L[ℝ] F}
    {S S₁ S₂ S₃ : ℝ × F →L[ℝ] ℝ × F} {T : F →L[ℝ] ℝ × F →L[ℝ] ℝ × F} {L : ℝ × F →L[ℝ] ℂ}
    {R Ξ K K₂ : F →L[ℝ] F} {n₁ n₂ : ℝ × F} {y : F} {x θ β : ℝ} {a c₁ c₂ : ℂ} (hM : 1 ≤ M)
    (hε : 0 ≤ ε) (hεM : 24 * M ^ 3 * ε ≤ 1) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hx : 0 ≤ x) (hθ : 0 ≤ θ)
    (ha : a ≠ 0) (hV0 : V a ≠ 0) (hVM : ‖V a‖ ≤ M) (hL : ∀ c, L (V c) = 0)
    (hLM : ∀ w, ‖L w‖ ≤ M * ‖w‖)
    (hSM : ‖S‖ ≤ M) (hTM : ‖T‖ ≤ M) (hSV : ∀ c, S (V c) = V (I * c)) (hn₁ : ‖n₁‖ ≤ ε * g)
    (hn₂ : ‖n₂‖ ≤ ε * g) (hD₁ : ∀ c, ‖D₁ c‖ ≤ ε * g * ‖V c‖) (hD₂ : ∀ c, ‖D₂ c‖ ≤ ε * g * ‖V c‖)
    (hP₁ : ∀ a b, ‖P₁ (a, b) - (a + b)‖ ≤ ‖n₁‖ * (‖a‖ + M * ‖b‖))
    (hP₂ : ∀ a b, ‖P₂ (a, b) - (a + b)‖ ≤ ‖n₂‖ * (‖a‖ + M * ‖b‖))
    (hP : ∀ a b, ‖P₂ (a, b) - P₁ (a, b)‖ ≤ ‖n₂ - n₁‖ * (ε * ‖a‖ + M * ‖b‖))
    (hA₁ : ∀ c, A₁ c = ((V c).1 + (D₁ c).1, P₁ ((V c).2, (D₁ c).2)))
    (hA₂ : ∀ c, A₂ c = ((V c).1 + (D₂ c).1, P₂ ((V c).2, (D₂ c).2)))
    (hy : ‖y - (n₂ - n₁).2‖ ≤ ε * ‖n₂ - n₁‖) (hS₁ : ‖S₁ - S‖ ≤ ε)
    (hS₃ : ‖S₃ - S₁ - T y‖ ≤ ε * ‖y‖) (hS₂ : ∀ w, S₂ w - S₃ w = (0, R w.2))
    (hR : ∀ u, R (K₂ (K₂ u)) = -R u) (hΞ : ∀ u, Ξ (K (K u)) = -Ξ u) (hRΞ : ‖R - Ξ‖ ≤ ε * x + θ)
    (hΞM : ‖Ξ‖ ≤ M * x) (hK : ‖K‖ ≤ M) (hK₂ : ‖K₂ - K‖ ≤ M * (ε * g)) (hu : ‖K (V a).2‖ ≤ M * g)
    (h₁ : ‖S₁ (A₁ a) - A₁ c₁‖ ≤ β) (h₂ : ‖S₂ (A₂ a) - A₂ c₂‖ ≤ β) :
    ‖L (S ((D₂ - D₁) a) - (D₂ - D₁) (I * a) + (T (n₂ - n₁).2 (V a) + (0, Ξ (V a).2)))‖ ≤
      7000 * M ^ 8 *
        (ε * (‖n₂ - n₁‖ + ‖(D₂ - D₁) a‖ + ‖(D₂ - D₁) (I * a)‖ + x * g) + θ * g + β) := by
  let m : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℂ).smulRight a
  have hm1 : m 1 = a := one_smul ℂ a
  have hmc (c : ℂ) : m (c / a) = c := div_mul_cancel₀ c ha
  have key := norm_apply_le_of_moved_one (V := V.comp m) (D₁ := D₁.comp m) (D₂ := D₂.comp m)
    (A₁ := A₁.comp m) (A₂ := A₂.comp m) (c₁ := c₁ / a) (c₂ := c₂ / a) (β := β) (L := L) hM hε hεM
    hg hg1 hx hθ (by rwa [ContinuousLinearMap.comp_apply, hm1])
    (by rwa [ContinuousLinearMap.comp_apply, hm1]) (fun c => hL (m c)) hLM hSM hTM
    (fun c => (hSV (m c)).trans (congrArg V (mul_assoc I c a).symm)) hn₁ hn₂ (fun c => hD₁ (m c))
    (fun c => hD₂ (m c)) hP₁ hP₂ hP (fun c => hA₁ (m c)) (fun c => hA₂ (m c)) hy hS₁ hS₃ hS₂ hR hΞ
    hRΞ hΞM hK hK₂ (by rwa [ContinuousLinearMap.comp_apply, hm1])
    (by rwa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hm1, hmc])
    (by rwa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hm1, hmc])
  rwa [← ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hm1] at key

end FarFloer.Taubes
