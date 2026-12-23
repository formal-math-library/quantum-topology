/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Kontsevich.FramedLimit.FormBounds
import Canon.Lemmas.Kontsevich.FramedLimit.FormLimit
import Canon.Lemmas.Kontsevich.FramedLimit.WordMajorant

/-!
# The integrals of the words without isolated chord converge

As the push-off of a framed Morse knot approaches the knot, the iterated integral of a word of
chords between the edges of the knot and those of the push-off tends to the iterated integral of
the word in the picture of the knot, if the chord diagram of the word has no isolated chord.  The
forms converge at every height, and they are bounded uniformly by one function whose product over
the letters of the word is integrable.

## Main results

* `Kontsevich.FramedLimit.IsPushFamily.measurable_form`: the forms are measurable functions of the
  height.
* `Kontsevich.FramedLimit.IsPushFamily.exists_letterBound`: the uniform bound of the forms.
* `Kontsevich.FramedLimit.IsPushFamily.tendsto_setIntegral_form`: the iterated integrals converge.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace Kontsevich.FramedLimit

open Invariance

variable {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {G : ℝ → Knot3} {c : ℕ}
    {s : Fin (c + 1) → ℝ} {up : Fin c → Bool} {ξ : Fin c → ℝ → ℝ → ℝ} {δ : ℝ}

/-- The signs of the letters of a word, taken out of a product over its letters, give the sign of
the word. -/
theorem prod_sign_mul {m : ℕ} (up : Fin c → Bool) (w : Fin m → Fin c × Fin c) (κ : ℂ)
    (x : Fin m → ℂ) :
    ∏ j, κ * ((bif up (w j).1 then 1 else -1) * (bif up (w j).2 then 1 else -1)) * x j =
      κ ^ m * (wordSign up w : ℂ) * ∏ j, x j := by
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, wordSign, Int.cast_prod]
  congr 2
  refine Finset.prod_congr rfl fun j _ => ?_
  cases up (w j).1 <;> cases up (w j).2 <;> simp

/-- The term at a common critical point is at most the inverse distance to the critical level. -/
theorem tipPole_le_inv {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) : tipPole u x ≤ x⁻¹ := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [tipPole]
  · refine inv_anti₀ hx ?_
    nlinarith [Real.mul_self_sqrt hx.le, mul_nonneg (Real.sqrt_nonneg x) hu]

namespace IsPushFamily

/-- The forms of the chords between the knot and a push-off are measurable functions of the
height. -/
theorem measurable_form (h : IsPushFamily K G s up ξ δ) {u : ℝ} (hu : u ∈ Ioo (-δ) δ)
    (q : Fin c × Fin c) : Measurable ((pushChords G s up ξ u).form q) := by
  classical
  have hpos : ∀ {v}, v ∈ Ioo (-δ) δ → ∀ e : Fin c, ∃ a : ℝ → ℂ, Measurable a ∧
      ∀ t, (pushPicture G s up ξ v).Alive e t → a t = (pushPicture G s up ξ v).pos e t :=
    fun {v} hv e => ⟨(Ioo ((pushPicture G s up ξ v).lo e) ((pushPicture G s up ξ v).hi e)).piecewise
      ((pushPicture G s up ξ v).pos e) 0,
      ((h.isMorseLike hv).smooth e).continuousOn.measurable_piecewise continuousOn_const
        measurableSet_Ioo, fun t ht => piecewise_eq_of_mem _ _ _ ht⟩
  obtain ⟨a, ha, haeq⟩ := hpos h.zero_mem q.1
  obtain ⟨b, hb, hbeq⟩ := hpos hu q.2
  have hS : MeasurableSet {t | (pushPicture G s up ξ 0).Alive q.1 t ∧
      (pushPicture G s up ξ u).Alive q.2 t} := measurableSet_Ioo.inter measurableSet_Ioo
  convert Measurable.ite hS ((((measurable_deriv ((pushPicture G s up ξ 0).pos q.1)).sub
    (measurable_deriv ((pushPicture G s up ξ u).pos q.2))).div (ha.sub hb)).const_mul
      ((4 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((bif up q.1 then 1 else -1) * (bif up q.2 then 1 else -1))))
    (measurable_const (a := (0 : ℂ))) using 1
  funext t
  refine ite_congr rfl (fun ht => ?_) fun _ => rfl
  simp only [Pi.div_apply, Pi.sub_apply, haeq t ht.1, hbeq t ht.2]
  rfl

/-- The forms of the chords between different edges of the knot and of its push-offs are bounded
uniformly: by one constant times the weights of the edges and the inverse distances to the critical
levels. -/
theorem exists_letterBound (h : IsPushFamily K G s up ξ δ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ u in 𝓝[>] 0, ∀ (q : Fin c × Fin c) (t : ℝ),
      ‖(pushChords G s up ξ u).form q t‖ ≤ (pushPicture G s up ξ 0).letterBound C q t := by
  obtain ⟨C, δ', hC, hδ', hδ'δ, hle⟩ := h.exists_form_bound
  refine ⟨C, hC.le, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ'] with u hu q t
  have huδ : u ∈ Ioo (-δ) δ := mem_Ioo_neg_of_mem_Ioo ⟨hu.1, hu.2.trans_le hδ'δ⟩
  have hpole : ∀ x : ℝ, C * tipPole u |x| ≤ C / |x| := fun x =>
    mul_le_mul_of_nonneg_left (tipPole_le_inv hu.1.le (abs_nonneg x)) hC.le
  have hite : ∀ (p : Prop) [Decidable p] (x : ℝ),
      (if p then C * tipPole u |x| else 0) ≤ if p then C / |x| else 0 := fun p _ x => by
    split_ifs
    exacts [hpole x, le_rfl]
  by_cases hal : (pushPicture G s up ξ 0).Alive q.1 t ∧ (pushPicture G s up ξ 0).Alive q.2 t
  · exact ((hle u hu q.1 q.2 t hal.1 hal.2).trans
      (add_le_add (add_le_add le_rfl (hite _ _)) (hite _ _))).trans_eq (if_pos hal).symm
  · exact (norm_eq_zero.2 (h.form_eq_zero huδ hal)).trans_le (if_neg hal).ge

/-- **The integrals of the words without isolated chord converge.**  As the push-off approaches the
knot, the iterated integral of a word without isolated chord tends to `(4πi)⁻¹` to the number of
its letters times its sign times its iterated integral in the picture of the knot. -/
theorem tendsto_setIntegral_form (h : IsPushFamily K G s up ξ δ) {m : ℕ}
    (w : Fin m → Fin c × Fin c) (hw : ∀ j, (w j).1 ≠ (w j).2)
    (hD : ¬ (wordDiagram up w).HasIsolatedChord) :
    Tendsto (fun u => ∫ τ in {τ : Fin m → ℝ | StrictAnti τ},
        ∏ j, (pushChords G s up ξ u).form (w j) (τ j)) (𝓝[>] 0)
      (𝓝 (((4 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m * (wordSign up w : ℂ) *
        (pushPicture G s up ξ 0).wordIntegral w)) := by
  obtain ⟨C, hC, hb⟩ := h.exists_letterBound
  have hmem : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo (-δ) δ :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds h.zero_mem.1 h.pos)
  unfold Picture.wordIntegral
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun τ => ∏ j, (pushPicture G s up ξ 0).letterBound C (w j) (τ j)) ?_ ?_
    ((h.isMorseLike h.zero_mem).integrableOn_prod_letterBound w hw hD hC) ?_
  · filter_upwards [hmem] with u hu
    exact (Finset.measurable_prod _ fun j _ =>
      (h.measurable_form hu (w j)).comp (measurable_pi_apply j)).aestronglyMeasurable
  · filter_upwards [hb] with u hu
    refine Eventually.of_forall fun τ => ?_
    rw [norm_prod]
    exact Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => hu _ _
  · refine Eventually.of_forall fun τ => ?_
    by_cases hal : ∀ j, (pushPicture G s up ξ 0).Alive (w j).1 (τ j) ∧
        (pushPicture G s up ξ 0).Alive (w j).2 (τ j)
    · have hx : (pushPicture G s up ξ 0).wordIntegrand w τ =
          ∏ j, (pushPicture G s up ξ 0).form (w j) (τ j) :=
        Finset.prod_congr rfl fun j _ => if_pos (hal j)
      rw [hx, ← prod_sign_mul]
      exact tendsto_finsetProd Finset.univ fun j _ => h.tendsto_form (hw j) (hal j).1 (hal j).2
    · rw [Picture.wordIntegrand_eq_zero _ _ _ hal, mul_zero]
      refine tendsto_nhds_of_eventually_eq ?_
      obtain ⟨j, hj⟩ := not_forall.1 hal
      filter_upwards [hmem] with u hu
      exact Finset.prod_eq_zero (Finset.mem_univ j) (h.form_eq_zero hu hj)

end IsPushFamily

end Kontsevich.FramedLimit

end
