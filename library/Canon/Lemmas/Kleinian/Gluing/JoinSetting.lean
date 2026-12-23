/-
One element at a typical point: entries, trace and the charts of the two domains.
-/
import Canon.Lemmas.Kleinian.Gluing.DisplacementTrace
import Canon.Lemmas.Kleinian.Gluing.LowerLeftBound
import Canon.Lemmas.Kleinian.Gluing.TypicalFrame
import Canon.Lemmas.Kleinian.Uniformisation.JordanDomain

/-!
# A transformation of an invariant subdomain seen from a typical point

An invariant subdomain through a typical point has at each point a smaller scale than the domain
and is the farther for it.  So a transformation of the subdomain that moves the typical point
boundedly has bounded entries there.

## Main results

* `Kleinian.Gluing.norm_deriv_le_of_image_subset`: the scale of a subdomain.
* `Kleinian.Gluing.exists_eq_of_image_subset`: the Schwarz lemma for the two charts.
* `Kleinian.Gluing.exists_entries_le_of_frame`: the entries.
-/

open Complex Metric Set Kleinian.Deformation Kleinian.Univalent
open scoped MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- A univalent image of the disc inside another one with the same centre has at most a multiple of
the scale of the other. -/
theorem norm_deriv_le_of_image_subset {f k : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hfi : InjOn f (ball 0 1)) (hk : DifferentiableOn ℂ k (ball 0 1)) (hki : InjOn k (ball 0 1))
    (h0 : k 0 = f 0) (hsub : k '' ball 0 1 ⊆ f '' ball 0 1) :
    ‖deriv k 0‖ ≤ 320 * ‖deriv f 0‖ := by
  have h := le_mul_norm_deriv one_pos hf hfi (d := 1 * ‖deriv k 0‖ / 320)
    (h0 ▸ (ball_subset_image hk hki).trans hsub)
  linarith

/-- The Schwarz lemma: a point of the smaller domain is no farther from the centre in the larger
one. -/
theorem exists_eq_of_image_subset {f k : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hfi : InjOn f (ball 0 1)) (hk : DifferentiableOn ℂ k (ball 0 1)) (h0 : k 0 = f 0)
    (hsub : k '' ball 0 1 ⊆ f '' ball 0 1) {u : ℂ} (hu : ‖u‖ < 1) :
    ∃ v : ℂ, ‖v‖ ≤ ‖u‖ ∧ f v = k u := by
  set F : ℂ → ℂ := Function.invFunOn f (ball 0 1) ∘ k with hF
  have hmaps : MapsTo k (ball 0 1) (f '' ball 0 1) := fun z hz => hsub (mem_image_of_mem k hz)
  have hFd : DifferentiableOn ℂ F (ball 0 1) :=
    (Kleinian.Uniformisation.differentiableOn_invFunOn isOpen_ball hf hfi).comp hk hmaps
  have hFm : MapsTo F (ball 0 1) (closedBall 0 1) := fun z hz =>
    ball_subset_closedBall (Function.invFunOn_mem (hmaps hz))
  have hF0 : F 0 = 0 := by
    rw [hF, Function.comp_apply, h0]
    exact hfi.leftInvOn_invFunOn (mem_ball_self one_pos)
  exact ⟨F u, norm_le_norm_of_mapsTo_ball hFd hFm hF0 hu,
    Function.invFunOn_eq (hmaps (mem_ball_zero_iff.2 hu))⟩

/-- An element that moves the typical point boundedly in an invariant subdomain has bounded
entries in the frame. -/
theorem exists_entries_le_of_frame (C : ℝ → ℝ) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ K : ℝ, ∃ η₀ > 0, ∀ (η : ℝ) (Γ : Set SL(2, ℂ)) (f k φ μ : ℂ → ℂ) (g : SL(2, ℂ)),
      η ≤ η₀ → 0 ≤ η → TypicalFrame C η Γ f φ μ → g ∈ Γ → DifferentiableOn ℂ k (ball 0 1) →
      InjOn k (ball 0 1) → k 0 = 0 → k '' ball 0 1 ⊆ f '' ball 0 1 →
      (∀ ζ ∈ ball (0 : ℂ) 1, g 1 0 * k ζ + g 1 1 ≠ 0) →
      moebiusMap g '' (k '' ball 0 1) = k '' ball 0 1 →
      (∃ u, ‖u‖ ≤ ρ ∧ k u = moebiusMap g (k 0)) → ∀ i j, ‖g i j‖ ≤ K := by
  obtain ⟨B, hB, hbound⟩ := exists_entries_bound hρ
  obtain ⟨L, η₀, hη₀, hL⟩ := exists_lowerLeft_le (C (1 / 2)) B (R := 1 / 640) (by norm_num)
  refine ⟨max (320 * B) (max B L), η₀ / (max (C 0) 0 + 1), by positivity,
    fun η Γ f k φ μ g hη hη0 hfr hg hk hki hk0 hsub hpole himage ⟨u, hu, hmove⟩ => ?_⟩
  have hs : deriv k 0 ≠ 0 :=
    StableMappingClass.Moduli.deriv_ne_zero_of_injOn isOpen_ball hk hki (mem_ball_self one_pos)
  obtain ⟨-, hb⟩ := hbound k g hk hki hpole himage u hu hmove (Units.mk0 _ hs) rfl
  obtain ⟨e₀, e₁, -, e₃⟩ := inCoordinate_apply (0 : ℂ) (Units.mk0 _ hs) g
  rw [hk0] at hb
  have ha : ‖g 0 0‖ ≤ B := by simpa [e₀] using hb 0 0
  have hd : ‖g 1 1‖ ≤ B := by simpa [e₃] using hb 1 1
  have hscale : ‖deriv k 0‖ ≤ 320 := by
    have := norm_deriv_le_of_image_subset hfr.differentiableOn_chart hfr.injOn_chart hk hki
      (hk0.trans hfr.chart_zero.symm) hsub
    simpa [hfr.deriv_chart_zero] using this
  have hbb : ‖g 0 1‖ ≤ 320 * B := by
    have h := hb 0 1
    rw [e₁, norm_div, norm_neg, Units.val_mk0, div_le_iff₀ (norm_pos_iff.2 hs)] at h
    have hq : ‖g 0 1‖ = ‖fixedPolynomial g 0‖ := by simp [fixedPolynomial]
    rw [hq, mul_comm 320]
    exact h.trans (mul_le_mul_of_nonneg_left hscale hB.le)
  have hsubset : ball (0 : ℂ) (1 / 640) ⊆ f '' ball 0 (1 / 2) := by
    have hsub' : ball (0 : ℂ) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
    have h := ball_subset_image (hfr.differentiableOn_chart.mono hsub')
      (hfr.injOn_chart.mono hsub')
    rw [hfr.chart_zero, hfr.deriv_chart_zero, norm_one] at h
    refine Subset.trans ?_ h
    norm_num
  have hc : ‖g 1 0‖ ≤ L := by
    refine hL φ μ g
      (hfr.differentiableOn.mono (hsubset.trans (image_mono (ball_subset_ball (by norm_num)))))
      (fun z hz => ?_) hfr.apply_zero hfr.measurable hfr.norm_coefficient_le
      (hfr.invariant g hg) (fun r hr hr' => (hfr.loss_scale_le r hr hr').trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg r)))) ha hd
    · obtain ⟨w, hw, rfl⟩ := hsubset hz
      exact hfr.norm_le _ (by norm_num) w (ball_subset_closedBall hw)
    · calc C 0 * η ≤ (max (C 0) 0 + 1) * η :=
            mul_le_mul_of_nonneg_right (by linarith [le_max_left (C 0) 0]) hη0
        _ ≤ (max (C 0) 0 + 1) * (η₀ / (max (C 0) 0 + 1)) :=
            mul_le_mul_of_nonneg_left hη (by positivity)
        _ = η₀ := mul_div_cancel₀ _ (by positivity)
  intro i j
  fin_cases i <;> fin_cases j
  · exact ha.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact hbb.trans (le_max_left _ _)
  · exact hc.trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact hd.trans ((le_max_left _ _).trans (le_max_right _ _))

end Kleinian.Gluing
