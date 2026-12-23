/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Kontsevich.FramedLimit.ChartRatio
import Canon.Lemmas.Kontsevich.FramedLimit.PushVelocity

/-!
# Uniform bounds of the forms between a knot and its push-offs

Let `K_u` be the push-offs of a framed Morse knot `K` whose framing is horizontal to first order at
the critical points.  The form of an edge of `K` and an edge of `K_u` is bounded by a constant times
the weights of the two edges, uniformly in `u`, also if it is the same edge: then the distance of
the two points and the difference of their slopes are both of the order `u`.  Only at a critical
point at which the two edges meet is there a further term, a constant over `x * (x + u)`, where `x`
is the square root of the distance to the critical level.

## Main definitions

* `Kontsevich.FramedLimit.tipPole`: this term.

## Main results

* `Kontsevich.FramedLimit.IsPushFamily.exists_form_bound`: the uniform bound.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Kontsevich.FramedLimit

open Invariance

variable {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {G : ℝ → Knot3} {c : ℕ}
    {s : Fin (c + 1) → ℝ} {up : Fin c → Bool} {ξ : Fin c → ℝ → ℝ → ℝ} {δ : ℝ}

/-- The bound of the form of the two edges at a critical point, at the distance `x` from the
critical level, for the push-off by `u`. -/
def tipPole (u x : ℝ) : ℝ := (√x * (√x + u))⁻¹

/-- The coefficient of `dt` in `d log (ζ - ζ')`, for the edge `e` of the knot and the edge `f` of
the copy at the time `u`. -/
def mixedRatio (G : ℝ → Knot3) (s : Fin (c + 1) → ℝ) (up : Fin c → Bool)
    (ξ : Fin c → ℝ → ℝ → ℝ) (e f : Fin c) (u t : ℝ) : ℂ :=
  (deriv ((pushPicture G s up ξ 0).pos e) t - deriv ((pushPicture G s up ξ u).pos f) t) /
    ((pushPicture G s up ξ 0).pos e t - (pushPicture G s up ξ u).pos f t)

/-- The form of a chord is at most the coefficient of `dt` in `d log (ζ - ζ')`. -/
theorem norm_form_le_norm_mixedRatio (e f : Fin c) (u t : ℝ) :
    ‖(pushChords G s up ξ u).form (e, f) t‖ ≤ ‖mixedRatio G s up ξ e f u t‖ := by
  classical
  have hsign : ∀ b : Bool, ‖(bif b then 1 else -1 : ℂ)‖ = 1 := fun b => by cases b <;> simp
  have hpi : ‖(4 * (Real.pi : ℂ) * Complex.I)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    refine inv_le_one_of_one_le₀ ?_
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, mul_one]
    have := Real.one_le_pi_div_two
    norm_num
    linarith
  show ‖if _ then _ else _‖ ≤ _
  split_ifs
  · rw [norm_mul, norm_mul, norm_mul, hsign, hsign, mul_one, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) hpi
  · rw [norm_zero]
    exact norm_nonneg _

/-- The value and the slope of a function that a chart presents in the square root of the distance
to a level. -/
theorem deriv_eq_of_sqrt_chart {ζ φ : ℝ → ℂ} {κ L δ t : ℝ} (hκ : κ = 1 ∨ κ = -1)
    (hφ : Differentiable ℝ φ) (hζ : ∀ v ∈ Ioo (0 : ℝ) δ, ζ (L + κ * v ^ 2) = φ v)
    (ht : 0 < κ * (t - L)) (hv : √(κ * (t - L)) < δ) :
    ζ t = φ (√(κ * (t - L))) ∧
      deriv ζ t = (κ / (2 * √(κ * (t - L)))) • deriv φ (√(κ * (t - L))) := by
  have hval : ∀ t', 0 < κ * (t' - L) → √(κ * (t' - L)) < δ → ζ t' = φ (√(κ * (t' - L))) := by
    intro t' h1 h2
    rw [← hζ _ ⟨Real.sqrt_pos.2 h1, h2⟩, Real.sq_sqrt h1.le]
    congr 1
    rcases hκ with rfl | rfl <;> ring
  refine ⟨hval t ht hv, ?_⟩
  have hc : ContinuousAt (fun t' : ℝ => κ * (t' - L)) t := by fun_prop
  have heq : ζ =ᶠ[𝓝 t] fun t' => φ (√(κ * (t' - L))) := by
    filter_upwards [hc.eventually (Ioi_mem_nhds ht),
      (Real.continuous_sqrt.continuousAt.comp hc).eventually (Iio_mem_nhds hv)] with t' h1 h2
    exact hval t' h1 h2
  have hin : HasDerivAt (fun t' : ℝ => √(κ * (t' - L))) (κ / (2 * √(κ * (t - L)))) t := by
    have := (((hasDerivAt_id' t).sub_const L).const_mul κ).sqrt ht.ne'
    rwa [mul_one] at this
  rw [heq.deriv_eq]
  exact ((hφ _).hasDerivAt.scomp t hin).deriv

/-- The edges before and after a critical point are different. -/
theorem IsPushFamily.finRotate_ne (h : IsPushFamily K G s up ξ δ) (p : Fin c) :
    finRotate c p ≠ p := by
  intro hp
  have h1 := h.isArcData.up_rotate h.zero_mem p
  rw [hp] at h1
  cases hup : up p <;> rw [hup] at h1 <;> exact absurd h1 (by decide)

/-- **The bound at a critical point.**  Near a critical level the ratio of the difference of the
slopes and of the difference of the positions of two edges that end at the critical point, one of
the knot and one of its push-off, is bounded by the inverse square root of the distance to the
level if the two edges have the same number, and by `tipPole` otherwise. -/
theorem IsPushFamily.exists_tip_ratio (h : IsPushFamily K G s up ξ δ) (p : Fin c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℝ × ℝ in 𝓝 (0, (pushPicture G s up ξ 0).tipLevel p), 0 < y.1 →
      ∀ e f : Fin c, (e = p ∨ e = finRotate c p) → (f = p ∨ f = finRotate c p) →
        (pushPicture G s up ξ 0).Alive e y.2 → (pushPicture G s up ξ 0).Alive f y.2 →
          ‖mixedRatio G s up ξ e f y.1 y.2‖ ≤
            C * if e = f then (√|y.2 - (pushPicture G s up ξ 0).tipLevel p|)⁻¹
              else tipPole y.1 |y.2 - (pushPicture G s up ξ 0).tipLevel p| := by
  obtain ⟨w, ρ, δ₁, hδ₁, hδ₁δ, hw, hρ, htip⟩ := h.exists_tipCharts
  have hΛ : Ioo (-δ₁) δ₁ ⊆ Ioo (-δ) δ := Ioo_subset_Ioo (neg_le_neg hδ₁δ) hδ₁δ
  have hD := isArcData_mono h.isArcData hΛ
  set L : ℝ := (pushPicture G s up ξ 0).tipLevel p with hL
  set κ : ℝ := if up p = true then -1 else 1 with hκ
  have hκ' : κ = 1 ∨ κ = -1 := by
    rw [hκ]
    split_ifs <;> simp
  set g : ℝ → ℝ → ℂ := tipChart G (fun _ => s p.succ) (w p) with hg
  have hgs : ContDiff ℝ ∞ fun q : ℝ × ℝ => g q.1 q.2 :=
    contDiff_tipChart h.isArcData.smooth contDiff_const (hw p)
  have h0 : (0 : ℝ) ∈ Ioo (-δ₁) δ₁ := ⟨neg_lt_zero.2 hδ₁, hδ₁⟩
  obtain ⟨M, hM, hMinj⟩ := h.exists_hasStrictFDerivAt_tipChart p (hw p) (htip p 0 h0 0 h0).1.ne'
  obtain ⟨C, r₀, hC, hr₀, hCb⟩ := exists_chart_ratio_bound hgs hM hMinj
  have hlev : ∀ u ∈ Ioo (-δ₁) δ₁, ∀ v : ℝ,
      (pushPicture G s up ξ u).tipHeight p v = L + κ * v ^ 2 := by
    intro u hu v
    have h1 := IsArcData.tipHeight_eq (G := G) (σ := fun j _ => s j) (up := up) (ξ := ξ) u p v
    rw [h.height_eq_height_zero (hΛ hu), ← IsArcData.tipLevel_eq (up := up) (ξ := ξ)
      (σ := fun j _ => s j) 0 p] at h1
    exact h1
  have hsign : ∀ e : Fin c, (e = p ∨ e = finRotate c p) → ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (σ = -1 ↔ e = p) ∧ ∀ u ∈ Ioo (-δ₁) δ₁, ∀ v ∈ Ioo (0 : ℝ) δ₁,
        (pushPicture G s up ξ u).pos e (L + κ * v ^ 2) = g u (σ * v) := by
    rintro e (rfl | rfl)
    · refine ⟨-1, Or.inr rfl, by simp, fun u hu v hv => ?_⟩
      rw [← hlev u hu, neg_one_mul]
      exact hD.pos_tipHeight_left (fun _ _ => hρ) htip hu e hv
    · refine ⟨1, Or.inl rfl, ⟨fun h1 => absurd h1 (by norm_num), fun h1 =>
        absurd h1 (h.finRotate_ne p)⟩, fun u hu v hv => ?_⟩
      rw [← hlev u hu, one_mul]
      exact hD.pos_tipHeight_right (fun _ _ => hρ) htip hu p hv
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_mem_and_sqrt_lt isOpen_univ (continuousOn_const (c := L))
    (mem_univ (0 : ℝ)) (lt_min hr₀ hδ₁)] with y hy hy0 e f he hf hae haf
  obtain ⟨u, t⟩ := y
  simp only [mem_univ, sub_zero, true_and, lt_min_iff] at hy hy0 hae haf ⊢
  obtain ⟨⟨hur, huδ⟩, hrr, hrδ⟩ := hy
  rw [abs_of_pos hy0] at hur huδ
  have hu : u ∈ Ioo (-δ₁) δ₁ := ⟨by linarith, huδ⟩
  have hpos : 0 < κ * (t - L) := h.isMorseLikeOn.tip_side he h.zero_mem hae
  have habs : |t - L| = κ * (t - L) := abs_eq_sign_mul hκ' hpos
  rw [habs] at hrr hrδ ⊢
  obtain ⟨σ, hσ, hσe, hσg⟩ := hsign e he
  obtain ⟨σ', hσ', hσf, hσg'⟩ := hsign f hf
  have hef : σ = σ' ↔ e = f := by
    have hp := h.finRotate_ne p
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl
    · simp [hσe.2 rfl, hσf.2 rfl]
    · refine iff_of_false (fun h1 => hp (hσf.1 (h1 ▸ hσe.2 rfl))) hp.symm
    · refine iff_of_false (fun h1 => hp (hσe.1 (h1.trans (hσf.2 rfl)))) hp
    · refine iff_of_true ?_ rfl
      rcases hσ with rfl | rfl
      · rcases hσ' with rfl | rfl
        · rfl
        · exact absurd (hσf.1 rfl) hp
      · exact absurd (hσe.1 rfl) hp
  have hdiff : ∀ u : ℝ, Differentiable ℝ (g u) := fun u =>
    (hgs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hd : ∀ (u τ : ℝ), Differentiable ℝ fun v => g u (τ * v) := fun u τ =>
    (hdiff u).comp (differentiable_id.const_mul τ)
  obtain ⟨h1, h2⟩ := deriv_eq_of_sqrt_chart hκ' (hd 0 σ) (hσg 0 h0) hpos hrδ
  obtain ⟨h3, h4⟩ := deriv_eq_of_sqrt_chart hκ' (hd u σ') (hσg' u hu) hpos hrδ
  have hr : 0 < √(κ * (t - L)) := Real.sqrt_pos.2 hpos
  have hb := hCb u ⟨hy0, hur⟩ _ ⟨hr, hrr⟩ σ σ' hσ hσ'
  unfold mixedRatio
  rw [h1, h2, h3, h4, deriv_comp_mul_left, deriv_comp_mul_left, ← smul_sub, norm_div, norm_smul,
    Real.norm_eq_abs]
  unfold tipPole
  set r : ℝ := √(κ * (t - L)) with hrdef
  have hκr : |κ / (2 * r)| ≤ r⁻¹ := by
    have hκ1 : |κ| = 1 := by rcases hκ' with h1 | h1 <;> simp [h1]
    rw [abs_div, hκ1, abs_of_pos (by positivity), one_div]
    exact inv_anti₀ hr (by linarith)
  have hX : (0 : ℝ) ≤ if e = f then r⁻¹ else (r * (r + u))⁻¹ := by
    split_ifs <;> positivity
  refine div_le_of_le_mul₀ (norm_nonneg _) (mul_nonneg hC.le hX) ?_
  refine (mul_le_mul hκr hb (norm_nonneg _) (by positivity)).trans_eq ?_
  by_cases h5 : e = f
  · rw [if_pos h5, if_pos (hef.2 h5)]
    ring
  · rw [if_neg h5, if_neg (fun h6 => h5 (hef.1 h6)), mul_inv, add_comm r u]
    ring

/-- The weight of an edge is at least the inverse square root of its length. -/
theorem inv_sqrt_length_le_edgeWeight {M : Picture} {e : Fin M.c} {t : ℝ} (ht : M.Alive e t) :
    (√(M.hi e - M.lo e))⁻¹ ≤ M.edgeWeight e t :=
  (inv_anti₀ (Real.sqrt_pos.2 (sub_pos.2 ht.1))
    (Real.sqrt_le_sqrt (sub_le_sub_right ht.2.le _))).trans
      (le_add_of_nonneg_right (inv_nonneg.2 (Real.sqrt_nonneg _)))

/-- **The bound inside an edge.**  Near a height inside an edge the ratio for this edge of the knot
and the same edge of its push-off is bounded. -/
theorem IsPushFamily.exists_interior_ratio (h : IsPushFamily K G s up ξ δ) {e : Fin c} {t₀ : ℝ}
    (ht₀ : (pushPicture G s up ξ 0).Alive e t₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℝ × ℝ in 𝓝 (0, t₀), 0 < y.1 →
      ‖mixedRatio G s up ξ e e y.1 y.2‖ ≤ C := by
  obtain ⟨L, hL, hL0⟩ := h.exists_hasStrictFDerivAt_pos e ht₀
  obtain ⟨k, hk, hkev⟩ := exists_le_norm_sub_time hL hL0
  have hUo := h.isMorseLikeOn.isOpen_alive isOpen_Ioo e
  have hmem : ((0 : ℝ), t₀) ∈ {p : ℝ × ℝ | p.1 ∈ Ioo (-δ) δ ∧
      (arcFamily G (fun j _ => s j) up ξ).lo e p.1 < p.2 ∧
        p.2 < (arcFamily G (fun j _ => s j) up ξ).hi e p.1} := ⟨h.zero_mem, ht₀⟩
  have hD : ContDiffAt ℝ 1
      (fun p : ℝ × ℝ => deriv ((pushPicture G s up ξ p.1).pos e) p.2) (0, t₀) := by
    have h1 := ((h.isMorseLikeOn.smooth e).fderiv_of_isOpen (m := 1) hUo (by norm_cast)).clm_apply
      (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))
    refine ContDiffOn.contDiffAt (h1.congr fun p hp => ?_) (hUo.mem_nhds hmem)
    exact (hasDerivAt_snd_of_contDiffOn hUo (h.isMorseLikeOn.smooth e) hp).deriv
  obtain ⟨M, S, hS, hM⟩ := hD.exists_lipschitzOnWith
  have hS0 : ∀ᶠ y : ℝ × ℝ in 𝓝 (0, t₀), ((0 : ℝ), y.2) ∈ S :=
    (Continuous.tendsto' (by fun_prop) _ _ rfl :
      Tendsto (fun y : ℝ × ℝ => ((0 : ℝ), y.2)) (𝓝 (0, t₀)) (𝓝 (0, t₀))).eventually hS
  refine ⟨M / k + 1, by positivity, ?_⟩
  filter_upwards [hkev, hS, hS0] with y h1 h2 h3 hy
  have h4 := hM.dist_le_mul _ h3 _ h2
  have h5 : dist ((0 : ℝ), y.2) y = y.1 := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hy, max_eq_left hy.le]
  rw [h5, dist_eq_norm] at h4
  rw [zero_sub, abs_neg, abs_of_pos hy] at h1
  unfold mixedRatio
  rw [norm_div]
  refine div_le_of_le_mul₀ (norm_nonneg _) (by positivity) ?_
  calc _ ≤ M * y.1 := h4
    _ = M / k * (k * y.1) := by field_simp
    _ ≤ M / k * _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- **The bound away from a common critical point.**  Near a level at which two different edges do
not meet in a critical point the ratio is bounded by the weights of the edges. -/
theorem IsPushFamily.exists_apart_ratio (h : IsPushFamily K G s up ξ δ) {e f : Fin c} (hef : e ≠ f)
    {t₀ : ℝ}
    (he : (pushPicture G s up ξ 0).lo e ≤ t₀ ∧ t₀ ≤ (pushPicture G s up ξ 0).hi e)
    (hf : (pushPicture G s up ξ 0).lo f ≤ t₀ ∧ t₀ ≤ (pushPicture G s up ξ 0).hi f)
    (hsh : ¬ ∃ p, (e = p ∨ e = finRotate c p) ∧ (f = p ∨ f = finRotate c p) ∧
      (pushPicture G s up ξ 0).tipLevel p = t₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℝ × ℝ in 𝓝 (0, t₀),
      (pushPicture G s up ξ 0).Alive e y.2 → (pushPicture G s up ξ 0).Alive f y.2 →
        ‖mixedRatio G s up ξ e f y.1 y.2‖ ≤ C * ((pushPicture G s up ξ 0).edgeWeight e y.2 +
          (pushPicture G s up ξ 0).edgeWeight f y.2) := by
  have hF := h.isMorseLikeOn
  have h0 := h.zero_mem
  obtain ⟨g, δ', hδ', hg, hsep, htip⟩ := hF.tips
  obtain ⟨ze, De, hDe, hze, hse, hce⟩ := hF.exists_edge_data isOpen_Ioo hδ' hg e h0 he
  obtain ⟨zf, Df, hDf, hzf, hsf, hcf⟩ := hF.exists_edge_data isOpen_Ioo hδ' hg f h0 hf
  have hne : ze ≠ zf := by
    rcases hce with ⟨hae, rfl⟩ | ⟨p, hep, hpt, rfl⟩ <;>
      rcases hcf with ⟨haf, rfl⟩ | ⟨p', hfp', hpt', rfl⟩
    · exact hF.pos_ne 0 h0 e f t₀ hef hae haf
    · subst hpt'
      refine hsep 0 h0 p' e ?_ ?_ hae
      · rintro rfl
        exact hF.not_alive_tipLevel (Or.inl rfl) h0 hae
      · rintro rfl
        exact hF.not_alive_tipLevel (Or.inr rfl) h0 hae
    · subst hpt
      refine (hsep 0 h0 p f ?_ ?_ haf).symm
      · rintro rfl
        exact hF.not_alive_tipLevel (Or.inl rfl) h0 haf
      · rintro rfl
        exact hF.not_alive_tipLevel (Or.inr rfl) h0 haf
    · by_cases hpp : p = p'
      · subst hpp
        exact absurd ⟨p, hep, hfp', hpt⟩ hsh
      · exact htip 0 h0 p p' hpp (hpt.trans hpt'.symm)
  have hΛ : ∀ᶠ y : ℝ × ℝ in 𝓝 (0, t₀), y.1 ∈ Ioo (-δ) δ :=
    continuousAt_fst.eventually (Ioo_mem_nhds h0.1 h0.2)
  have hproj : Tendsto (fun y : ℝ × ℝ => ((0 : ℝ), y.2)) (𝓝 (0, t₀)) (𝓝 (0, t₀)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have hc : 0 < ‖ze - zf‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hnear := fun z : ℂ => Metric.ball_mem_nhds z (ε := ‖ze - zf‖ / 4) (by positivity)
  have h1 := hproj.eventually (eventually_nhdsWithin_iff.1 (hze.eventually (hnear ze)))
  have h2 := eventually_nhdsWithin_iff.1 (hzf.eventually (hnear zf))
  refine ⟨2 * (De + Df) / ‖ze - zf‖ + 1, by positivity, ?_⟩
  filter_upwards [h1, h2, hproj.eventually hse, hsf, hΛ] with y h1 h2 h3 h4 hy hae haf
  have haf' := (h.alive_iff hy f y.2).2 haf
  have e1 := h1 hae
  have e2 := h2 haf'
  have e3 := h3 hae
  have e4 := h4 haf'
  rw [dist_eq_norm] at e1 e2
  change _ ≤ Df * (pushPicture G s up ξ y.1).edgeWeight f y.2 at e4
  rw [h.edgeWeight_eq hy] at e4
  have hw : ∀ i : Fin c, 0 ≤ (pushPicture G s up ξ 0).edgeWeight i y.2 := fun i =>
    add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_nonneg.2 (Real.sqrt_nonneg _))
  have hden : ‖ze - zf‖ / 2 ≤
      ‖(pushPicture G s up ξ 0).pos e y.2 - (pushPicture G s up ξ y.1).pos f y.2‖ := by
    have e5 : ze - zf =
        ((pushPicture G s up ξ 0).pos e y.2 - (pushPicture G s up ξ y.1).pos f y.2) -
          ((pushPicture G s up ξ 0).pos e y.2 - ze) +
          ((pushPicture G s up ξ y.1).pos f y.2 - zf) := by ring
    have e6 := norm_add_le (((pushPicture G s up ξ 0).pos e y.2 -
      (pushPicture G s up ξ y.1).pos f y.2) - ((pushPicture G s up ξ 0).pos e y.2 - ze))
      ((pushPicture G s up ξ y.1).pos f y.2 - zf)
    rw [← e5] at e6
    have e7 := norm_sub_le
      ((pushPicture G s up ξ 0).pos e y.2 - (pushPicture G s up ξ y.1).pos f y.2)
      ((pushPicture G s up ξ 0).pos e y.2 - ze)
    have e1' : ‖(pushPicture G s up ξ 0).pos e y.2 - ze‖ < ‖ze - zf‖ / 4 := e1
    have e2' : ‖(pushPicture G s up ξ y.1).pos f y.2 - zf‖ < ‖ze - zf‖ / 4 := e2
    linarith
  unfold mixedRatio
  rw [norm_div]
  have hWe := hw e
  have hWf := hw f
  refine div_le_of_le_mul₀ (norm_nonneg _) (mul_nonneg (by positivity) (add_nonneg hWe hWf)) ?_
  set We := (pushPicture G s up ξ 0).edgeWeight e y.2
  set Wf := (pushPicture G s up ξ 0).edgeWeight f y.2
  calc _ ≤ De * We + Df * Wf := (norm_sub_le _ _).trans (add_le_add e3 e4)
    _ ≤ (De + Df) * (We + Wf) := by nlinarith [mul_nonneg hDe hWf, mul_nonneg hDf hWe]
    _ = 2 * (De + Df) / ‖ze - zf‖ * (We + Wf) * (‖ze - zf‖ / 2) := by field_simp
    _ ≤ 2 * (De + Df) / ‖ze - zf‖ * (We + Wf) * _ :=
      mul_le_mul_of_nonneg_left hden (mul_nonneg (by positivity) (add_nonneg hWe hWf))
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hWe hWf)

/-- The bound of the form of the edge `e` of a knot and the edge `f` of its push-off by `u`, with
the constant `C`. -/
def mixedBound (M : Picture) (C : ℝ) (e f : Fin M.c) (u t : ℝ) : ℝ :=
  C * (M.edgeWeight e t + M.edgeWeight f t)
    + (if f = finRotate M.c e then C * tipPole u |t - M.tipLevel e| else 0)
    + (if e = finRotate M.c f then C * tipPole u |t - M.tipLevel f| else 0)

/-- The term at a common critical point is not negative. -/
theorem tipPole_nonneg {u : ℝ} (hu : 0 ≤ u) (x : ℝ) : 0 ≤ tipPole u x :=
  inv_nonneg.2 (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) hu))

/-- The weights of edges are not negative. -/
theorem edgeWeight_nonneg (M : Picture) (e : Fin M.c) (t : ℝ) : 0 ≤ M.edgeWeight e t :=
  add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_nonneg.2 (Real.sqrt_nonneg _))

/-- The bound grows with the constant. -/
theorem mixedBound_mono (M : Picture) {C C' : ℝ} (hC : C ≤ C') (e f : Fin M.c) {u : ℝ} (hu : 0 ≤ u)
    (t : ℝ) : mixedBound M C e f u t ≤ mixedBound M C' e f u t := by
  unfold mixedBound
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC (add_nonneg
    (edgeWeight_nonneg M e t) (edgeWeight_nonneg M f t))) ?_) ?_ <;>
  · split_ifs
    · exact mul_le_mul_of_nonneg_right hC (tipPole_nonneg hu _)
    · exact le_rfl

/-- The weights are a part of the bound. -/
theorem edgeWeight_le_mixedBound (M : Picture) {C : ℝ} (hC : 0 ≤ C) (e f : Fin M.c) {u : ℝ}
    (hu : 0 ≤ u) (t : ℝ) :
    C * (M.edgeWeight e t + M.edgeWeight f t) ≤ mixedBound M C e f u t := by
  unfold mixedBound
  have h1 := fun g : Fin M.c => mul_nonneg hC (tipPole_nonneg hu |t - M.tipLevel g|)
  have h2 : 0 ≤ (if f = finRotate M.c e then C * tipPole u |t - M.tipLevel e| else 0) := by
    split_ifs
    exacts [h1 e, le_rfl]
  have h3 : 0 ≤ (if e = finRotate M.c f then C * tipPole u |t - M.tipLevel f| else 0) := by
    split_ifs
    exacts [h1 f, le_rfl]
  linarith

/-- The terms at the common critical points are parts of the bound. -/
theorem tipPole_le_mixedBound (M : Picture) {C : ℝ} (hC : 0 ≤ C) {e f p : Fin M.c} {u : ℝ}
    (hu : 0 ≤ u) (t : ℝ)
    (hp : (e = p ∧ f = finRotate M.c p) ∨ (f = p ∧ e = finRotate M.c p)) :
    C * tipPole u |t - M.tipLevel p| ≤ mixedBound M C e f u t := by
  have h0 := mul_nonneg hC (add_nonneg (edgeWeight_nonneg M e t) (edgeWeight_nonneg M f t))
  have h1 := fun g : Fin M.c => mul_nonneg hC (tipPole_nonneg hu |t - M.tipLevel g|)
  have h2 : 0 ≤ (if f = finRotate M.c e then C * tipPole u |t - M.tipLevel e| else 0) := by
    split_ifs
    exacts [h1 e, le_rfl]
  have h3 : 0 ≤ (if e = finRotate M.c f then C * tipPole u |t - M.tipLevel f| else 0) := by
    split_ifs
    exacts [h1 f, le_rfl]
  unfold mixedBound
  rcases hp with ⟨rfl, hf⟩ | ⟨rfl, he⟩
  · rw [if_pos hf] at h2 ⊢
    linarith
  · rw [if_pos he] at h3 ⊢
    linarith

/-- **The local bound**: near every height the ratio is bounded by the weights of the two edges and
the terms at their common critical points. -/
theorem IsPushFamily.exists_local_bound (h : IsPushFamily K G s up ξ δ) (e f : Fin c) (t₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℝ × ℝ in 𝓝 (0, t₀), 0 < y.1 →
      (pushPicture G s up ξ 0).Alive e y.2 → (pushPicture G s up ξ 0).Alive f y.2 →
        ‖mixedRatio G s up ξ e f y.1 y.2‖ ≤ mixedBound (pushPicture G s up ξ 0) C e f y.1 y.2 := by
  have hF := h.isMorseLikeOn
  have h0 := h.zero_mem
  have hproj : Tendsto (fun y : ℝ × ℝ => ((0 : ℝ), y.2)) (𝓝 (0, t₀)) (𝓝 (0, t₀)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  by_cases he : (pushPicture G s up ξ 0).lo e ≤ t₀ ∧ t₀ ≤ (pushPicture G s up ξ 0).hi e
  swap
  · exact ⟨1, one_pos, (hproj.eventually (hF.eventually_not_alive isOpen_Ioo e h0 he)).mono
      fun y hy _ ha => absurd ha hy⟩
  by_cases hf : (pushPicture G s up ξ 0).lo f ≤ t₀ ∧ t₀ ≤ (pushPicture G s up ξ 0).hi f
  swap
  · exact ⟨1, one_pos, (hproj.eventually (hF.eventually_not_alive isOpen_Ioo f h0 hf)).mono
      fun y hy _ _ ha => absurd ha hy⟩
  by_cases hsh : ∃ p, (e = p ∨ e = finRotate c p) ∧ (f = p ∨ f = finRotate c p) ∧
      (pushPicture G s up ξ 0).tipLevel p = t₀
  · obtain ⟨p, hep, hfp, rfl⟩ := hsh
    obtain ⟨C, hC, hev⟩ := h.exists_tip_ratio p
    refine ⟨C, hC, hev.mono fun y hy hy0 hae haf => (hy hy0 e f hep hfp hae haf).trans ?_⟩
    by_cases hef : e = f
    · rw [if_pos hef]
      refine le_trans ?_
        (edgeWeight_le_mixedBound (pushPicture G s up ξ 0) hC.le e f hy0.le y.2)
      exact mul_le_mul_of_nonneg_left ((hF.inv_sqrt_le_edgeWeight hep h0 hae).trans
        (le_add_of_nonneg_right (edgeWeight_nonneg (pushPicture G s up ξ 0) f y.2))) hC.le
    · rw [if_neg hef]
      refine tipPole_le_mixedBound (pushPicture G s up ξ 0) hC.le hy0.le y.2 ?_
      rcases hep with rfl | hep
      · exact Or.inl ⟨rfl, hfp.resolve_left (Ne.symm hef)⟩
      · exact Or.inr ⟨hfp.resolve_right fun h1 => hef (hep.trans h1.symm), hep⟩
  by_cases hef : e = f
  · subst hef
    have hlo : (pushPicture G s up ξ 0).lo e < t₀ := by
      refine he.1.lt_of_ne fun h1 => hsh ?_
      obtain ⟨p, hep, hup⟩ := hF.exists_tip e false
      refine ⟨p, hep, hep, ?_⟩
      rw [← h1]
      exact (hF.tipLevel_eq hep h0).trans (by rw [hup, if_neg Bool.false_ne_true]; rfl)
    have hhi : t₀ < (pushPicture G s up ξ 0).hi e := by
      refine he.2.lt_of_ne fun h1 => hsh ?_
      obtain ⟨p, hep, hup⟩ := hF.exists_tip e true
      refine ⟨p, hep, hep, ?_⟩
      rw [h1]
      exact (hF.tipLevel_eq hep h0).trans (by rw [hup, if_pos rfl]; rfl)
    obtain ⟨C, hC, hev⟩ := h.exists_interior_ratio ⟨hlo, hhi⟩
    have hlen : 0 < √((pushPicture G s up ξ 0).hi e - (pushPicture G s up ξ 0).lo e) :=
      Real.sqrt_pos.2 (sub_pos.2 (hlo.trans hhi))
    refine ⟨C * √((pushPicture G s up ξ 0).hi e - (pushPicture G s up ξ 0).lo e),
      mul_pos hC hlen, hev.mono fun y hy hy0 hae _ => (hy hy0).trans ?_⟩
    refine le_trans ?_ (edgeWeight_le_mixedBound (pushPicture G s up ξ 0) (mul_pos hC hlen).le e e
      hy0.le y.2)
    rw [mul_assoc]
    refine le_mul_of_one_le_right hC.le ?_
    rw [← mul_inv_cancel₀ hlen.ne']
    exact mul_le_mul_of_nonneg_left ((inv_sqrt_length_le_edgeWeight hae).trans
      (le_add_of_nonneg_right (edgeWeight_nonneg (pushPicture G s up ξ 0) e y.2))) hlen.le
  · obtain ⟨C, hC, hev⟩ := h.exists_apart_ratio hef he hf hsh
    exact ⟨C, hC, hev.mono fun y hy hy0 hae haf => (hy hae haf).trans
      (edgeWeight_le_mixedBound (pushPicture G s up ξ 0) hC.le e f hy0.le y.2)⟩

/-- A property of small positive times that grows with a constant and holds near every point of a
compact set of heights with some constant holds on the whole set with one constant. -/
theorem exists_forall_mem_of_eventually {S : Set ℝ} (hS : IsCompact S) {P : ℝ → ℝ → ℝ → Prop}
    (hmono : ∀ C C' u t, 0 < u → C ≤ C' → P C u t → P C' u t)
    (hloc : ∀ t ∈ S, ∃ C, 0 < C ∧ ∀ᶠ y : ℝ × ℝ in 𝓝 (0, t), 0 < y.1 → P C y.1 y.2) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ u ∈ Ioo 0 δ, ∀ t ∈ S, P C u t := by
  refine hS.induction_on (p := fun S => ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ u ∈ Ioo 0 δ, ∀ t ∈ S, P C u t)
    ⟨1, 1, one_pos, one_pos, fun _ _ _ ht => absurd ht (notMem_empty _)⟩ ?_ ?_ ?_
  · rintro S T hST ⟨C, δ, hC, hδ, h⟩
    exact ⟨C, δ, hC, hδ, fun u hu t ht => h u hu t (hST ht)⟩
  · rintro S T ⟨C₁, δ₁, hC₁, hδ₁, h₁⟩ ⟨C₂, δ₂, -, hδ₂, h₂⟩
    refine ⟨max C₁ C₂, min δ₁ δ₂, lt_max_of_lt_left hC₁, lt_min hδ₁ hδ₂, fun u hu t ht => ?_⟩
    rcases ht with ht | ht
    · exact hmono _ _ u t hu.1 (le_max_left _ _)
        (h₁ u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩ t ht)
    · exact hmono _ _ u t hu.1 (le_max_right _ _)
        (h₂ u ⟨hu.1, hu.2.trans_le (min_le_right _ _)⟩ t ht)
  · intro t ht
    obtain ⟨C, hC, hev⟩ := hloc t ht
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨Metric.ball t r, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hr), C, r, hC, hr,
      fun u hu t' ht' => hball (y := (u, t')) ?_ hu.1⟩
    rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hu.1]
    exact max_lt hu.2 ht'

/-- **The uniform bound of the forms.**  For all small `u` the form of an edge of a framed Morse
knot and an edge of its push-off by `u` is bounded by a constant times the weights of the edges,
plus a constant times `tipPole` at each critical point at which the two edges meet. -/
theorem IsPushFamily.exists_form_bound (h : IsPushFamily K G s up ξ δ) :
    ∃ C δ' : ℝ, 0 < C ∧ 0 < δ' ∧ δ' ≤ δ ∧ ∀ u ∈ Ioo 0 δ', ∀ (e f : Fin c) (t : ℝ),
      (pushPicture G s up ξ 0).Alive e t → (pushPicture G s up ξ 0).Alive f t →
        ‖(pushChords G s up ξ u).form (e, f) t‖ ≤
          C * ((pushPicture G s up ξ 0).edgeWeight e t + (pushPicture G s up ξ 0).edgeWeight f t)
          + (if f = finRotate c e then
              C * tipPole u |t - (pushPicture G s up ξ 0).tipLevel e| else 0)
          + (if e = finRotate c f then
              C * tipPole u |t - (pushPicture G s up ξ 0).tipLevel f| else 0) := by
  have hpair : ∀ q : Fin c × Fin c, ∃ C δ' : ℝ, 0 < C ∧ 0 < δ' ∧ ∀ u ∈ Ioo 0 δ',
      ∀ t ∈ Icc ((pushPicture G s up ξ 0).lo q.1) ((pushPicture G s up ξ 0).hi q.1),
        (pushPicture G s up ξ 0).Alive q.1 t → (pushPicture G s up ξ 0).Alive q.2 t →
          ‖mixedRatio G s up ξ q.1 q.2 u t‖ ≤
            mixedBound (pushPicture G s up ξ 0) C q.1 q.2 u t := fun q =>
    exists_forall_mem_of_eventually isCompact_Icc
      (P := fun C u t => (pushPicture G s up ξ 0).Alive q.1 t →
        (pushPicture G s up ξ 0).Alive q.2 t → ‖mixedRatio G s up ξ q.1 q.2 u t‖ ≤
          mixedBound (pushPicture G s up ξ 0) C q.1 q.2 u t)
      (fun C C' u t hu hC hP h1 h2 => (hP h1 h2).trans
        (mixedBound_mono (pushPicture G s up ξ 0) hC q.1 q.2 hu.le t))
      fun t _ => h.exists_local_bound q.1 q.2 t
  choose C δ' hC hδ' hb using hpair
  obtain ⟨δ₁, hδ₁, hδ₁le⟩ := Finite.exists_pos_forall_le hδ'
  refine ⟨1 + ∑ q, C q, min δ δ₁, ?_, lt_min h.pos hδ₁, min_le_left _ _,
    fun u hu e f t he hf => ?_⟩
  · have := Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) => (hC q).le
    linarith
  · have h1 : C (e, f) ≤ 1 + ∑ q, C q := by
      have := Finset.single_le_sum (fun q _ => (hC q).le) (Finset.mem_univ (e, f))
      linarith
    refine (norm_form_le_norm_mixedRatio e f u t).trans ?_
    refine (hb (e, f) u ⟨hu.1, hu.2.trans_le ((min_le_right _ _).trans (hδ₁le _))⟩ t
      ⟨he.1.le, he.2.le⟩ he hf).trans ?_
    exact mixedBound_mono (pushPicture G s up ξ 0) h1 e f hu.1.le t

end Kontsevich.FramedLimit

end
