/-
The forms of the chords between a knot and its push-offs are bounded uniformly in the push-off.
-/
import Canon.Lemmas.Kontsevich.Pushoff.Forms
import Canon.Lemmas.Kontsevich.Pushoff.Lipschitz
import Canon.Lemmas.Kontsevich.Invariance.PictureFamilyOfKnots

/-!
# The forms of the chords between a knot and its push-offs

Let `G u` be a family of knots near `u = 0`, presented by pictures whose edges keep their intervals
of heights, such that every point of `G u` has at least the distance `c * |u|` from every point of
`G 0`.  The push-offs of a framed knot whose framing is horizontal near the critical points form
such a family.  The form `d log (z_e - ζ_f)` of a chord from the edge `e` of `G 0` to the edge `f`
of `G u` is then bounded by a constant times the form of the edges `e` and `f` of `G 0` plus a
constant times the weight of the edge `f`, for all small `u ≠ 0`.  Indeed the distance of the two
ends of the chord is at least a constant times `|u|`, while the edge `f` and its slope differ from
those for `u = 0` by `O(|u|)` and by `O(|u|)` times the weight.

## Main results

* `Kontsevich.Pushoff.exists_mixedForm_bound`: the uniform bound, for all pairs of edges, `e = f`
  included.
* `Kontsevich.Pushoff.exists_mixedForm_le_edgeWeight`: the bound by the weights of the edges and the
  distances to their common critical levels.
* `Kontsevich.Pushoff.tendsto_mixedForm`: for `e ≠ f` the forms tend to the form of `G 0`.
-/

open scoped ContDiff Topology

open Set Filter

noncomputable section

namespace Kontsevich

namespace Pushoff

open Invariance

/-- The bound of a form from the bounds of its ingredients: if the distance of the ends of a chord
is at least `c * a`, and the edge of its second end differs from the edge `f` of the picture by at
most `C * a` and in the slope by at most `C * a * W`, then the form of the chord is at most a
constant times the form of the pair `(e, f)` plus a constant times `W`. -/
theorem norm_mixedForm_le {M : Picture} (hM : ∀ e f t, e ≠ f → M.Alive e t → M.Alive f t →
      M.pos e t ≠ M.pos f t) (ζ : Fin M.c → ℝ → ℂ) {e f : Fin M.c} {t a c C W : ℝ} (ha : 0 < a)
    (hc : 0 < c) (hC : 0 ≤ C) (hW : 0 ≤ W) (he : M.Alive e t) (hf : M.Alive f t)
    (hdist : c * a ≤ ‖M.pos e t - ζ f t‖) (hpos : ‖ζ f t - M.pos f t‖ ≤ C * a)
    (hslope : ‖deriv (ζ f) t - deriv (M.pos f) t‖ ≤ C * a * W) :
    ‖mixedForm M ζ (e, f) t‖ ≤ (1 + C / c) * (‖M.form (e, f) t‖ + W) := by
  have hN : 0 < ‖M.pos e t - ζ f t‖ := lt_of_lt_of_le (by positivity) hdist
  have h1 : deriv (M.pos e) t - deriv (M.pos f) t =
      M.form (e, f) t * (M.pos e t - M.pos f t) := by
    by_cases hef : e = f
    · subst hef
      simp
    · exact (div_mul_cancel₀ _ (sub_ne_zero.2 (hM e f t hef he hf))).symm
  have h2 : C * a ≤ C / c * ‖M.pos e t - ζ f t‖ := by
    calc C * a = C / c * (c * a) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hdist (by positivity)
  have h3 : ‖M.pos e t - M.pos f t‖ ≤ (1 + C / c) * ‖M.pos e t - ζ f t‖ := by
    calc ‖M.pos e t - M.pos f t‖ = ‖(M.pos e t - ζ f t) + (ζ f t - M.pos f t)‖ := by ring_nf
      _ ≤ ‖M.pos e t - ζ f t‖ + ‖ζ f t - M.pos f t‖ := norm_add_le _ _
      _ ≤ (1 + C / c) * ‖M.pos e t - ζ f t‖ := by linarith
  change ‖(deriv (M.pos e) t - deriv (ζ f) t) / (M.pos e t - ζ f t)‖ ≤ _
  rw [norm_div, div_le_iff₀ hN]
  calc ‖deriv (M.pos e) t - deriv (ζ f) t‖
      = ‖(deriv (M.pos e) t - deriv (M.pos f) t) - (deriv (ζ f) t - deriv (M.pos f) t)‖ := by
        ring_nf
    _ ≤ ‖deriv (M.pos e) t - deriv (M.pos f) t‖ + ‖deriv (ζ f) t - deriv (M.pos f) t‖ :=
        norm_sub_le _ _
    _ ≤ ‖M.form (e, f) t‖ * ((1 + C / c) * ‖M.pos e t - ζ f t‖) +
        C / c * ‖M.pos e t - ζ f t‖ * W := by
        rw [h1, norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
          (hslope.trans (mul_le_mul_of_nonneg_right h2 hW))
    _ ≤ (1 + C / c) * (‖M.form (e, f) t‖ + W) * ‖M.pos e t - ζ f t‖ := by
        nlinarith [mul_nonneg hW hN.le]

section Family

variable {G : ℝ → Knot3} {c : ℕ} {σ : Fin (c + 1) → ℝ → ℝ} {up : Fin c → Bool}
  {ξ : Fin c → ℝ → ℝ → ℝ} {Λ : Set ℝ}

/-- If the critical parameters of a family of knots and the heights there do not move, the edges
keep their intervals of heights. -/
theorem lo_eq_and_hi_eq (hσ : ∀ u ∈ Λ, ∀ j, σ j u = σ j 0)
    (hheight : ∀ u ∈ Λ, ∀ j, (G u).height 0 (σ j 0) = (G 0).height 0 (σ j 0)) {u : ℝ} (hu : u ∈ Λ)
    (e : Fin c) : (arcFamily G σ up ξ).lo e u = (arcFamily G σ up ξ).lo e 0 ∧
      (arcFamily G σ up ξ).hi e u = (arcFamily G σ up ξ).hi e 0 := by
  simp only [arcFamily, hσ u hu, hheight u hu, and_self]

/-- **The forms of the chords between a knot and its push-offs.**  Let `G u` be a family of knots
with the pictures `arcFamily G σ up ξ`, whose critical parameters and critical levels do not move,
and such that every point of `G u` has at least the distance `d * |u|` from every point of `G 0`.
Then for all small `u ≠ 0`, for all edges `e` and `f`, equal or not, and for all heights of both,
the form of the chord from the edge `e` of `G 0` to the edge `f` of `G u` is at most a constant
times the sum of the form of the edges `e` and `f` of `G 0` and the weight of `f`. -/
theorem exists_mixedForm_bound (hΛ : IsOpen Λ) (h0 : (0 : ℝ) ∈ Λ) (hD : IsArcData G σ up ξ Λ)
    (hM : (arcFamily G σ up ξ).IsMorseLikeOn Λ) (hσ : ∀ u ∈ Λ, ∀ j, σ j u = σ j 0)
    (hheight : ∀ u ∈ Λ, ∀ j, (G u).height 0 (σ j 0) = (G 0).height 0 (σ j 0))
    {d : ℝ} (hd : 0 < d) (hdist : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x y, d * |u| ≤ ‖G u 0 y - G 0 0 x‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u in 𝓝[≠] (0 : ℝ), ∀ (e f : Fin c) (t : ℝ),
      ((arcFamily G σ up ξ).pic 0).Alive e t → ((arcFamily G σ up ξ).pic 0).Alive f t →
      ‖mixedForm ((arcFamily G σ up ξ).pic 0) (fun f => (arcFamily G σ up ξ).pos f u) (e, f) t‖ ≤
        C * (‖((arcFamily G σ up ξ).pic 0).form (e, f) t‖ +
          ((arcFamily G σ up ξ).pic 0).edgeWeight f t) := by
  obtain ⟨C, hC, hev⟩ := exists_lipschitz_pos hΛ hM h0
    (fun u hu e => (lo_eq_and_hi_eq hσ hheight hu e).1)
    (fun u hu e => (lo_eq_and_hi_eq hσ hheight hu e).2)
  refine ⟨1 + C / d, by positivity, ?_⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hev, hdist, hΛ.mem_nhds h0] with u hu hud huΛ hu0 e f t he hf
  obtain ⟨h1, h2⟩ := hu f t hf
  rw [sub_zero] at h1 h2
  refine norm_mixedForm_le (M := (arcFamily G σ up ξ).pic 0) (hM.pos_ne 0 h0)
    (fun f => (arcFamily G σ up ξ).pos f u) (abs_pos.2 hu0) hd hC
    (add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_nonneg.2 (Real.sqrt_nonneg _)))
    he hf ?_ h1 h2
  have hf' : ((arcFamily G σ up ξ).pic u).Alive f t := by
    obtain ⟨hlo, hhi⟩ := lo_eq_and_hi_eq (up := up) (ξ := ξ) hσ hheight huΛ f
    exact ⟨hlo.trans_lt hf.1, hf.2.trans_eq hhi.symm⟩
  obtain ⟨x, -, hxt, hx⟩ := hD.exists_mem_Ioo_of_alive h0 he
  obtain ⟨y, -, hyt, hy⟩ := hD.exists_mem_Ioo_of_alive huΛ hf'
  change _ ≤ ‖(arcFamily G σ up ξ).pos e 0 t - (arcFamily G σ up ξ).pos f u t‖
  rw [hx, hy, norm_planar_sub (hxt.trans hyt.symm), norm_sub_rev]
  exact hud x y

/-- The bound of the forms of the chords between a knot and its push-offs by the weights of the two
edges and, for different edges, the inverse distances to their common critical levels. -/
theorem exists_mixedForm_le_edgeWeight (hΛ : IsOpen Λ) (h0 : (0 : ℝ) ∈ Λ)
    (hD : IsArcData G σ up ξ Λ) (hM : (arcFamily G σ up ξ).IsMorseLikeOn Λ)
    (hσ : ∀ u ∈ Λ, ∀ j, σ j u = σ j 0)
    (hheight : ∀ u ∈ Λ, ∀ j, (G u).height 0 (σ j 0) = (G 0).height 0 (σ j 0))
    {d : ℝ} (hd : 0 < d) (hdist : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x y, d * |u| ≤ ‖G u 0 y - G 0 0 x‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u in 𝓝[≠] (0 : ℝ), ∀ (e f : Fin c) (t : ℝ),
      ((arcFamily G σ up ξ).pic 0).Alive e t → ((arcFamily G σ up ξ).pic 0).Alive f t →
      ‖mixedForm ((arcFamily G σ up ξ).pic 0) (fun f => (arcFamily G σ up ξ).pos f u) (e, f) t‖ ≤
        C * (((arcFamily G σ up ξ).pic 0).edgeWeight e t +
            ((arcFamily G σ up ξ).pic 0).edgeWeight f t) +
          (if e ≠ f ∧ f = finRotate c e then
            C / |t - ((arcFamily G σ up ξ).pic 0).tipLevel e| else 0) +
          (if e ≠ f ∧ e = finRotate c f then
            C / |t - ((arcFamily G σ up ξ).pic 0).tipLevel f| else 0) := by
  obtain ⟨C, hC, hev⟩ := exists_mixedForm_bound hΛ h0 hD hM hσ hheight hd hdist
  obtain ⟨B, hB, hform⟩ := hM.exists_form_bound hΛ (a := 0) (b := 0)
    (by rw [Icc_self]; exact singleton_subset_iff.2 h0)
  have hw : ∀ (g : Fin c) (t : ℝ), 0 ≤ ((arcFamily G σ up ξ).pic 0).edgeWeight g t := fun g t =>
    add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_nonneg.2 (Real.sqrt_nonneg _))
  have hCB : 0 ≤ C * (B + 1) := by positivity
  refine ⟨C * (B + 1), hCB, hev.mono fun u hu e f t he hf => (hu e f t he hf).trans ?_⟩
  have hwe := hw e t
  have hwf := hw f t
  by_cases hef : e = f
  · subst hef
    have h1 : ((arcFamily G σ up ξ).pic 0).form (e, e) t = 0 := by
      simp [Picture.form]
    rw [h1, norm_zero, zero_add, if_neg fun h => h.1 rfl, add_zero, add_zero]
    nlinarith [mul_nonneg hC hwe, mul_nonneg (mul_nonneg hC hB.le) hwe]
  · have h1 := hform 0 (left_mem_Icc.2 le_rfl) e f t hef he hf
    have hdiv : ∀ x : ℝ, C * (B / |x|) ≤ C * (B + 1) / |x| := fun x => by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith) (abs_nonneg x)
    have h2 : C * (if f = finRotate c e then
          B / |t - ((arcFamily G σ up ξ).pic 0).tipLevel e| else 0) ≤
        if e ≠ f ∧ f = finRotate c e then
          C * (B + 1) / |t - ((arcFamily G σ up ξ).pic 0).tipLevel e| else 0 := by
      by_cases h : f = finRotate c e
      · rw [if_pos h, if_pos ⟨hef, h⟩]
        exact hdiv _
      · rw [if_neg h, if_neg fun h' => h h'.2, mul_zero]
    have h3 : C * (if e = finRotate c f then
          B / |t - ((arcFamily G σ up ξ).pic 0).tipLevel f| else 0) ≤
        if e ≠ f ∧ e = finRotate c f then
          C * (B + 1) / |t - ((arcFamily G σ up ξ).pic 0).tipLevel f| else 0 := by
      by_cases h : e = finRotate c f
      · rw [if_pos h, if_pos ⟨hef, h⟩]
        exact hdiv _
      · rw [if_neg h, if_neg fun h' => h h'.2, mul_zero]
    have h4 := mul_le_mul_of_nonneg_left h1 hC
    have h5 := mul_nonneg hC hwe
    change C * ‖((arcFamily G σ up ξ).pic 0).form (e, f) t‖ ≤ C * (B * _ +
      (if f = finRotate c e then _ else 0) + (if e = finRotate c f then _ else 0)) at h4
    linarith

/-- For different edges the forms of the chords between a knot and its push-offs tend to the form
of the two edges of the knot. -/
theorem tendsto_mixedForm (hΛ : IsOpen Λ) (h0 : (0 : ℝ) ∈ Λ)
    (hM : (arcFamily G σ up ξ).IsMorseLikeOn Λ)
    (hσ : ∀ u ∈ Λ, ∀ j, σ j u = σ j 0)
    (hheight : ∀ u ∈ Λ, ∀ j, (G u).height 0 (σ j 0) = (G 0).height 0 (σ j 0))
    {e f : Fin c} (hef : e ≠ f) {t : ℝ} (he : ((arcFamily G σ up ξ).pic 0).Alive e t)
    (hf : ((arcFamily G σ up ξ).pic 0).Alive f t) :
    Tendsto (fun u => mixedForm ((arcFamily G σ up ξ).pic 0)
        (fun f => (arcFamily G σ up ξ).pos f u) (e, f) t) (𝓝 0)
      (𝓝 (((arcFamily G σ up ξ).pic 0).form (e, f) t)) := by
  obtain ⟨C, hC, hev⟩ := exists_lipschitz_pos hΛ hM h0
    (fun u hu e => (lo_eq_and_hi_eq hσ hheight hu e).1)
    (fun u hu e => (lo_eq_and_hi_eq hσ hheight hu e).2)
  have hlim : ∀ W : ℝ, Tendsto (fun u : ℝ => C * |u - 0| * W) (𝓝 0) (𝓝 0) := by
    intro W
    have h : Continuous fun u : ℝ => C * |u - 0| * W := by fun_prop
    simpa using h.tendsto 0
  have h1 : Tendsto (fun u => (arcFamily G σ up ξ).pos f u t) (𝓝 0)
      (𝓝 ((arcFamily G σ up ξ).pos f 0 t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun u => norm_nonneg _) ?_ (hlim 1)
    filter_upwards [hev] with u hu
    rw [mul_one]
    exact (hu f t hf).1
  have h2 : Tendsto (fun u => deriv ((arcFamily G σ up ξ).pos f u) t) (𝓝 0)
      (𝓝 (deriv ((arcFamily G σ up ξ).pos f 0) t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun u => norm_nonneg _) ?_
      (hlim (((arcFamily G σ up ξ).pic 0).edgeWeight f t))
    filter_upwards [hev] with u hu
    exact (hu f t hf).2
  exact (tendsto_const_nhds.sub h2).div (tendsto_const_nhds.sub h1)
    (sub_ne_zero.2 (hM.pos_ne 0 h0 e f t hef he hf))

end Family

end Pushoff

end Kontsevich

end
