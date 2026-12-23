/-
Lines into the critical set of a fold are orbits of the gradient field for a Kähler metric.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.Clock
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.Gradient

/-!
# Lines into the critical set of a fold for a Kähler metric

The lifts of the motion of the time to the fibres of a fold that follow the gradient field for a
Kähler metric and converge to a critical point are, with another time, the orbits of the field that
converge exponentially.

## Main definitions and results

* `FurtherProofs.SeidelSmith.IsGradientLine`
* `FurtherProofs.SeidelSmith.IsFoldGradient.exists_orbit_of_gradientLine`
* `FurtherProofs.SeidelSmith.IsFoldGradient.exists_gradientLine_of_orbit`
-/

open Filter Function Metric Set SeidelSmith SeidelSmith.Transport
open scoped ContDiff InnerProductSpace Topology

noncomputable section

namespace FurtherProofs.SeidelSmith

/-- A function on a half-line whose derivative vanishes is equal to its limit. -/
theorem eq_of_hasDerivAt_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    {c : F} (hc : ContinuousOn f (Ici 0)) (hd : ∀ t, 0 < t → HasDerivAt f 0 t)
    (hl : Tendsto f atTop (𝓝 c)) : ∀ t, 0 ≤ t → f t = c := by
  have h1 : ∀ t, 0 < t → f t = c := fun t ht => by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hl
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact (isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hd r hr).deriv) hs ht).symm
  intro t ht
  rcases ht.eq_or_lt with rfl | ht
  · have h2 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
      (hc 0 (mem_Ici.2 le_rfl)).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs using (h1 s hs).symm
  · exact h1 t ht

variable {P E W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The curve `u` is, at the times from `s₀` to `1`, the lift of the motion of the time to the
fibres that follows the field `Y`. -/
def IsGradientLine (g : P × E → W) (B : P → E →L[ℂ] E →L[ℂ] ℂ) (o : P → E) (ρ : P → ℝ)
    (Y : P × E → E) (p : P) (s₀ : ℝ) (u : ℝ → E) : Prop :=
  ∀ s ∈ Ico s₀ 1, u s ∈ foldFibre g B o ρ p s ∧ HasDerivWithinAt u
    ((ρ p ^ 2 * (1 - s) / (B p (u s - o p) (Y (p, u s))).re) • Y (p, u s)) (Ico s₀ 1) s

variable [FiniteDimensional ℝ P] [FiniteDimensional ℂ E] {η : P × E → E →L[ℝ] ℝ} {g : P × E → W}
  {B : P → E →L[ℂ] E →L[ℂ] ℂ} {o : P → E} {ρ : P → ℝ} {κ : P × E → E}
  {N : P × E → E →L[ℂ] Fin 3 → ℂ} {K U : Set (P × E)} {Y : P × E → E}

namespace IsFoldGradient

variable (hY : IsFoldGradient g B o η Y U) (h : IsFold g B o ρ κ N K) (hKU : K ⊆ U)
include hY h hKU

/-- Near the critical set the field is comparable with the distance to it, and in the fibres also
with the time that remains.  The square of its length is comparable with the derivative of the
quadratic function along it. -/
theorem exists_fieldBounds : ∃ L > 0, ∃ r > 0, ∀ z ∈ K, ∀ y, ‖y - z.2‖ < r → (z.1, y) ∈ U ∧
    ‖Y (z.1, y)‖ ≤ L * ‖y - z.2‖ ∧ ‖Y (z.1, y)‖ ^ 2 ≤ L * (B z.1 (y - o z.1) (Y (z.1, y))).re ∧
      (B z.1 (y - o z.1) (Y (z.1, y))).re ≤ L * ‖Y (z.1, y)‖ ^ 2 ∧
        ∀ s ∈ Ico (0 : ℝ) 1, y ∈ foldFibre g B o ρ z.1 s →
          ρ z.1 ^ 2 * (1 - s) ≤ L * ‖Y (z.1, y)‖ := by
  obtain ⟨C, hC, r, hr, hCr⟩ := hY.exists_bounds h.isCompact hKU
  obtain ⟨C', hC'⟩ := h.exists_lift
  obtain ⟨b, hb⟩ := h.isCompact.exists_bound_of_continuousOn (f := fun z : P × E => B z.1)
    (h.contDiff_form.continuous.comp continuous_fst).continuousOn
  obtain ⟨R, hR⟩ := h.isCompact.exists_bound_of_continuousOn continuousOn_id
  let D : ℝ := max C' 0 * (1 + |R| + r)
  have hD : 0 ≤ D := by positivity
  refine ⟨max C (max (C * |b|) (C * D)), by positivity, r, hr, fun z hz y hy => ?_⟩
  obtain ⟨hU, hpos, hbd⟩ := hCr z hz y hy
  have h1 : kahlerForm η (z.1, y) (Y (z.1, y)) (Complex.I • Y (z.1, y)) =
      (B z.1 (y - o z.1) (Y (z.1, y))).re := hY.form_I_smul hU (hY.slope_eq _ hU)
  have h2 := hpos (Y (z.1, y))
  rw [h1] at h2
  have h3 : (B z.1 (y - o z.1) (Y (z.1, y))).re ≤ C * ‖Y (z.1, y)‖ ^ 2 := by
    have h4 := (le_abs_self _).trans (hbd (Y (z.1, y)) (Complex.I • Y (z.1, y)))
    rw [h1, norm_smul, Complex.norm_I, one_mul] at h4
    linarith
  have h4 : 0 ≤ (B z.1 (y - o z.1) (Y (z.1, y))).re :=
    (mul_nonneg_iff_of_pos_left hC).1 ((sq_nonneg _).trans h2)
  refine ⟨hU, ?_, h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h4),
    h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)), fun s hs hys => ?_⟩
  · -- the linear form vanishes at the critical point
    have h5 : B z.1 (y - o z.1) = B z.1 (y - z.2) := by
      have h6 := h.form_retract z
      rw [h.retract_eq z hz] at h6
      rw [← sub_add_sub_cancel y z.2 (o z.1), map_add, h6, add_zero]
    have h6 : (B z.1 (y - o z.1) (Y (z.1, y))).re ≤ |b| * ‖y - z.2‖ * ‖Y (z.1, y)‖ := by
      rw [h5]
      refine ((Complex.re_le_norm _).trans ((B z.1).le_opNorm₂ _ _)).trans ?_
      gcongr
      exact (hb z hz).trans (le_abs_self b)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_max_left (C * |b|) (C * D)).trans
      (le_max_right C _)) (norm_nonneg _))
    rcases (norm_nonneg (Y (z.1, y))).eq_or_lt with h7 | h7
    · rw [← h7]
      positivity
    · refine le_of_mul_le_mul_right ?_ h7
      have h8 := h2.trans (mul_le_mul_of_nonneg_left h6 hC.le)
      linarith
  · obtain ⟨v, hv, hv', hvC⟩ := hC' z hz s hs y hys
    have h5 := (le_abs_self _).trans (hbd (Y (z.1, y)) (Complex.I • v))
    have h6 : kahlerForm η (z.1, y) (Y (z.1, y)) (Complex.I • v) =
      (B z.1 (y - o z.1) v).re := hY.form_I_smul hU hv
    rw [h6, hv', Complex.ofReal_re, norm_smul, Complex.norm_I, one_mul] at h5
    have h7 : ‖v‖ ≤ D := by
      refine hvC.trans (mul_le_mul (le_max_left _ _) ?_ (by positivity) (by positivity))
      have h8 := norm_le_norm_add_norm_sub' y z.2
      have h9 := ((norm_snd_le z).trans (hR z hz)).trans (le_abs_self R)
      linarith
    refine (h5.trans (mul_le_mul_of_nonneg_left h7 (by positivity))).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)

omit [FiniteDimensional ℝ P] h hKU [FiniteDimensional ℂ E] in
/-- The field and the derivative of the quadratic function along it are continuous. -/
theorem continuousAt_field {z : P × E} (hz : z ∈ U) :
    ContinuousAt (fun y => Y (z.1, y)) z.2 ∧
      ContinuousAt (fun y => (B z.1 (y - o z.1) (Y (z.1, y))).re) z.2 := by
  have h1 : ContinuousAt (fun y => Y (z.1, y)) z.2 := ContinuousAt.comp (g := Y)
    (hY.contDiffOn.continuousOn.continuousAt (hY.isOpen.mem_nhds hz)) (by fun_prop)
  refine ⟨h1, ?_⟩
  have h2 : Continuous fun q : E × E => (B z.1 (q.1 - o z.1) q.2).re := by fun_prop
  exact h2.continuousAt.comp (continuousAt_id.prodMk h1)

/-- **Lines into the critical set are orbits** of the field that converge exponentially. -/
theorem exists_orbit_of_gradientLine {M : ℝ} (hM : 0 < M) : ∃ c > 0, ∃ r > 0, ∀ z ∈ K,
    ∀ τ ∈ Ioo 0 r, ∀ u, IsGradientLine g B o ρ Y z.1 (1 - τ) u →
      (∀ s ∈ Ico (1 - τ) 1, ‖u s - z.2‖ ≤ M * (1 - s)) →
        ∃ x : ℝ → E, x 0 = u (1 - τ) ∧ ContinuousOn x (Ici 0) ∧
          (∀ t, 0 < t → HasDerivAt x (Y (z.1, x t)) t) ∧
          ∀ t, 0 ≤ t → ‖x t - z.2‖ ≤ M * τ * Real.exp (-c * t) := by
  obtain ⟨L, hL, r, hr, hLr⟩ := hY.exists_fieldBounds h hKU
  obtain ⟨c, hc, hc'⟩ := h.isCompact.exists_forall_le' (f := fun z : P × E => ρ z.1 ^ 2)
    ((h.contDiff_radius.continuous.comp continuous_fst).pow 2).continuousOn (a := 0)
    fun z hz => sq_pos_of_ne_zero (h.radius_ne_zero z hz)
  refine ⟨c / L ^ 3, by positivity, min (r / M) 1, by positivity, fun z hz τ hτ u hu hb => ?_⟩
  have hτ₁ : τ < 1 := hτ.2.trans_le (min_le_right _ _)
  have hτ₂ : M * τ < r := by
    rw [mul_comm]
    exact (lt_div_iff₀ hM).1 (hτ.2.trans_le (min_le_left _ _))
  have hρ : 0 < ρ z.1 ^ 2 := sq_pos_of_ne_zero (h.radius_ne_zero z hz)
  let f : E → ℝ := fun y => (B z.1 (y - o z.1) (Y (z.1, y))).re
  -- the bounds along the line
  have hnear : ∀ s ∈ Ico (1 - τ) 1, (z.1, u s) ∈ U ∧ 0 < f (u s) ∧
      (ρ z.1 ^ 2 * (1 - s)) ^ 2 ≤ L ^ 3 * f (u s) ∧ f (u s) ≤ L * (L * M * (1 - s)) ^ 2 :=
    fun s hs => by
    have h1 : ‖u s - z.2‖ < r := ((hb s hs).trans
      (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hM.le)).trans_lt hτ₂
    obtain ⟨h2, h3, h4, h5, h6⟩ := hLr z hz (u s) h1
    have h7 := h6 s ⟨by linarith [hs.1], hs.2⟩ (hu s hs).1
    have h8 := pow_le_pow_left₀ (mul_pos hρ (sub_pos.2 hs.2)).le h7 2
    have h9 : (ρ z.1 ^ 2 * (1 - s)) ^ 2 ≤ L ^ 3 * f (u s) := by
      refine h8.trans ?_
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left h4 (sq_nonneg L)).trans_eq (by ring)
    refine ⟨h2, (mul_pos_iff_of_pos_left (pow_pos hL 3)).1
      ((pow_pos (mul_pos hρ (sub_pos.2 hs.2)) 2).trans_le h9), h9, h5.trans ?_⟩
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h3.trans ?_) 2) hL.le
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb s hs) hL.le
  have hfc : ContinuousOn (fun s => f (u s)) (Ico (1 - τ) 1) := fun s hs =>
    ContinuousAt.comp_continuousWithinAt (g := f) (hY.continuousAt_field (hnear s hs).1).2
      (hu s hs).2.continuousWithinAt
  obtain ⟨x, hx₀, hxc, hx, hx'⟩ := exists_orbit_of_line (Y := fun y => Y (z.1, y))
    (a := fun s => ρ z.1 ^ 2 * (1 - s) / f (u s)) (k := z.2) (c := ρ z.1 ^ 2 / (L * (L * M) ^ 2))
    (C := L ^ 3 / ρ z.1 ^ 2) hM.le (by positivity) (sub_lt_self 1 hτ.1)
    (ContinuousOn.div (by fun_prop) hfc fun s hs => (hnear s hs).2.1.ne') (fun s hs => by
      obtain ⟨-, h1, h2, h3⟩ := hnear s hs
      have h4 := mul_le_mul_of_nonneg_left h3 hρ.le
      rw [mul_div_assoc']
      exact ⟨(div_le_div_iff₀ (by positivity) h1).2 (by linarith),
        (div_le_div_iff₀ h1 hρ).2 (by linarith)⟩) (fun s hs => (hu s hs).2) hb
  refine ⟨x, hx₀, hxc, hx, fun t ht => (hx' t ht).trans ?_⟩
  rw [sub_sub_cancel, inv_div]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_pos hM hτ.1).le
  refine mul_le_mul_of_nonneg_right (neg_le_neg ?_) ht
  exact div_le_div_of_nonneg_right (hc' z hz) (by positivity)

/-- **Orbits into the critical set are lines.** -/
theorem exists_gradientLine_of_orbit : ∃ r > 0, ∀ z ∈ K, ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x : ℝ → E,
    ContinuousOn x (Ici 0) → (∀ t, 0 < t → HasDerivAt x (Y (z.1, x t)) t) →
    (∀ t, 0 ≤ t → ‖x t - z.2‖ < r) → Tendsto x atTop (𝓝 z.2) →
    (B z.1 (x 0 - o z.1) (x 0 - o z.1)).re = -(ρ z.1 * τ) ^ 2 →
      ∃ u, u (1 - τ) = x 0 ∧ IsGradientLine g B o ρ Y z.1 (1 - τ) u ∧
        (∀ s ∈ Ico (1 - τ) 1, (z.1, u s) ∈ U) ∧ Tendsto u (𝓝[<] 1) (𝓝 z.2) := by
  obtain ⟨L, hL, r, hr, hLr⟩ := hY.exists_fieldBounds h hKU
  refine ⟨r, hr, fun z hz τ hτ x hxc hx hxr hlim h0 => ?_⟩
  let f : E → ℝ := fun y => (B z.1 (y - o z.1) (Y (z.1, y))).re
  have hU : ∀ t, 0 ≤ t → (z.1, x t) ∈ U := fun t ht => (hLr z hz (x t) (hxr t ht)).1
  have hc0 : B z.1 (z.2 - o z.1) = 0 := h.retract_eq z hz ▸ h.form_retract z
  -- the orbit stays in the submanifold
  have hg : ∀ t, 0 ≤ t → g (z.1, x t) = 0 := by
    have h1 : Continuous fun y => g (z.1, y) := (h.differentiable z.1).continuous
    refine eq_of_hasDerivAt_zero (h1.comp_continuousOn hxc) (fun t ht => ?_) ?_
    · have h2 := (((h.differentiable z.1) (x t)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
        (hx t ht)
      exact h2.congr_deriv (hY.slope_eq _ (hU t ht.le))
    · have h2 := (h1.tendsto z.2).comp hlim
      rwa [h.map_eq_zero z hz] at h2
  -- the values of the quadratic function are real
  let F : ℝ → ℂ := fun t => B z.1 (x t - o z.1) (x t - o z.1)
  have hF : ∀ t, 0 < t → HasDerivAt F ((2 * f (x t) : ℝ) : ℂ) t := fun t ht => by
    refine (hasDerivAt_form (h.symm z.1) (hx t ht)).congr_deriv ?_
    have h1 : (B z.1 (x t - o z.1) (Y (z.1, x t))).im = 0 := hY.im_form (hU t ht.le)
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact congrArg _ (Complex.ext rfl h1)
  have hq : Continuous fun y => B z.1 (y - o z.1) (y - o z.1) := by fun_prop
  have hFc : ContinuousOn F (Ici 0) := hq.comp_continuousOn hxc
  have hFlim : Tendsto F atTop (𝓝 0) := by
    have h1 := (hq.tendsto z.2).comp hlim
    rwa [hc0, zero_apply] at h1
  have him : ∀ t, 0 ≤ t → (F t).im = 0 := eq_of_hasDerivAt_zero
    (Complex.continuous_im.comp_continuousOn hFc)
    (fun t ht => (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hF t ht)).congr_deriv
      (Complex.ofReal_im (2 * f (x t)))) ((Complex.continuous_im.tendsto 0).comp hFlim)
  let H : ℝ → ℝ := fun t => -(F t).re
  have hH : ∀ t, 0 < t → HasDerivAt H (-(2 * f (x t))) t := fun t ht =>
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hF t ht)).congr_deriv
      (Complex.ofReal_re (2 * f (x t)))).neg
  have hHc : ContinuousOn H (Ici 0) := (Complex.continuous_re.comp_continuousOn hFc).neg
  have hHlim : Tendsto H atTop (𝓝 0) := by
    simpa using ((Complex.continuous_re.tendsto 0).comp hFlim).neg
  have hmem : ∀ t, 0 ≤ t → ∀ s, H t = (ρ z.1 * (1 - s)) ^ 2 → x t ∈ foldFibre g B o ρ z.1 s := by
    intro t ht s hs
    refine ⟨hg t ht, ?_⟩
    rw [← Complex.ofReal_pow, ← hs, ← Complex.ofReal_neg]
    exact Complex.ext ((neg_neg _).symm.trans (Complex.ofReal_re _).symm) (him t ht)
  have hf : ∀ t, 0 ≤ t → 0 ≤ f (x t) := fun t ht =>
    (mul_nonneg_iff_of_pos_left hL).1 ((sq_nonneg _).trans (hLr z hz (x t) (hxr t ht)).2.2.1)
  have hanti : AntitoneOn H (Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0) hHc (by
    rw [interior_Ici]
    exact fun t ht => (hH t ht).differentiableAt.differentiableWithinAt) fun t ht => by
      rw [interior_Ici] at ht
      rw [(hH t ht).deriv]
      linarith [hf t (le_of_lt ht)]
  have hρ := h.radius_ne_zero z hz
  have hH0 : H 0 = (ρ z.1 * τ) ^ 2 := neg_eq_iff_eq_neg.2 h0
  -- the orbit does not reach the critical set
  have hne : ∀ t, 0 ≤ t → x t ≠ z.2 := by
    let _ : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
    let D : ℝ → ℝ := fun t => Real.exp (2 * L * t) * ‖x t - z.2‖ ^ 2
    have hD : ∀ t, 0 < t → HasDerivAt D (Real.exp (2 * L * t) * (2 * L) * ‖x t - z.2‖ ^ 2 +
        Real.exp (2 * L * t) * (2 * ⟪x t - z.2, Y (z.1, x t)⟫_ℝ)) t := fun t ht => by
      have h1 : HasDerivAt (fun t => Real.exp (2 * L * t)) (Real.exp (2 * L * t) * (2 * L)) t := by
        simpa using HasDerivAt.exp ((hasDerivAt_id t).const_mul (2 * L))
      exact h1.mul ((hx t ht).sub_const z.2).norm_sq
    have hmono : MonotoneOn D (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (by fun_prop : Continuous fun t => Real.exp (2 * L * t)).continuousOn.mul
          ((hxc.sub continuousOn_const).norm.pow 2)
      · rw [interior_Ici]
        exact fun t ht => (hD t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro t ht
        rw [(hD t ht).deriv, mul_assoc, ← mul_add]
        refine mul_nonneg (Real.exp_pos _).le ?_
        have h1 := (abs_le.1 (abs_real_inner_le_norm (x t - z.2) (Y (z.1, x t)))).1
        have h2 := mul_le_mul_of_nonneg_left (hLr z hz (x t) (hxr t (le_of_lt ht))).2.1
          (norm_nonneg (x t - z.2))
        nlinarith
    intro t ht h1
    have h2 := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    have h3 : x 0 = z.2 := by
      have h4 : ‖x 0 - z.2‖ ^ 2 ≤ 0 := by simpa [D, h1] using h2
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm h4 (sq_nonneg _))))
    have h4 : H 0 = 0 := by simp only [H, F, h3, hc0, zero_apply, Complex.zero_re, neg_zero]
    exact (pow_pos (mul_pos (abs_pos.2 hρ) hτ.1) 2).ne' (by
      rw [← h4, hH0, mul_pow, mul_pow, sq_abs])
  have hnonneg : ∀ t, 0 ≤ t → 0 ≤ H t := fun t ht => by
    refine le_of_tendsto hHlim ?_
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hanti (mem_Ici.2 ht) (mem_Ici.2 (ht.trans hs)) hs
  have hpos : ∀ t, 0 ≤ t → 0 < H t := fun t₁ ht₁ => by
    refine (hnonneg t₁ ht₁).lt_of_ne fun h1 => hne t₁ ht₁ ?_
    have h2 : ∀ t, t₁ ≤ t → H t = 0 := fun t ht => le_antisymm
      ((hanti (mem_Ici.2 ht₁) (mem_Ici.2 (ht₁.trans ht)) ht).trans_eq h1.symm)
      (hnonneg t (ht₁.trans ht))
    have h3 : ∀ t, t₁ < t → Y (z.1, x t) = 0 := fun t ht => by
      have h4 := (hH t (ht₁.trans_lt ht)).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        ((eventually_gt_nhds ht).mono fun s hs => h2 s hs.le))
      have h5 := (hLr z hz (x t) (hxr t (ht₁.trans ht.le))).2.2.1
      have h6 : (B z.1 (x t - o z.1) (Y (z.1, x t))).re = 0 := by simpa [f] using h4
      rw [h6, mul_zero] at h5
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg _)))
    have h4 := eq_of_hasDerivAt_zero (f := fun t => x (t₁ + t)) (c := z.2)
      (hxc.comp (by fun_prop) fun t ht => mem_Ici.2 (add_nonneg ht₁ ht)) (fun t ht => by
        have h5 := (hx (t₁ + t) (by positivity)).comp_const_add t₁ t
        rwa [h3 _ (by linarith)] at h5)
      (hlim.comp (tendsto_atTop_add_const_left _ _ tendsto_id)) 0 le_rfl
    simpa using h4
  have hlow : ∀ t, 0 ≤ t → ρ z.1 ^ 2 / L ^ 3 * H t ≤ f (x t) := fun t ht => by
    have hρ' : 0 < |ρ z.1| := abs_pos.2 hρ
    let q : ℝ := √(H t) / |ρ z.1|
    have hq0 : 0 < q := div_pos (Real.sqrt_pos.2 (hpos t ht)) hρ'
    have hHq : H t = (ρ z.1 * q) ^ 2 := by
      simp only [q]
      rw [mul_pow, div_pow, Real.sq_sqrt (hnonneg t ht), sq_abs]
      field_simp
    have hq1 : q ≤ 1 := by
      refine (div_le_one hρ').2 (Real.sqrt_le_iff.2 ⟨hρ'.le, ?_⟩)
      have h1 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
      have h2 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ.1.le hτ.2
      rw [sq_abs]
      rw [hH0, mul_pow] at h1
      nlinarith [sq_nonneg (ρ z.1)]
    obtain ⟨-, -, h1, -, h2⟩ := hLr z hz (x t) (hxr t ht)
    have h3 := h2 (1 - q) ⟨sub_nonneg.2 hq1, sub_lt_self 1 hq0⟩
      (hmem t ht _ (by rw [hHq, sub_sub_cancel]))
    rw [sub_sub_cancel] at h3
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    rw [mul_pow L] at h4
    have h5 := h4.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg L))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), hHq]
    linarith
  obtain ⟨u, hu₀, hulim, hu⟩ := exists_line_of_orbit (Y := fun y => Y (z.1, y)) (f := f) hρ hτ.1
    (c := ρ z.1 ^ 2 / L ^ 3) (by positivity) hxc hx
    (fun t ht => (hY.continuousAt_field (hU t ht)).1)
    (fun t ht => (hY.continuousAt_field (hU t ht)).2) hHc hH hH0 hpos hlow hlim
  refine ⟨u, hu₀, fun s hs => ⟨?_, (hu s hs).2⟩, fun s hs => ?_, hulim⟩ <;>
    obtain ⟨t, ht, hut, hHt⟩ := (hu s hs).1 <;> rw [hut]
  · exact hmem t ht s hHt
  · exact hU t ht

end IsFoldGradient

end FurtherProofs.SeidelSmith

end
