/-
The orbits of the space model in a box about its zeros.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Turning

/-!
# The orbits in the box

The field of the space model is vertical off the box `|z|² ≤ 1 + 2 ε`, `|t| ≤ 2`.  An orbit in the
box leaves it through the top or stays and tends to a zero.  From the bottom of the box the orbits
within the threshold radius stay, and the others pass and leave at the radius at which they came,
over the same arc.

## Main definitions

* `RimField.box`: the box;
* `RimField.zeros`: the zeros of the field;
* `RimField.IsThreshold`: the radius that separates the orbits from the bottom of the box.

## Main results

* `RimField.fate_box`: an orbit in the box leaves it at the top or tends to a zero;
* `RimField.exists_isThreshold`: there is such a radius.
-/

noncomputable section

open Set Filter Topology Complex
open scoped ContDiff

namespace FurtherProofs.TautFoliation.RimField

/-- The box off which the field is vertical. -/
def box (ε : ℝ) : Set (ℂ × ℝ) := {p | normSq p.1 ≤ 1 + 2 * ε ∧ p.2 ∈ Icc (-2) 2}

/-- The zeros of the field: source, sink and those on the unit circle. -/
def zeros (c : ℂ → ℝ) : Set (ℂ × ℝ) :=
  {(0, 1), (0, -1)} ∪ (fun w : ℂ => (w, (0 : ℝ))) '' {w | ‖w‖ = 1 ∧ c w = 0}

variable {ε M : ℝ} {c : ℂ → ℝ} {γ : ℝ → ℂ × ℝ}

theorem isCompact_box (ε : ℝ) : IsCompact (box ε) := by
  refine ((isCompact_closedBall (0 : ℂ) √(1 + 2 * ε)).prod isCompact_Icc).of_isClosed_subset
    ((isClosed_le (continuous_normSq.comp continuous_fst) continuous_const).inter
      (isClosed_Icc.preimage continuous_snd)) fun p hp => ⟨?_, hp.2⟩
  rw [mem_closedBall_zero_iff]
  exact Real.le_sqrt_of_sq_le ((normSq_eq_norm_sq p.1).symm.trans_le hp.1)

/-- Off the interior of the box the field is vertical. -/
theorem spaceField_eq_of_notMem (hε : 0 < ε) (hε1 : ε ≤ 1) {p : ℂ × ℝ}
    (hp : ¬(normSq p.1 < 1 + 2 * ε ∧ p.2 ∈ Ioo (-2) 2)) : spaceField ε M c p = (0, M) := by
  refine spaceField_eq hε ?_
  simp only [level, toPlane]
  by_contra! h
  refine hp ⟨by nlinarith [sq_nonneg p.2], ?_⟩
  have h1 : p.2 ^ 2 < 2 ^ 2 := by nlinarith [normSq_nonneg p.1]
  exact abs_lt.1 (abs_lt_of_sq_lt_sq h1 (by norm_num))

variable (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 < M) (hc : ContDiff ℝ ∞ c)
  (hγ : ∀ τ, HasDerivAt γ (spaceField ε M c (γ τ)) τ)
include hε hε1 hc hγ

/-- An orbit which would be vertical on an interval of times is. -/
theorem eq_of_vertical {a b σ : ℝ} (hσ : σ ∈ Icc a b) (h : ∀ τ ∈ Icc a b,
      ¬(normSq (γ σ).1 < 1 + 2 * ε ∧ (γ σ).2 + M * (τ - σ) ∈ Ioo (-2) 2)) {τ : ℝ}
    (hτ : τ ∈ Icc a b) : γ τ = ((γ σ).1, (γ σ).2 + M * (τ - σ)) := by
  refine FlowOrbit.eqOn_of_hasDerivWithinAt ((contDiff_spaceField ε M hc).of_le (by simp)) hσ
    (fun s _ => (hγ s).hasDerivWithinAt) (g := fun s => ((γ σ).1, (γ σ).2 + M * (s - σ)))
    (fun s hs => ?_) (by simp) hτ
  rw [spaceField_eq_of_notMem hε hε1 (h s hs)]
  exact ((hasDerivAt_const s (γ σ).1).prodMk
    ((((hasDerivAt_id s).sub_const σ).const_mul M).const_add _)).hasDerivWithinAt.congr_deriv
      (by simp)

/-- The orbits off the cylinder are vertical lines. -/
theorem eq_of_normSq_ge {σ : ℝ} (h : 1 + 2 * ε ≤ normSq (γ σ).1) (τ : ℝ) :
    γ τ = ((γ σ).1, (γ σ).2 + M * (τ - σ)) :=
  eq_of_vertical hε hε1 hc hγ (a := min σ τ) (b := max σ τ) ⟨min_le_left _ _, le_max_left _ _⟩
    (fun _ _ h' => h.not_gt h'.1) ⟨min_le_right _ _, le_max_right _ _⟩

/-- An orbit does not leave the cylinder. -/
theorem normSq_le {σ : ℝ} (h : normSq (γ σ).1 ≤ 1 + 2 * ε) (τ : ℝ) :
    normSq (γ τ).1 ≤ 1 + 2 * ε := by
  by_contra! h1
  rw [eq_of_normSq_ge hε hε1 hc hγ h1.le σ] at h
  exact h.not_gt h1

include hM

/-- Below the box the orbits are vertical lines. -/
theorem eq_of_height_le {σ : ℝ} (h : (γ σ).2 ≤ -2) {τ : ℝ} (hτ : τ ≤ σ) :
    γ τ = ((γ σ).1, (γ σ).2 + M * (τ - σ)) :=
  eq_of_vertical hε hε1 hc hγ (a := τ) (b := σ) ⟨hτ, le_rfl⟩ (fun s hs h' => by
    have h1 : M * (s - σ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM.le (by linarith [hs.2])
    linarith [h'.2.1]) ⟨le_rfl, hτ⟩

/-- Above the box the orbits are vertical lines. -/
theorem eq_of_le_height {σ : ℝ} (h : 2 ≤ (γ σ).2) {τ : ℝ} (hτ : σ ≤ τ) :
    γ τ = ((γ σ).1, (γ σ).2 + M * (τ - σ)) :=
  eq_of_vertical hε hε1 hc hγ (a := σ) (b := τ) ⟨le_rfl, hτ⟩ (fun s hs h' => by
    have h1 : 0 ≤ M * (s - σ) := mul_nonneg hM.le (by linarith [hs.1])
    linarith [h'.2.2]) ⟨hτ, le_rfl⟩

/-- An orbit does not leave the box downwards. -/
theorem le_height {σ : ℝ} (h : -2 ≤ (γ σ).2) {τ : ℝ} (hτ : σ ≤ τ) : -2 ≤ (γ τ).2 := by
  by_contra! h1
  rw [eq_of_height_le hε hε1 hM hc hγ h1.le hτ] at h
  have h2 : M * (σ - τ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM.le (by linarith)
  linarith [show -2 ≤ (γ τ).2 + M * (σ - τ) from h]

/-- An orbit does not come into the box from above. -/
theorem height_le {σ : ℝ} (h : (γ σ).2 ≤ 2) {τ : ℝ} (hτ : τ ≤ σ) : (γ τ).2 ≤ 2 := by
  by_contra! h1
  rw [eq_of_le_height hε hε1 hM hc hγ h1.le hτ] at h
  have h2 : 0 ≤ M * (σ - τ) := mul_nonneg hM.le (by linarith)
  linarith [show (γ τ).2 + M * (σ - τ) ≤ 2 from h]

omit hc in
/-- **An orbit in the box** leaves it at the top, or stays and tends to a zero of the field. -/
theorem fate_box (hc : IsTurning c) {a : ℝ} (ha : γ a ∈ box ε) :
    (∃ b, a ≤ b ∧ (γ b).2 = 2 ∧ ∀ τ ∈ Icc a b, γ τ ∈ box ε) ∨
      ∃ p ∈ zeros c, Tendsto γ atTop (𝓝 p) ∧ ∀ τ, a ≤ τ → γ τ ∈ box ε := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun τ => (hγ τ).continuousAt
  by_cases h : ∃ τ, a ≤ τ ∧ 2 ≤ (γ τ).2
  · obtain ⟨τ, hτ, h1⟩ := h
    obtain ⟨b, hb, h2⟩ := intermediate_value_Icc hτ (continuous_snd.comp hγc).continuousOn
      ⟨ha.2.2, h1⟩
    have h2' : (γ b).2 = 2 := h2
    exact .inl ⟨b, hb.1, h2', fun σ hσ => ⟨normSq_le hε hε1 hc.contDiff hγ ha.1 σ,
      le_height hε hε1 hM hc.contDiff hγ ha.2.1 hσ.1,
      height_le hε hε1 hM hc.contDiff hγ h2'.le hσ.2⟩⟩
  push Not at h
  have hbox : ∀ τ, a ≤ τ → γ τ ∈ box ε := fun τ hτ =>
    ⟨normSq_le hε hε1 hc.contDiff hγ ha.1 τ,
      le_height hε hε1 hM hc.contDiff hγ ha.2.1 hτ, (h τ hτ).le⟩
  have hpl : ∀ τ, HasDerivAt (fun σ => toPlane (γ σ)) (planeField ε M (toPlane (γ τ))) τ :=
    fun τ => hasDerivAt_plane (hγ τ)
  have h0 : ∀ τ, 0 ≤ (toPlane (γ τ)).1 := fun τ => normSq_nonneg _
  rcases fate hpl hε hM h0 a with ⟨σ, hσ, h1, h2⟩ | ⟨p, hp, hlim⟩
  · obtain ⟨τ, hτ, hτ2⟩ := ((eventually_ge_atTop a).and
      ((tendsto_height hpl hM h0 h1 h2).eventually_ge_atTop 2)).exists
    exact absurd (h τ hτ) (not_lt.2 hτ2)
  · refine .inr ?_
    rcases hp with rfl | rfl | rfl
    · exact ⟨_, .inl (.inl rfl), tendsto_axis hlim, hbox⟩
    · exact ⟨_, .inl (.inr rfl), tendsto_axis hlim, hbox⟩
    · obtain ⟨w, hw, hcw, h1⟩ := exists_tendsto_rim hε hc hγ hlim
      exact ⟨_, .inr ⟨w, ⟨hw, hcw⟩, rfl⟩, h1, hbox⟩

/-- An orbit that converges stays in the box. -/
theorem mem_box_of_tendsto {p : ℂ × ℝ} (h : Tendsto γ atTop (𝓝 p)) {a : ℝ} (ha : γ a ∈ box ε)
    {τ : ℝ} (hτ : a ≤ τ) : γ τ ∈ box ε := by
  refine ⟨normSq_le hε hε1 hc hγ ha.1 τ, le_height hε hε1 hM hc hγ ha.2.1 hτ, ?_⟩
  by_contra! h1
  refine not_tendsto_nhds_of_tendsto_atTop (f := fun σ => (γ σ).2) ?_ p.2
    ((continuous_snd.tendsto p).comp h)
  refine (tendsto_atTop_add_const_left atTop (γ τ).2
    ((tendsto_atTop_add_const_right atTop (-τ) tendsto_id).const_mul_atTop hM)).congr' ?_
  filter_upwards [eventually_ge_atTop τ] with σ hσ
  rw [eq_of_le_height hε hε1 hM hc hγ h1.le hσ]
  rfl

omit hε hε1 hM hc hγ

/-- The radius `r` separates the orbits from the bottom of the box: those nearer to the axis tend to
the sink, those at this distance tend to a zero on the unit circle, and those further out come to
the top at the radius at which they started, outside the unit cylinder all the time. -/
structure IsThreshold (ε M r : ℝ) : Prop where
  one_lt : 1 < r
  sq_lt : r ^ 2 < 1 + 2 * ε
  tendsto_sink : ∀ {c : ℂ → ℝ} {γ : ℝ → ℂ × ℝ}, IsTurning c →
    (∀ τ, HasDerivAt γ (spaceField ε M c (γ τ)) τ) → ∀ {a}, (γ a).2 = -2 → ‖(γ a).1‖ < r →
      Tendsto γ atTop (𝓝 (0, -1))
  tendsto_rim : ∀ {c : ℂ → ℝ} {γ : ℝ → ℂ × ℝ}, IsTurning c →
    (∀ τ, HasDerivAt γ (spaceField ε M c (γ τ)) τ) → ∀ {a}, (γ a).2 = -2 → ‖(γ a).1‖ = r →
      ∃ w, ‖w‖ = 1 ∧ c w = 0 ∧ Tendsto γ atTop (𝓝 (w, 0))
  exists_top : ∀ {c : ℂ → ℝ} {γ : ℝ → ℂ × ℝ}, IsTurning c →
    (∀ τ, HasDerivAt γ (spaceField ε M c (γ τ)) τ) → ∀ {a}, (γ a).2 = -2 → r < ‖(γ a).1‖ →
      ∃ b, a < b ∧ (γ b).2 = 2 ∧ ‖(γ b).1‖ = ‖(γ a).1‖ ∧ ∀ τ, 1 ≤ ‖(γ τ).1‖

/-- **The orbits from the bottom of the box** are separated by a radius. -/
theorem exists_isThreshold (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 < M) : ∃ r, IsThreshold ε M r := by
  obtain ⟨r, hr, hr2, H⟩ := exists_threshold hε hε1 hM
  have hr0 : 0 ≤ r := by linarith
  have key : ∀ {c : ℂ → ℝ} {γ : ℝ → ℂ × ℝ}, IsTurning c →
      (∀ τ, HasDerivAt γ (spaceField ε M c (γ τ)) τ) → ∀ {a}, (γ a).2 = -2 →
      (‖(γ a).1‖ < r → Tendsto (fun τ => toPlane (γ τ)) atTop (𝓝 (0, -1))) ∧
      (‖(γ a).1‖ = r → Tendsto (fun τ => toPlane (γ τ)) atTop (𝓝 (1, 0))) ∧
      (r < ‖(γ a).1‖ → ∃ b, a < b ∧ (γ b).2 = 2 ∧ ‖(γ b).1‖ = ‖(γ a).1‖ ∧
        ∀ τ, 1 ≤ ‖(γ τ).1‖) := fun {c γ} hc hγ {a} ha => by
    set δ : ℝ → ℝ × ℝ := fun τ => toPlane (γ (τ + a))
    have hδ : ∀ τ, HasDerivAt δ (planeField ε M (δ τ)) τ := fun τ =>
      (hasDerivAt_plane (hγ (τ + a))).comp_add_const τ a
    have hδ0 : δ 0 = (‖(γ a).1‖ ^ 2, -2) := by
      simp only [δ, zero_add, toPlane, normSq_eq_norm_sq, ha]
    have hn : ∀ τ, 0 ≤ (δ τ).1 := fun τ => normSq_nonneg _
    have hback : ∀ {p}, Tendsto δ atTop (𝓝 p) → Tendsto (fun τ => toPlane (γ τ)) atTop (𝓝 p) :=
      fun h => (h.comp (tendsto_atTop_add_const_right atTop (-a) tendsto_id)).congr fun τ => by
        simp [δ]
    obtain ⟨h1, h2, h3⟩ := H δ hδ hn (by rw [hδ0])
    rw [hδ0] at h1 h2 h3
    refine ⟨fun h => hback (h1 (pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero)),
      fun h => hback (h2 (by rw [h])), fun h => ?_⟩
    obtain ⟨σ, hσ, h4, h5, h6⟩ := h3 (pow_lt_pow_left₀ h hr0 two_ne_zero)
    refine ⟨2 * σ + a, by linarith, congrArg Prod.snd h6, ?_, fun τ => ?_⟩
    · have h7 : normSq (γ (2 * σ + a)).1 = ‖(γ a).1‖ ^ 2 := congrArg Prod.fst h6
      rw [normSq_eq_norm_sq] at h7
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h7
    · have h7 := one_lt_fst hδ hM hn h4 h5 (τ - a)
      simp only [δ, sub_add_cancel, toPlane, normSq_eq_norm_sq] at h7
      nlinarith [norm_nonneg (γ τ).1]
  exact ⟨r, hr, hr2, fun hc hγ _ ha h => tendsto_axis ((key hc hγ ha).1 h), fun hc hγ _ ha h =>
    exists_tendsto_rim hε hc hγ ((key hc hγ ha).2.1 h), fun hc hγ _ ha h => (key hc hγ ha).2.2 h⟩

end FurtherProofs.TautFoliation.RimField

end
