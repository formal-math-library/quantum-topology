/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Collar.Box
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.CouponChart

/-!
# Embedded boxes with other heights

The heights of the points of an embedded box are changed, on every vertical line in its own way.

## Main definitions

* `FurtherTheorems.GraphHQFT.wideBox`: the points near the box.
* `FurtherTheorems.GraphHQFT.IsHeight`: smooth functions near the box that increase upwards.
* `FurtherTheorems.GraphHQFT.withHeight`: the point of the same vertical line at another height.

## Main results

* `FurtherTheorems.GraphHQFT.isThick_withHeight`: an embedded box with other heights is one.
* `FurtherTheorems.GraphHQFT.exists_height`: the heights of the pieces of a box above and below a
  smaller one.
-/

open Set RibbonGraphB FurtherTheory.GraphHQFT MonotoneInterpolation
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

/-- The points near the box. -/
def wideBox (η : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Ioo (-η) (1 + η) ×ˢ Ioo (-η) (1 + η) ×ˢ Ioo (-1 - η) (1 + η)

variable {η : ℝ} {h : ℝ × ℝ × ℝ → ℝ}

theorem isOpen_wideBox (η : ℝ) : IsOpen (wideBox η) :=
  isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

theorem wideBox_mono {η' : ℝ} (h : η ≤ η') : wideBox η ⊆ wideBox η' :=
  prod_mono (Ioo_subset_Ioo (by linarith) (by linarith)) (prod_mono
    (Ioo_subset_Ioo (by linarith) (by linarith)) (Ioo_subset_Ioo (by linarith) (by linarith)))

theorem box_subset_wideBox (hη : 0 < η) : box ⊆ wideBox η :=
  prod_mono (Icc_subset_Ioo (by linarith) (by linarith)) (prod_mono
    (Icc_subset_Ioo (by linarith) (by linarith)) (Icc_subset_Ioo (by linarith) (by linarith)))

/-- An open set that contains the box contains the points near it. -/
theorem exists_wideBox_subset {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hb : box ⊆ U) :
    ∃ η > 0, wideBox η ⊆ U := by
  obtain ⟨η, hη, H⟩ := isCompact_box.exists_thickening_subset_open hU hb
  refine ⟨η, hη, fun p hp => H (Metric.mem_thickening_iff.2 ?_)⟩
  obtain ⟨s, hs, hs'⟩ := exists_mem_Icc_abs_lt hη zero_le_one (by simpa using hp.1)
  obtain ⟨t, ht, ht'⟩ := exists_mem_Icc_abs_lt hη zero_le_one (by simpa using hp.2.1)
  obtain ⟨z, hz, hz'⟩ := exists_mem_Icc_abs_lt hη (by norm_num) hp.2.2
  exact ⟨(s, t, z), ⟨hs, ht, hz⟩, max_lt hs' (max_lt ht' hz')⟩

/-- The function `h` is smooth near the box and increases upwards. -/
structure IsHeight (h : ℝ × ℝ × ℝ → ℝ) (η : ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ h (wideBox η)
  pos : ∀ p ∈ wideBox η, 0 < fderiv ℝ h p (0, 1, 0)

theorem IsHeight.mono (hh : IsHeight h η) {η' : ℝ} (h' : η' ≤ η) : IsHeight h η' :=
  ⟨hh.contDiffOn.mono (wideBox_mono h'), fun p hp => hh.pos p (wideBox_mono h' hp)⟩

theorem IsHeight.hasFDerivAt (hh : IsHeight h η) {p : ℝ × ℝ × ℝ} (hp : p ∈ wideBox η) :
    HasFDerivAt h (fderiv ℝ h p) p :=
  ((hh.contDiffOn.contDiffAt ((isOpen_wideBox η).mem_nhds hp)).differentiableAt
    (by simp)).hasFDerivAt

theorem IsHeight.strictMonoOn (hh : IsHeight h η) {s z : ℝ} (hs : s ∈ Ioo (-η) (1 + η))
    (hz : z ∈ Ioo (-1 - η) (1 + η)) :
    StrictMonoOn (fun t => h (s, t, z)) (Ioo (-η) (1 + η)) := by
  have hd : ∀ t ∈ Ioo (-η) (1 + η),
      HasDerivAt (fun t => h (s, t, z)) (fderiv ℝ h (s, t, z) (0, 1, 0)) t := fun t ht =>
    (hh.hasFDerivAt (p := (s, t, z)) ⟨hs, ht, hz⟩).comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t z)))
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Ioo] at ht
  rw [(hd t ht).deriv]
  exact hh.pos _ ⟨hs, ht, hz⟩

/-- The point of the same vertical line at the height `h`. -/
def withHeight (h : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, h p, p.2.2)

theorem det_fderiv_withHeight {p : ℝ × ℝ × ℝ} (hh : DifferentiableAt ℝ h p) :
    (fderiv ℝ (withHeight h) p).det = fderiv ℝ h p (0, 1, 0) := by
  have H : HasFDerivAt (withHeight h) ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((fderiv ℝ h p).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
    hasFDerivAt_fst.prodMk (hh.hasFDerivAt.prodMk (hasFDerivAt_snd.comp p hasFDerivAt_snd))
  rw [H.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix
    (Module.Basis.ofEquivFun spaceCoord), Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, spaceCoord]

/-- **An embedded box with other heights** is one.  At each end the heights are the same or do not
reach this end. -/
theorem isThick_withHeight {W : HQFT.Cobordism.{0} 2} {F F' : Set Bool} {f : ℝ × ℝ × ℝ → W.W}
    (hf : IsThick W F f) (hη : 0 < η) (hh : IsHeight h η)
    (h₂ : ∀ i, (i ∉ F' ∧ ∀ p ∈ wideBox η, 0 < inward i (h p)) ∨
      ((i ∈ F ↔ i ∈ F') ∧ ∀ s z, h (s, level i, z) = level i)) :
    IsThick W F' (f ∘ withHeight h) := by
  have h₀ : (false ∉ F' ∧ ∀ p ∈ wideBox η, 0 < h p) ∨
      ((false ∈ F ↔ false ∈ F') ∧ ∀ s z, h (s, 0, z) = 0) := h₂ false
  have h₁ : (true ∉ F' ∧ ∀ p ∈ wideBox η, h p < 1) ∨
      ((true ∈ F ↔ true ∈ F') ∧ ∀ s z, h (s, 1, z) = 1) :=
    (h₂ true).imp_left fun h => ⟨h.1, fun p hp => sub_pos.1 (h.2 p hp)⟩
  obtain ⟨U, -, hU, H⟩ := exists_isThick_comp hf
  have hd : ∀ p ∈ wideBox η, DifferentiableAt ℝ h p := fun p hp =>
    (hh.hasFDerivAt hp).differentiableAt
  have h0 : (0 : ℝ) ∈ Ioo (-η) (1 + η) := ⟨by linarith, by linarith⟩
  have h1 : (1 : ℝ) ∈ Ioo (-η) (1 + η) := ⟨by linarith, by linarith⟩
  have k₀ : ∀ p ∈ wideBox η, (0 ≤ p.2.1 → 0 ≤ h p) ∧ ((false ∈ F ∧ h p = 0) ↔
      (false ∈ F' ∧ p.2.1 = 0)) ∧ ((false ∈ F' → 0 ≤ p.2.1) → false ∈ F → 0 ≤ h p) := fun p hp => by
    rcases h₀ with ⟨h₀, h₀'⟩ | ⟨h₀, h₀'⟩
    · exact ⟨fun _ => (h₀' p hp).le, iff_of_false (fun h => (h₀' p hp).ne' h.2) fun h => h₀ h.1,
        fun _ _ => (h₀' p hp).le⟩
    · have hm := hh.strictMonoOn hp.1 hp.2.2
      have h₂ : h (p.1, 0, p.2.2) ≤ h p ↔ 0 ≤ p.2.1 := hm.le_iff_le h0 hp.2.1
      have h₃ : h p = h (p.1, 0, p.2.2) ↔ p.2.1 = 0 := hm.injOn.eq_iff hp.2.1 h0
      rw [h₀'] at h₂ h₃
      exact ⟨h₂.2, and_congr h₀ h₃, fun H hF => h₂.2 (H (h₀.1 hF))⟩
  have k₁ : ∀ p ∈ wideBox η, (p.2.1 ≤ 1 → h p ≤ 1) ∧ ((true ∈ F ∧ h p = 1) ↔
      (true ∈ F' ∧ p.2.1 = 1)) ∧ ((true ∈ F' → p.2.1 ≤ 1) → true ∈ F → h p ≤ 1) := fun p hp => by
    rcases h₁ with ⟨h₁, h₁'⟩ | ⟨h₁, h₁'⟩
    · exact ⟨fun _ => (h₁' p hp).le, iff_of_false (fun h => (h₁' p hp).ne h.2) fun h => h₁ h.1,
        fun _ _ => (h₁' p hp).le⟩
    · have hm := hh.strictMonoOn hp.1 hp.2.2
      have h₂ : h p ≤ h (p.1, 1, p.2.2) ↔ p.2.1 ≤ 1 := hm.le_iff_le hp.2.1 h1
      have h₃ : h p = h (p.1, 1, p.2.2) ↔ p.2.1 = 1 := hm.injOn.eq_iff hp.2.1 h1
      rw [h₁'] at h₂ h₃
      exact ⟨h₂.2, and_congr h₁ h₃, fun H hF => h₂.2 (H (h₁.1 hF))⟩
  refine H (isOpen_wideBox η) (box_subset_wideBox hη)
    (contDiffOn_fst.prodMk (hh.contDiffOn.prodMk contDiff_snd.snd.contDiffOn)) ?_
    (fun p hp => (det_fderiv_withHeight (hd p hp)).symm ▸ hh.pos p hp)
    (fun p hp => hU ⟨hp.1, ⟨(k₀ p (box_subset_wideBox hη hp)).1 hp.2.1.1,
      (k₁ p (box_subset_wideBox hη hp)).1 hp.2.1.2⟩, hp.2.2⟩) fun p ⟨hp, hp'⟩ =>
        ⟨⟨(k₀ p hp).2.2 hp'.1, (k₁ p hp).2.2 hp'.2⟩, ?_⟩
  · rintro ⟨s, t, z⟩ ⟨hs, ht, hz⟩ ⟨s', t', z'⟩ ⟨-, ht', -⟩ e
    obtain ⟨rfl, e, rfl⟩ : s = s' ∧ h (s, t, z) = h (s', t', z') ∧ z = z' := by
      simpa [withHeight] using e
    exact congrArg (fun t => (s, t, z)) ((hh.strictMonoOn hs hz).injOn ht ht' e)
  · simp only [Bool.exists_bool, level]
    exact or_congr (k₀ p hp).2.1 (k₁ p hp).2.1

/-- The derivative upwards. -/
theorem fderiv_up {p : ℝ × ℝ × ℝ} (hh : DifferentiableAt ℝ h p) {d : ℝ}
    (hd : HasDerivAt (fun t => h (p.1, t, p.2.2)) d p.2.1) : fderiv ℝ h p (0, 1, 0) = d :=
  (hh.hasFDerivAt.comp_hasDerivAt (p.2.1 : ℝ) ((hasDerivAt_const p.2.1 p.1).prodMk
    ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2)))).unique hd

/-- Values between the ends stay away from the upper end. -/
theorem IsHeight.exists_le (hη : 0 < η) (hh : IsHeight h η) (hb : ∀ p ∈ box, h p ∈ Ioo (0 : ℝ) 1) :
    ∃ ε > 0, ε ≤ η ∧ ∃ m < 1, ∀ p ∈ wideBox ε, 0 < h p ∧ h p ≤ m := by
  obtain ⟨δ, hδ, H⟩ := exists_wideBox_subset
    (hh.contDiffOn.continuousOn.isOpen_inter_preimage (isOpen_wideBox η) isOpen_Ioo)
    fun p hp => ⟨box_subset_wideBox hη hp, hb p hp⟩
  let K : Set (ℝ × ℝ × ℝ) := Icc (-(δ / 2)) (1 + δ / 2) ×ˢ Icc (-(δ / 2)) (1 + δ / 2) ×ˢ
    Icc (-1 - δ / 2) (1 + δ / 2)
  have hK : K ⊆ wideBox δ :=
    prod_mono (Icc_subset_Ioo (by linarith) (by linarith)) (prod_mono
      (Icc_subset_Ioo (by linarith) (by linarith)) (Icc_subset_Ioo (by linarith) (by linarith)))
  obtain ⟨q, hq, hm⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
    IsCompact K).exists_isMaxOn ⟨0, ⟨by simp; constructor <;> linarith,
      by simp; constructor <;> linarith, by simp; constructor <;> linarith⟩⟩
      (hh.contDiffOn.continuousOn.mono fun p hp => (H (hK hp)).1)
  have hd : wideBox (δ / 2) ⊆ K :=
    prod_mono Ioo_subset_Icc_self (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  refine ⟨min (δ / 2) η, by positivity, min_le_right _ _, h q, (H (hK hq)).2.2, fun p hp => ?_⟩
  have hp := hd (wideBox_mono (min_le_left _ _) hp)
  exact ⟨(H (hK hp)).2.1, hm hp⟩

/-- **The heights of the piece of a box above a smaller box** with the heights `h`. -/
theorem exists_height_above (hη : 0 < η) (hh : IsHeight h η)
    (hb : ∀ p ∈ box, h p ∈ Ioo (0 : ℝ) 1) : ∃ (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ), 0 < ρ ∧ IsHeight f ρ ∧
      (∀ p ∈ wideBox ρ, 0 < f p) ∧
      (∀ p ∈ wideBox ρ, p.2.1 < ρ → f p = h (p.1, 1 + 3 * p.2.1, p.2.2)) ∧
      ∀ p, 1 - ρ < p.2.1 → f p = p.2.1 := by
  obtain ⟨ε, hε, hεη, m, hm, H⟩ := hh.exists_le hη hb
  obtain ⟨τ, ρ₀, hτ, hτd, hρ₀, hτ₀, hτ₁⟩ := exists_slide (v := (1 - m) / 2) (c := 1)
    (by linarith) one_pos
  have hτ' : ∀ t, HasDerivAt (fun t => 1 - τ (1 - t)) (deriv τ (1 - t)) t := fun t => by
    simpa using (((hτ.differentiable (by simp)).differentiableAt.hasDerivAt (x := 1 - t)).comp t
      ((hasDerivAt_id t).const_sub 1)).const_sub 1
  obtain ⟨a, ha, ha₁, ha₂⟩ : ∃ a > 0, 12 * a ≤ ε ∧ 8 * a ≤ 1 :=
    ⟨min (ε / 12) (1 / 8), by positivity, by linarith [min_le_left (ε / 12) (1 / 8)],
      by linarith [min_le_right (ε / 12) (1 / 8)]⟩
  have hab : a < 2 * a := by linarith
  let f : ℝ × ℝ × ℝ → ℝ := fun p => (1 - switch a (2 * a) p.2.1) * h (p.1, 1 + 3 * p.2.1, p.2.2) +
    switch a (2 * a) p.2.1 * (1 - τ (1 - p.2.1))
  have hf₀ : ∀ p : ℝ × ℝ × ℝ, p.2.1 ≤ a → f p = h (p.1, 1 + 3 * p.2.1, p.2.2) := fun p hp => by
    simp [f, switch_of_le hab hp]
  have hf₁ : ∀ p : ℝ × ℝ × ℝ, 2 * a ≤ p.2.1 → f p = 1 - τ (1 - p.2.1) := fun p hp => by
    simp [f, switch_of_ge hab hp]
  obtain ⟨ρ, hρ, hρa, hρ₁, hρ₂⟩ : ∃ ρ > 0, ρ ≤ a ∧ ρ ≤ ρ₀ ∧ ρ ≤ (1 - m) / 2 :=
    ⟨min a (min ρ₀ ((1 - m) / 2)), lt_min ha (lt_min hρ₀ (by linarith)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hq : ∀ p ∈ wideBox ρ, p.2.1 ≤ 3 * a → (p.1, 1 + 3 * p.2.1, p.2.2) ∈ wideBox ε := by
    rintro p ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩ hp
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hφ : ∀ t, -ρ < t → m ≤ 1 - τ (1 - t) := fun t ht => by
    have := (strictMono_of_deriv_pos hτd).monotone (show 1 - t ≤ 1 + ρ by linarith)
    linarith [hτ₁ (1 + ρ) (by linarith)]
  have hc : ∀ p ∈ wideBox ρ, ContDiffAt ℝ ∞ f p := fun p hp => by
    have h₁ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => 1 - τ (1 - p.2.1)) p :=
      contDiffAt_const.sub (hτ.contDiffAt.comp p (by fun_prop))
    have h₂ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => switch a (2 * a) p.2.1) p :=
      (contDiff_switch _ _).contDiffAt.comp p (by fun_prop)
    rcases lt_or_ge p.2.1 (3 * a) with ht | ht
    · exact ((contDiffAt_const.sub h₂).mul (((hh.contDiffOn.contDiffAt
        ((isOpen_wideBox η).mem_nhds (wideBox_mono hεη (hq p hp ht.le)))).comp
          (f := fun p : ℝ × ℝ × ℝ => (p.1, 1 + 3 * p.2.1, p.2.2)) p (by fun_prop)))).add
            (h₂.mul h₁)
    · refine h₁.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const (by fun_prop :
        Continuous fun p : ℝ × ℝ × ℝ => p.2.1)).mem_nhds (show 2 * a < p.2.1 by linarith)]
        with q hq using hf₁ q hq.le
  refine ⟨f, ρ, hρ, ⟨fun p hp => (hc p hp).contDiffWithinAt, fun p hp => ?_⟩, fun p hp => ?_,
    fun p _ hp => hf₀ p (by linarith), fun p hp => ?_⟩
  · rcases lt_or_ge p.2.1 (3 * a) with ht | ht
    · have hq := hq p hp ht.le
      have h₁ := (((contDiff_switch a (2 * a)).differentiable (by simp)).differentiableAt
        (x := p.2.1)).hasDerivAt
      have h₂ : HasDerivAt (fun t => h (p.1, 1 + 3 * t, p.2.2))
          (3 * fderiv ℝ h (p.1, 1 + 3 * p.2.1, p.2.2) (0, 1, 0)) p.2.1 := by
        have := (hh.hasFDerivAt (wideBox_mono hεη hq)).comp_hasDerivAt (p.2.1 : ℝ)
          ((hasDerivAt_const p.2.1 p.1).prodMk ((((hasDerivAt_id p.2.1).const_mul 3).const_add
            1).prodMk (hasDerivAt_const p.2.1 p.2.2)))
        rw [← smul_eq_mul, ← map_smul]
        simpa [Function.comp_def] using this
      rw [fderiv_up ((hc p hp).differentiableAt (by simp))
        (((h₁.const_sub 1).mul h₂).add (h₁.mul (hτ' p.2.1)))]
      have h₃ := hh.pos _ (wideBox_mono hεη hq)
      have h₄ := (H _ hq).2.trans (hφ _ hp.2.1.1)
      have h₅ := mul_nonneg (deriv_switch_nonneg hab p.2.1) (sub_nonneg.2 h₄)
      have h₆ := switch_nonneg a (2 * a) p.2.1
      have h₇ := switch_le_one a (2 * a) p.2.1
      have h₈ := hτd (1 - p.2.1)
      rcases le_or_gt (switch a (2 * a) p.2.1) (1 / 2) with h₉ | h₉
      · nlinarith [mul_pos (show 0 < 1 - switch a (2 * a) p.2.1 by linarith) h₃,
          mul_nonneg h₆ h₈.le]
      · nlinarith [mul_nonneg (sub_nonneg.2 h₇) h₃.le, 
          mul_pos (show 0 < switch a (2 * a) p.2.1 by linarith) h₈]
    · rw [fderiv_up ((hc p hp).differentiableAt (by simp)) ((hτ' p.2.1).congr_of_eventuallyEq ?_)]
      · exact hτd _
      · filter_upwards [lt_mem_nhds (show 2 * a < p.2.1 by linarith)] with t ht
        exact hf₁ (p.1, t, p.2.2) ht.le
  · have hm₀ : 0 < m := by
      have := H (1 / 2, 1 / 2, 0) (box_subset_wideBox hε ⟨by norm_num, by norm_num, by norm_num⟩)
      linarith
    have h₁ := hm₀.trans_le (hφ _ hp.2.1.1)
    rcases lt_or_ge p.2.1 (3 * a) with ht | ht
    · have h₂ := (H _ (hq p hp ht.le)).1
      have h₆ := switch_nonneg a (2 * a) p.2.1
      have h₇ := switch_le_one a (2 * a) p.2.1
      rcases le_or_gt (switch a (2 * a) p.2.1) (1 / 2) with h₉ | h₉
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h₂) (mul_nonneg h₆ h₁.le)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h₂.le)
          (mul_pos (by linarith) h₁)
    · rwa [hf₁ p (by linarith)]
  · rw [hf₁ p (by linarith), hτ₀ _ (by linarith)]
    ring

theorem flip_mem_wideBox {p : ℝ × ℝ × ℝ} (hp : p ∈ wideBox η) :
    (p.1, 1 - p.2.1, p.2.2) ∈ wideBox η :=
  ⟨hp.1, ⟨by linarith [hp.2.1.2], by linarith [hp.2.1.1]⟩, hp.2.2⟩

/-- Heights measured downwards. -/
theorem IsHeight.flip (hh : IsHeight h η) :
    IsHeight (fun p => 1 - h (p.1, 1 - p.2.1, p.2.2)) η := by
  have hc : ∀ p ∈ wideBox η, ContDiffAt ℝ ∞ (fun p => 1 - h (p.1, 1 - p.2.1, p.2.2)) p :=
    fun p hp => contDiffAt_const.sub ((hh.contDiffOn.contDiffAt
      ((isOpen_wideBox η).mem_nhds (flip_mem_wideBox hp))).comp
        (f := fun p : ℝ × ℝ × ℝ => (p.1, 1 - p.2.1, p.2.2)) p (by fun_prop))
  refine ⟨fun p hp => (hc p hp).contDiffWithinAt, fun p hp => ?_⟩
  have hq := flip_mem_wideBox hp
  have h₂ : HasDerivAt (fun t => 1 - h (p.1, 1 - t, p.2.2))
      (fderiv ℝ h (p.1, 1 - p.2.1, p.2.2) (0, 1, 0)) p.2.1 := by
    have := ((hh.hasFDerivAt hq).comp_hasDerivAt (p.2.1 : ℝ)
      ((hasDerivAt_const p.2.1 p.1).prodMk (((hasDerivAt_id p.2.1).const_sub
        1).prodMk (hasDerivAt_const p.2.1 p.2.2)))).const_sub 1
    rw [← map_neg] at this
    simpa [Function.comp_def] using this
  rw [fderiv_up ((hc p hp).differentiableAt (by simp)) h₂]
  exact hh.pos _ hq

/-- **The heights of the piece of a box above (`true`) or below a smaller box** with the heights
`h`. -/
theorem exists_height (hη : 0 < η) (hh : IsHeight h η) (hb : ∀ p ∈ box, h p ∈ Ioo (0 : ℝ) 1) :
    ∀ e, ∃ (f : ℝ × ℝ × ℝ → ℝ) (ρ : ℝ), 0 < ρ ∧ IsHeight f ρ ∧
      (∀ p ∈ wideBox ρ, 0 < inward (!e) (f p)) ∧
      (∀ p ∈ wideBox ρ, |p.2.1 - level !e| < ρ →
        f p = h (p.1, level e + 3 * (p.2.1 - level !e), p.2.2)) ∧
      ∀ p : ℝ × ℝ × ℝ, |p.2.1 - level e| < ρ → f p = p.2.1
  | true => by
    obtain ⟨f, ρ, hρ, hf, hf₀, hf₁, hf₂⟩ := exists_height_above hη hh hb
    refine ⟨f, ρ, hρ, hf, hf₀, fun p hp ht => ?_, fun p ht => hf₂ p ?_⟩
    · have ht : |p.2.1 - 0| < ρ := ht
      rw [hf₁ p hp (by linarith [(abs_lt.1 ht).2])]
      simp [level]
    · have ht : |p.2.1 - 1| < ρ := ht
      linarith [(abs_lt.1 ht).1]
  | false => by
    obtain ⟨f, ρ, hρ, hf, hf₀, hf₁, hf₂⟩ := exists_height_above hη hh.flip fun p hp => by
      have := hb (p.1, 1 - p.2.1, p.2.2)
        ⟨hp.1, ⟨by linarith [hp.2.1.2], by linarith [hp.2.1.1]⟩, hp.2.2⟩
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
    refine ⟨_, ρ, hρ, hf.flip, fun p hp => ?_, fun p hp ht => ?_, fun p ht => ?_⟩
    · change 0 < 1 - (1 - f (p.1, 1 - p.2.1, p.2.2))
      linarith [hf₀ _ (flip_mem_wideBox hp)]
    · have ht : |p.2.1 - 1| < ρ := ht
      rw [hf₁ _ (flip_mem_wideBox hp) (by simp only; linarith [(abs_lt.1 ht).1]), sub_sub_cancel]
      congr 3
      norm_num [level]
      ring
    · have ht : |p.2.1 - 0| < ρ := ht
      rw [hf₂ _ (by simp only; linarith [(abs_lt.1 ht).2])]
      ring

end FurtherTheorems.GraphHQFT

end
