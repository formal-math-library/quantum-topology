/-
Curves near translates of a cylinder, for targets with two ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylinderExponent
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LimitEnergy
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEndedCurves
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.WindowDrift

/-!
# Stiffness for targets with two ends

If a curve for the target of either end that is near translates of a cylinder on short pieces is
near one translate, the same holds for all targets with these two ends: the covectors grow like a
power of the radius, so the curve is between the ends on boundedly many short pieces only.

## Main definitions

* `KnotContact.Compactness.IsStiff`: curves near translates on short pieces are near one.

## Main results

* `KnotContact.Compactness.Target.isStiff_isTwoEnded`: stiffness for targets with two ends.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.Compactness

/-- A curve for a target in `𝒯` that is near translates of `W` on short pieces is near one
translate. -/
def IsStiff (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (W : ℂ → Phase) : Prop :=
  ∀ η > 0, ∃ η' > 0, ∀ T ∈ 𝒯, ∀ (u : ℂ → Phase) (x r r' : ℝ), 0 < r → 2 * r ≤ r' →
    IsBoundedCurve T L R upperHalf {z | r / 2 < ‖z - x‖ ∧ ‖z - x‖ < 2 * r'} u →
    (∀ t, r ≤ t → 2 * t ≤ r' → IsNearTranslate W η' u x t (2 * t)) → IsNearTranslate W η u x r r'

variable {T T₀ T₁ : Target} {A₀ A₁ : Set Phase} {L : Set Phase} {R : ℝ} {W u : ℂ → Phase}
  {κ x r r' ε η P Q : ℝ}

/-- The covectors on a half circle have comparable sizes. -/
theorem exists_abs_log_norm_sub_le (hκ : ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      W (a * z) = scaleFibre (a ^ κ) (W z)) (hW : ∀ z ∈ upperHalf, z ≠ 0 → (W z).2 ≠ 0)
    (hWc : ContinuousOn W ({0}ᶜ ∩ upperHalf)) : ∃ C : ℝ, ∀ (u : ℂ → Phase) (x r r' : ℝ), 0 < r →
      2 * r ≤ r' → (∀ t, r ≤ t → 2 * t ≤ r' → IsNearTranslate W (1 / 2) u x t (2 * t)) →
        ∀ z ∈ upperHalf, r ≤ ‖z - x‖ → ‖z - x‖ ≤ r' →
          |Real.log ‖(u z).2‖ - Real.log ‖(u (x + ‖z - x‖ * Complex.I)).2‖| ≤ C := by
  have hK : IsCompact (Metric.sphere (0 : ℂ) 1 ∩ upperHalf) :=
    (isCompact_sphere _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hK0 {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1 ∩ upperHalf) : z ≠ 0 := by
    rintro rfl
    simpa using hz.1
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun z => Real.log ‖(W z).2‖)
    (((hWc.mono fun z hz => ⟨hK0 hz, hz.2⟩).snd.norm).log fun z hz =>
      norm_ne_zero_iff.2 (hW z hz.2 (hK0 hz)))
  refine ⟨2 + 2 * C, fun u x r r' hr hrr h z hz h1 h2 => ?_⟩
  obtain ⟨s, hs, h3, h4⟩ := exists_translate hr hrr h hz h1 h2
  set t := ‖z - x‖
  have ht : 0 < t := hr.trans_le h1
  have hp := Real.rpow_pos_of_pos ht κ
  have hlog {θ : ℂ} (hθ : θ ∈ Metric.sphere (0 : ℂ) 1 ∩ upperHalf) {y : Phase}
      (h : relDist y (scaleFibre s (W (t * θ))) ≤ 1 / 2) :
      |Real.log ‖y.2‖ - Real.log (s * t ^ κ)| ≤ 1 + C := by
    have hWθ := norm_pos_iff.2 (hW θ hθ.2 (hK0 hθ))
    rw [hκ t ht θ hθ.2 (hK0 hθ), scaleFibre_scaleFibre] at h
    have h5 := abs_log_norm_sub_le (smul_ne_zero (by positivity) (norm_pos_iff.1 hWθ)) le_rfl h
    rw [scaleFibre, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.log_mul (by positivity) hWθ.ne'] at h5
    have h6 := abs_le.1 h5
    have h7 := abs_le.1 (hC θ hθ)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h5 : (t : ℂ) * ((t⁻¹ : ℝ) * (z - x)) = z - x := by
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne', Complex.ofReal_one, one_mul]
  have h6 := abs_le.1 (hlog (θ := (t⁻¹ : ℝ) * (z - x)) ⟨by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ ht.ne', by
    have h7 : 0 ≤ t⁻¹ * z.im := mul_nonneg (inv_nonneg.2 ht.le) hz
    simpa [upperHalf] using h7⟩ (h5.symm ▸ h3))
  have h7 := abs_le.1 (hlog (θ := Complex.I) ⟨by simp, by simp [upperHalf]⟩ h4)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The drift on a piece where the map is a curve for a target for which the cylinder is stiff. -/
theorem abs_drift_sub_le_of_stiff (hκ : ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      W (a * z) = scaleFibre (a ^ κ) (W z)) (hW : (W Complex.I).2 ≠ 0) (hε : ε ≤ η)
    (hη : η ≤ 1 / 2) (hr : 0 < r) (hrr : 2 * r ≤ r')
    (h : ∀ t, r ≤ t → 2 * t ≤ r' → IsNearTranslate W ε u x t (2 * t)) {a b : ℝ} (ha : r ≤ a)
    (hab : a ≤ b) (hb : b ≤ r')
    (hu : IsBoundedCurve T L R upperHalf {z | a < ‖z - x‖ ∧ ‖z - x‖ < b} u)
    (hst : ∀ r r' : ℝ, 0 < r → 2 * r ≤ r' →
      IsBoundedCurve T L R upperHalf {z | r / 2 < ‖z - x‖ ∧ ‖z - x‖ < 2 * r'} u →
      (∀ t, r ≤ t → 2 * t ≤ r' → IsNearTranslate W ε u x t (2 * t)) →
        IsNearTranslate W η u x r r') :
    |drift κ u x a - drift κ u x b| ≤ 12 * η := by
  have ha0 : 0 < a := hr.trans_le ha
  rcases le_total b (8 * a) with h1 | h1
  · have h2 := abs_drift_sub_le hκ hW (hε.trans hη) hr hrr h 3 ha hab hb (by norm_num; exact h1)
    push_cast at h2
    linarith
  · have h2 := hst (2 * a) (b / 2) (by linarith) (by linarith)
      (by rwa [mul_div_cancel_left₀ a two_ne_zero, mul_div_cancel₀ b two_ne_zero])
      fun t ht ht' => h t (by linarith) (by linarith)
    have h3 := abs_le.1 (h2.abs_drift_sub_le hκ hW hη (by linarith) ⟨le_rfl, by linarith⟩
      ⟨by linarith, le_rfl⟩)
    have h4 := abs_le.1 (abs_drift_sub_le hκ hW (hε.trans hη) hr hrr h 1 ha
      (by linarith : a ≤ 2 * a) (by linarith) (by norm_num))
    have h5 := abs_le.1 (abs_drift_sub_le hκ hW (hε.trans hη) hr hrr h 1
      (by linarith : r ≤ b / 2) (by linarith : b / 2 ≤ b) hb (by linarith))
    push_cast at h4 h5
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Radii at which the covectors have bounded sizes are comparable. -/
theorem log_sub_log_le_of_abs_le (hκ : ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      W (a * z) = scaleFibre (a ^ κ) (W z)) (hκ0 : κ ≠ 0) (hW : (W Complex.I).2 ≠ 0)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) (hεκ : 8 * ε ≤ |κ| * Real.log 2) (hr : 0 < r)
    (hrr : 2 * r ≤ r') (h : ∀ t, r ≤ t → 2 * t ≤ r' → IsNearTranslate W ε u x t (2 * t)) {a b : ℝ}
    (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ r') {C : ℝ}
    (hC : |Real.log ‖(u (x + a * Complex.I)).2‖ - Real.log ‖(u (x + b * Complex.I)).2‖| ≤ C) :
    Real.log b - Real.log a ≤ 2 * (C + 1) / |κ| := by
  have ha0 : 0 < a := hr.trans_le ha
  have hb0 : 0 < b := ha0.trans_le hab
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hκ1 : 0 < |κ| := abs_pos.2 hκ0
  set y := Real.log b - Real.log a
  have hy : 0 ≤ y := sub_nonneg.2 (Real.log_le_log ha0 hab)
  set n := ⌈y / Real.log 2⌉₊
  have hn : y / Real.log 2 ≤ n := Nat.le_ceil _
  have hn' : (n : ℝ) < y / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : b ≤ 2 ^ n * a := by
    rw [← Real.log_le_log_iff hb0 (by positivity), Real.log_mul (by positivity) ha0.ne',
      Real.log_pow]
    have := (div_le_iff₀ h2).1 hn
    linarith
  have h4 := abs_drift_sub_le hκ hW (by linarith) hr hrr h n ha hab hb h3
  have h5 : κ * y = (Real.log ‖(u (x + b * Complex.I)).2‖ - Real.log ‖(u (x + a * Complex.I)).2‖) +
      (drift κ u x a - drift κ u x b) := by
    simp only [drift, y]
    ring
  have h6 : |κ| * y ≤ C + 4 * ε * n := by
    rw [← abs_of_nonneg hy, ← abs_mul, h5]
    rw [abs_sub_comm] at hC
    exact (abs_add_le _ _).trans (add_le_add hC h4)
  have h7 : 4 * ε * n ≤ |κ| * y / 2 + 1 := by
    have h8 : 4 * ε * n ≤ 4 * ε * (y / Real.log 2 + 1) := by gcongr
    have h9 : 4 * ε * (y / Real.log 2) ≤ |κ| * y / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ h2]
      nlinarith
    linarith
  rw [le_div_iff₀ hκ1]
  linarith

/-- **Stiffness for targets with two ends.** -/
theorem Target.isStiff_isTwoEnded
    (hT₀ : ContDiffOn ℝ ∞ T₀.acs punctured ∧ ContDiffOn ℝ ∞ T₀.weight punctured)
    (hT₁ : ContDiffOn ℝ ∞ T₁.acs punctured ∧ ContDiffOn ℝ ∞ T₁.weight punctured) (hκ0 : κ ≠ 0)
    (hκ : ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 → W (a * z) = scaleFibre (a ^ κ) (W z))
    (hW : ∀ z ∈ upperHalf, z ≠ 0 → (W z).2 ≠ 0) (hWc : ContinuousOn W ({0}ᶜ ∩ upperHalf))
    (h₀ : IsStiff {S | S.IsSame T₀} L R W) (h₁ : IsStiff {S | S.IsSame T₁} L R W) :
    IsStiff {T | T.IsTwoEnded T₀ T₁ A₀ A₁} L R W := by
  intro η hη
  rcases eq_empty_or_nonempty {T : Target | T.IsTwoEnded T₀ T₁ A₀ A₁} with he | ⟨T', hT'⟩
  · exact ⟨1, one_pos, by simp [he]⟩
  have hWI : (W Complex.I).2 ≠ 0 := hW _ (by simp [upperHalf]) Complex.I_ne_zero
  obtain ⟨C, hC⟩ := exists_abs_log_norm_sub_le hκ hW hWc
  obtain ⟨r₀, r₁', hr₀, hsize⟩ := hT'.exists_size
  set r₁ := max r₁' (r₀ + 1)
  have hr₁ : r₀ < r₁ := (lt_add_one r₀).trans_le (le_max_right _ _)
  set P := Real.log r₀ - |C|
  set Q := Real.log r₁ + |C|
  have hPQ : P < Q := by
    have h1 := Real.log_lt_log hr₀ hr₁
    have h2 := abs_nonneg C
    simp only [P, Q]
    linarith
  set Λ := 2 * (Q - P + 1) / |κ|
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * Real.exp Λ) (one_lt_two (α := ℝ))
  set η₁ := min η 1 / 128
  have hη₁ : 0 < η₁ := by positivity
  have hη₁1 : η₁ ≤ 1 / 128 := by
    simp only [η₁]
    gcongr
    exact min_le_right _ _
  have hη₁η : 128 * η₁ ≤ η := by
    simp only [η₁]
    linarith [min_le_left η 1]
  obtain ⟨ε₀, hε₀, hst₀⟩ := h₀ η₁ hη₁
  obtain ⟨ε₁, hε₁, hst₁⟩ := h₁ η₁ hη₁
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hκ1 : 0 < |κ| := abs_pos.2 hκ0
  obtain ⟨ε, hε, hεη, hε₀', hε₁', hεN, hεκ⟩ : ∃ ε > 0, ε ≤ η₁ ∧ ε ≤ ε₀ ∧ ε ≤ ε₁ ∧ 4 * ε * N ≤ η₁ ∧
      8 * ε ≤ |κ| * Real.log 2 := by
    have hN0 : (0 : ℝ) < 4 * (N + 1) := by positivity
    have hle {c : ℝ} (hc : 0 < c) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ c :=
      (eventually_le_nhds hc).filter_mono nhdsWithin_le_nhds
    have h8 : (0 : ℝ) < |κ| * Real.log 2 / 8 := by positivity
    obtain ⟨ε, ⟨⟨h1, h2, h3⟩, h4, h5⟩, hε⟩ := ((((hle hη₁).and ((hle hε₀).and (hle hε₁))).and
      ((hle (div_pos hη₁ hN0)).and (hle h8))).and self_mem_nhdsWithin).exists
    have hε' : 0 < ε := hε
    exact ⟨ε, hε, h1, h2, h3, by linarith [(le_div_iff₀ hN0).1 h4], by linarith⟩
  refine ⟨ε, hε, fun T (hT : T.IsTwoEnded T₀ T₁ A₀ A₁) u x r r' hr hrr hu hwin => ?_⟩
  have hmono {a b e e' : ℝ} (he : e ≤ e') (h : IsNearTranslate W e u x a b) :
      IsNearTranslate W e' u x a b :=
    h.imp fun s hs => ⟨hs.1, fun z hz h1 h2 => (hs.2 z hz h1 h2).trans he⟩
  set ℓ : ℝ → ℝ := fun t => Real.log ‖(u (x + t * Complex.I)).2‖ with hℓ
  have hdom {z : ℂ} (h1 : r ≤ ‖z - x‖) (h2 : ‖z - x‖ ≤ r') :
      z ∈ {z : ℂ | r / 2 < ‖z - x‖ ∧ ‖z - x‖ < 2 * r'} := ⟨by linarith, by linarith⟩
  have hpt {t : ℝ} (ht : t ∈ Icc r r') : ‖(x + t * Complex.I : ℂ) - x‖ = t := by
    simp [abs_of_nonneg (hr.le.trans ht.1)]
  have hupper {t : ℝ} (ht : t ∈ Icc r r') : (x + t * Complex.I : ℂ) ∈ upperHalf := by
    simpa [upperHalf] using hr.le.trans ht.1
  have hcont : ContinuousOn ℓ (Icc r r') := by
    refine ((hu.contDiffOn.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun t ht =>
      ⟨?_, hupper ht⟩).snd.norm).log fun t ht => norm_ne_zero_iff.2 (hu.mapsTo ⟨?_, hupper ht⟩)
    all_goals exact hdom (by rw [hpt ht]; exact ht.1) (by rw [hpt ht]; exact ht.2)
  have hsz {z : ℂ} (hz : z ∈ upperHalf) (h1 : r ≤ ‖z - x‖) (h2 : ‖z - x‖ ≤ r') :
      (ℓ ‖z - x‖ ≤ P → u z ∈ A₀) ∧ (Q ≤ ℓ ‖z - x‖ → u z ∈ A₁) := by
    have h3 := hu.mapsTo ⟨hdom h1 h2, hz⟩
    have h4 := abs_le.1 ((hC u x r r' hr hrr (fun t ht ht' => hmono (by linarith) (hwin t ht ht'))
      z hz h1 h2).trans (le_abs_self C))
    have h5 : 0 < ‖(u z).2‖ := norm_pos_iff.2 h3
    refine ⟨fun h => (hsize _ h3).1 ((Real.log_le_log_iff h5 hr₀).1 ?_), fun h =>
      (hsize _ h3).2 ((le_max_left r₁' (r₀ + 1)).trans
        ((Real.log_le_log_iff (hr₀.trans hr₁) h5).1 ?_))⟩
    · simp only [P, hℓ] at h h4
      linarith
    · simp only [Q, hℓ] at h h4
      linarith
  -- pieces in one of the ends
  have hend {a b : ℝ} (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ r')
      (hbad : ∀ t ∈ Icc a b, P < ℓ t → ¬ ℓ t < Q) :
      |drift κ u x a - drift κ u x b| ≤ 12 * η₁ := by
    have hn : Continuous fun z : ℂ => ‖z - x‖ := by fun_prop
    have hopen : IsOpen {z : ℂ | a < ‖z - x‖ ∧ ‖z - x‖ < b} :=
      (isOpen_lt continuous_const hn).inter (isOpen_lt hn continuous_const)
    have hu' := hu.mono hopen fun z hz => hdom (ha.trans hz.1.le) (hz.2.le.trans hb)
    have hcases : (∀ t ∈ Icc a b, ℓ t ≤ P) ∨ ∀ t ∈ Icc a b, Q ≤ ℓ t := by
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨t₁, ht₁, h1⟩, t₂, ht₂, h2⟩ := hcon
      have h3 := not_lt.1 (hbad t₁ ht₁ h1)
      have h4 : ℓ t₂ ≤ P := not_lt.1 fun h => hbad t₂ ht₂ h h2
      have h5 := isPreconnected_Icc.image ℓ (hcont.mono (Icc_subset_Icc ha hb))
      obtain ⟨t, ht, h5⟩ := h5.Icc_subset (mem_image_of_mem ℓ ht₂) (mem_image_of_mem ℓ ht₁)
        (show (P + Q) / 2 ∈ Icc (ℓ t₂) (ℓ t₁) from ⟨by linarith, by linarith⟩)
      exact hbad t ht (by linarith) (by linarith)
    rcases hcases with h1 | h1
    · refine abs_drift_sub_le_of_stiff hκ hWI hεη (by linarith) hr hrr hwin ha hab hb
        (isBoundedCurve_of_mapsTo_closure hT.contDiffOn_acs hT.contDiffOn_weight hT₀.1 hT₀.2
          hT.isOpen.1 hT.lower hu' fun z hz => subset_closure ((hsz hz.2 (ha.trans hz.1.1.le)
            (hz.1.2.le.trans hb)).1 (h1 _ ⟨hz.1.1.le, hz.1.2.le⟩))).1 fun r r' h2 h3 h4 h5 =>
        hst₀ T₀ (.refl T₀) u x r r' h2 h3 h4 fun t ht ht' => hmono hε₀' (h5 t ht ht')
    · refine abs_drift_sub_le_of_stiff hκ hWI hεη (by linarith) hr hrr hwin ha hab hb
        (isBoundedCurve_of_mapsTo_closure hT.contDiffOn_acs hT.contDiffOn_weight hT₁.1 hT₁.2
          hT.isOpen.2 hT.upper hu' fun z hz => subset_closure ((hsz hz.2 (ha.trans hz.1.1.le)
            (hz.1.2.le.trans hb)).2 (h1 _ ⟨hz.1.1.le, hz.1.2.le⟩))).1 fun r r' h2 h3 h4 h5 =>
        hst₁ T₁ (.refl T₁) u x r r' h2 h3 h4 fun t ht ht' => hmono hε₁' (h5 t ht ht')
  -- pieces between the ends are short
  have hbad {a b : ℝ} (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ r') (h1 : P < ℓ a) (h2 : ℓ a < Q)
      (h3 : P < ℓ b) (h4 : ℓ b < Q) : 2 * b < 2 ^ N * a := by
    have ha0 : 0 < a := hr.trans_le ha
    have h5 := log_sub_log_le_of_abs_le hκ hκ0 hWI hε.le (by linarith) hεκ hr hrr hwin ha hab hb
      (C := Q - P) (abs_le.2 ⟨by linarith, by linarith⟩)
    have h6 : b ≤ Real.exp Λ * a := by
      rw [← Real.log_le_log_iff (ha0.trans_le hab) (by positivity),
        Real.log_mul (Real.exp_pos _).ne' ha0.ne', Real.log_exp]
      linarith
    nlinarith
  have hdrift (t : ℝ) (ht : t ∈ Icc r r') : |drift κ u x t - drift κ u x r| ≤ 26 * η₁ := by
    have hr' : r ∈ Icc r r' := ⟨le_rfl, ht.1.trans ht.2⟩
    by_cases hex : ∃ t₀ ∈ Icc r r', P < ℓ t₀ ∧ ℓ t₀ < Q
    · obtain ⟨t₀, ht₀, h1, h2⟩ := hex
      have hpow : (0 : ℝ) < 2 ^ N := by positivity
      have hpow1 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ one_le_two
      have ht₀0 : 0 < t₀ := hr.trans_le ht₀.1
      have hN' {a b : ℝ} (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ r') (h : b ≤ 2 ^ N * a) :
          |drift κ u x a - drift κ u x b| ≤ η₁ :=
        (abs_drift_sub_le hκ hWI (by linarith) hr hrr hwin N ha hab hb h).trans hεN
      have key {t : ℝ} (ht : t ∈ Icc r r') : |drift κ u x t - drift κ u x t₀| ≤ 13 * η₁ := by
        rcases le_total t t₀ with h3 | h3
        · rcases le_total t₀ (2 ^ N * t) with h4 | h4
          · linarith [hN' ht.1 h3 ht₀.2 h4]
          · have h5 : t ≤ t₀ / 2 ^ N := (le_div_iff₀ hpow).2 (by linarith)
            have h6 : t₀ / 2 ^ N ≤ t₀ := div_le_self ht₀0.le hpow1
            have h7 := hend ht.1 h5 (h6.trans ht₀.2) fun t₁ ht₁ h8 h9 => by
              have h10 := hbad (ht.1.trans ht₁.1) (ht₁.2.trans h6) ht₀.2 h8 h9 h1 h2
              have h11 := (le_div_iff₀ hpow).1 ht₁.2
              linarith
            have h8 := hN' (ht.1.trans h5) h6 ht₀.2 (mul_div_cancel₀ t₀ hpow.ne').ge
            have h9 := abs_sub_le (drift κ u x t) (drift κ u x (t₀ / 2 ^ N)) (drift κ u x t₀)
            linarith
        · rw [abs_sub_comm]
          rcases le_total t (2 ^ N * t₀) with h4 | h4
          · linarith [hN' ht₀.1 h3 ht.2 h4]
          · have h6 : t₀ ≤ 2 ^ N * t₀ := le_mul_of_one_le_left ht₀0.le hpow1
            have h7 := hend (ht₀.1.trans h6) h4 ht.2 fun t₁ ht₁ h8 h9 => by
              have h10 := hbad ht₀.1 (h6.trans ht₁.1) (ht₁.2.trans ht.2) h1 h2 h8 h9
              linarith [ht₁.1, ht₀0.trans_le (h6.trans ht₁.1)]
            have h8 := hN' ht₀.1 h6 (h4.trans ht.2) le_rfl
            have h9 := abs_sub_le (drift κ u x t₀) (drift κ u x (2 ^ N * t₀)) (drift κ u x t)
            linarith
      have h3 := abs_sub_le (drift κ u x t) (drift κ u x t₀) (drift κ u x r)
      have h4 := key hr'
      rw [abs_sub_comm] at h4
      linarith [key ht]
    · rw [abs_sub_comm]
      linarith [hend le_rfl ht.1 ht.2 fun t₁ ht₁ h1 h2 =>
        hex ⟨t₁, ⟨ht₁.1, ht₁.2.trans ht.2⟩, h1, h2⟩]
  exact hmono (by linarith) (isNearTranslate_of_drift hκ hW (by linarith) (by linarith) hr hrr hwin
    hdrift)

end KnotContact.Compactness
