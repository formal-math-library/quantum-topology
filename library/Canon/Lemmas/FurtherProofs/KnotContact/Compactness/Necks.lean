/-
Necks and ends of holomorphic curves of small energy.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.GradientBound
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SmallEnergy

/-!
# Necks and ends

In a setting of compactness the gradients of bounded curves of small energy are bounded, so their
necks and ends have actions near zero, or they are near translates of cylinders.

## Main results

* `KnotContact.Compactness.IsLimitSetting.exists_isNearTranslate`,
  `KnotContact.Compactness.IsSetting.exists_isNearTranslate`: necks.
* `KnotContact.Compactness.IsSetting.exists_end`,
  `KnotContact.Compactness.IsSetting.exists_end_infinity`: ends.
* `KnotContact.Compactness.IsSetting.exists_end_of_disjoint`: ends between disjoint edges.
-/

open Set Filter Topology MeasureTheory Metric Bornology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 𝒯₀ : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {S : Set ℂ}

/-- **Necks for sequences of targets.**  For large `n`, a bounded curve for `T n` of small energy
between two half circles about `x` has actions near zero there, or it is near translates of one
cylinder on short pieces. -/
theorem IsLimitSetting.exists_isNearTranslate {T : ℕ → Target} (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∃ Λ ≥ 1, ∀ᶠ n in atTop, ∀ (u : ℂ → Phase) (x r r' : ℝ), 0 < r → r ≤ r' →
      IsBoundedCurve (T n) L R upperHalf {z | r / Λ < ‖z - x‖ ∧ ‖z - x‖ < Λ * r'} u →
      (T n).energy upperHalf {z | r / Λ < ‖z - x‖ ∧ ‖z - x‖ < Λ * r'} u ≤ ENNReal.ofReal ε →
      (∀ t ∈ Icc r r', |(T n).halfAction u x t| ≤ η) ∨
        ∃ i, ∀ t ∈ Icc r r', IsNearTranslate (V.map i) η u x (t / 2) (2 * t) ∧
          |(T n).halfAction u x t - V.action i| ≤ η := by
  have := h.isSetting.finite
  obtain ⟨e, H, he⟩ := ((eventually_all.2 fun i => mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (abs_pos.2 (h.isSetting.action_ne_zero i)))).and
      (self_mem_nhdsWithin (s := Ioi 0))).exists
  obtain ⟨C, hC⟩ := h.exists_gradientSize_le (E := 0) H
  refine h.exists_isNearTranslate_of_bound he (C := C) (hC.mono fun n hn => ?_) hη
  rintro _ rfl u z r hz hr hu hE
  exact hn u z r hz hr hu (.inl hE)

/-- **Necks.**  A bounded curve of small energy between two half circles about `x` has actions near
zero there, or it is near one translate of one cylinder. -/
theorem IsSetting.exists_isNearTranslate (h : IsSetting 𝒯 L R V) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∃ Λ ≥ 1, ∀ T ∈ 𝒯, ∀ (u : ℂ → Phase) (x r r' : ℝ), 0 < r → r ≤ r' →
      IsBoundedCurve T L R upperHalf {z | r / Λ < ‖z - x‖ ∧ ‖z - x‖ < Λ * r'} u →
      T.energy upperHalf {z | r / Λ < ‖z - x‖ ∧ ‖z - x‖ < Λ * r'} u ≤ ENNReal.ofReal ε →
      (∀ t ∈ Icc r r', |T.halfAction u x t| ≤ η) ∨
        ∃ i, IsNearTranslate (V.map i) η u x r r' ∧
          ∀ t ∈ Icc r r', |T.halfAction u x t - V.action i| ≤ η :=
  let ⟨_, he, _, hC⟩ := h.exists_hasGradientBound
  h.exists_isNearTranslate_of_bound he hC hη

/-- **Ends.**  At a point of the real line where a bounded curve of finite energy is not defined,
its action tends to zero, or it tends to a translate of a cylinder. -/
theorem IsSetting.exists_end (h : IsSetting 𝒯 L R V) {T : Target} (hT : T ∈ 𝒯) {w : ℂ → Phase}
    {a r : ℝ} (hr : 0 < r) (hw : IsBoundedCurve T L R upperHalf (ball (a : ℂ) r \ {(a : ℂ)}) w)
    (hE : T.energy upperHalf (ball (a : ℂ) r \ {(a : ℂ)}) w ≠ ⊤) :
    Tendsto (T.halfAction w a) (𝓝[>] 0) (𝓝 0) ∨
      ∃ i, Tendsto (T.halfAction w a) (𝓝[>] 0) (𝓝 (V.action i)) ∧ ∃ s : ℝ, 0 < s ∧
        Tendsto (fun z => relDist (w z) (scaleFibre s (V.map i (z - a))))
          (𝓝[upperHalf \ {(a : ℂ)}] a) (𝓝 0) :=
  let ⟨_, he, _, hC⟩ := h.exists_hasGradientBound
  h.exists_end_of_bound he hC hT hr hw hE

/-- **Ends between disjoint edges.**  If the edges right and left of such a point lie in disjoint
parts of the boundary, the curve tends to a translate of a cylinder there. -/
theorem IsSetting.exists_end_of_disjoint (h : IsSetting 𝒯 L R V) {T : Target} (hT : T ∈ 𝒯)
    {w : ℂ → Phase} {a r : ℝ} (hr : 0 < r)
    (hw : IsBoundedCurve T L R upperHalf (ball (a : ℂ) r \ {(a : ℂ)}) w)
    (hE : T.energy upperHalf (ball (a : ℂ) r \ {(a : ℂ)}) w ≠ ⊤) {L₀ L₁ : Set Phase}
    (hL₀ : IsLagrangianCone L₀) (hL₁ : IsLagrangianCone L₁) (hL : Disjoint L₀ L₁)
    (hside : ∀ s : ℝ, |s - a| < r → (a < s → w s ∈ L₁) ∧ (s < a → w s ∈ L₀)) :
    ∃ i, Tendsto (T.halfAction w a) (𝓝[>] 0) (𝓝 (V.action i)) ∧ ∃ s : ℝ, 0 < s ∧
      Tendsto (fun z => relDist (w z) (scaleFibre s (V.map i (z - a))))
        (𝓝[upperHalf \ {(a : ℂ)}] a) (𝓝 0) := by
  refine (h.exists_end hT hr hw hE).resolve_left fun h0 => ?_
  obtain ⟨e, he, C, hC⟩ := h.exists_hasGradientBound
  choose q hq hqr hqE using fun n : ℕ =>
    Target.exists_energy_annulus_le hr hE (inv_pos.2 n.cast_add_one_pos : 0 < (n + 1 : ℝ)⁻¹)
  have hn : ∀ n : ℕ, (0 : ℝ) < n + 2 := fun n => by positivity
  set t : ℕ → ℝ := fun n => min (q n) (r / 2) / (n + 2) with ht
  have ht0 : ∀ n, 0 < t n := fun n => div_pos (lt_min (hq n) (half_pos hr)) (hn n)
  have htq : ∀ n : ℕ, (n + 2) * t n = min (q n) (r / 2) := fun n => mul_div_cancel₀ _ (hn n).ne'
  have htr : ∀ n, t n < r := fun n => by
    nlinarith [htq n, min_le_right (q n) (r / 2), ht0 n, n.cast_nonneg (α := ℝ)]
  have hlim : Tendsto t atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨squeeze_zero
    (fun n => (ht0 n).le) (fun n => div_le_div_of_nonneg_right (min_le_right _ _) (hn n).le)
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop)), .of_forall ht0⟩
  have hsub : ∀ n : ℕ, {z : ℂ | t n / (n + 2) < ‖z - a‖ ∧ ‖z - a‖ < (n + 2) * t n} ⊆
      {z : ℂ | 0 < ‖z - a‖ ∧ ‖z - a‖ < q n} := fun n z hz =>
    ⟨(div_pos (ht0 n) (hn n)).trans hz.1, hz.2.trans_le ((htq n).trans_le (min_le_left _ _))⟩
  obtain ⟨φ, hφ, ⟨⟨y, s, hy, hs, H⟩, -⟩ | ⟨i, -, hi⟩⟩ :=
    (h.isLimitSetting fun _ => hT).exists_window_limit he
      (.of_forall fun _ _ hn => hC _ (hn ▸ hT)) (u := fun _ => w) (x := fun _ => a) ht0
      (fun n => hw.mono (isOpen_annulus _ _ _) ((hsub n).trans (hqr n)))
      fun n => (lintegral_mono_set (inter_subset_inter_left _ (hsub n))).trans (hqE n)
  · have h1 := H 1 (by simp [upperHalf]) one_ne_zero
    have h2 := H (-1) (by simp [upperHalf]) (neg_ne_zero.2 one_ne_zero)
    refine disjoint_left.1 hL (hL₀.mem_of_mem_closure y (mem_closure_of_tendsto h2
      (.of_forall fun n => hL₀.scale_mem _ ?_ _ (hs n))) hy) (hL₁.mem_of_mem_closure y
        (mem_closure_of_tendsto h1 (.of_forall fun n => hL₁.scale_mem _ ?_ _ (hs n))) hy)
    · have h3 := (hside (a + t (φ n) * -1) (by simpa [abs_of_pos (ht0 _)] using htr _)).2
        (by linarith [ht0 (φ n)])
      simpa using h3
    · have h3 := (hside (a + t (φ n) * 1) (by simpa [abs_of_pos (ht0 _)] using htr _)).1
        (by linarith [ht0 (φ n)])
      simpa using h3
  · exact h.action_ne_zero i (tendsto_nhds_unique hi (h0.comp (hlim.comp hφ.tendsto_atTop)))

/-- The same at infinity. -/
theorem IsSetting.exists_end_infinity (h : IsSetting 𝒯 L R V) {T : Target} (hT : T ∈ 𝒯)
    {w : ℂ → Phase} {r : ℝ} (hw : IsBoundedCurve T L R upperHalf (closedBall 0 r)ᶜ w)
    (hE : T.energy upperHalf (closedBall 0 r)ᶜ w ≠ ⊤) :
    Tendsto (T.halfAction w 0) atTop (𝓝 0) ∨
      ∃ i, Tendsto (T.halfAction w 0) atTop (𝓝 (V.action i)) ∧ ∃ s : ℝ, 0 < s ∧
        Tendsto (fun z => relDist (w z) (scaleFibre s (V.map i z)))
          (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0) :=
  let ⟨_, he, _, hC⟩ := h.exists_hasGradientBound
  h.exists_end_infinity_of_bound he hC hT hw hE

end KnotContact.Compactness
