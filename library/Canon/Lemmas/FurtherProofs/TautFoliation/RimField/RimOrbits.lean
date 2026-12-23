/-
The orbits on the unit circle between the zeros of a turning function.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Sheets

/-!
# The orbits on the unit circle

From each zero where the function `c` grows two orbits on the unit circle go to the next zeros, one
anticlockwise and one clockwise.  An orbit is determined by its direction and by either end.

## Main results

* `RimField.exists_isRimOrbit_of_source`: the two orbits from a zero;
* `RimField.IsRimOrbit.exists_add`, `RimField.IsRimOrbit.exists_add'`: they are unique.
-/

noncomputable section

open Set Filter Topology Complex
open scoped ContDiff

namespace FurtherProofs.TautFoliation.RimField

variable {c : ℂ → ℝ} {u v : ℝ → ℂ} {w w' w₁ : ℂ}

/-- Curves that follow `c` and meet at a time agree. -/
theorem eq_of_follows (hc : IsTurning c) (hu : ∀ τ, HasDerivAt u (c (u τ) * I * u τ) τ)
    (hv : ∀ τ, HasDerivAt v (c (v τ) * I * v τ) τ) {σ : ℝ} (h : u σ = v σ) (τ : ℝ) : u τ = v τ := by
  refine FlowOrbit.eqOn_of_hasDerivWithinAt (F := fun z => c z * I * z)
    (a := min σ τ) (b := max σ τ) (c := σ) ?_ ⟨min_le_left _ _, le_max_left _ _⟩
    (fun s _ => (hu s).hasDerivWithinAt) (fun s _ => (hv s).hasDerivWithinAt) h
    ⟨min_le_right _ _, le_max_right _ _⟩
  exact ((Complex.ofRealCLM.contDiff.comp (hc.contDiff.of_le (by simp))).mul contDiff_const).mul
    contDiff_id

/-- Near a zero where `c` grows the curves that follow `c` are exponential. -/
theorem exists_eq_exp (hc : IsTurning c) (hw : w ∈ rimZeros c 1) : ∃ δ > 0, ∀ α : ℝ, |α| < δ →
    c (w * exp (α * I)) = α ∧ ∀ u : ℝ → ℂ, (∀ τ, HasDerivAt u (c (u τ) * I * u τ) τ) →
      ∀ T, u T = w * exp (α * I) → ∀ τ ≤ T, u τ = w * exp ((α * Real.exp (τ - T) : ℝ) * I) := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hw.2
  have h0 : ∀ α : ℝ, |α| < δ → c (w * exp (α * I)) = α := fun α hα => by
    rw [h (by simpa using hα), one_mul]
  refine ⟨δ, hδ, fun α hα => ⟨h0 α hα, fun u hu T hT τ hτ => ?_⟩⟩
  refine FlowOrbit.eqOn_of_hasDerivWithinAt (F := fun z => c z * I * z) (a := τ) (b := T) (c := T)
    (((Complex.ofRealCLM.contDiff.comp (hc.contDiff.of_le (by simp))).mul contDiff_const).mul
      contDiff_id) ⟨hτ, le_rfl⟩ (fun s _ => (hu s).hasDerivWithinAt)
    (g := fun s => w * exp ((α * Real.exp (s - T) : ℝ) * I)) (fun s hs => ?_) (by simp [hT])
    ⟨le_rfl, hτ⟩
  have h1 : |α * Real.exp (s - T)| < δ := by
    rw [abs_mul, Real.abs_exp]
    exact (mul_le_of_le_one_right (abs_nonneg α) (Real.exp_le_one_iff.2 (by linarith [hs.2]))
      ).trans_lt hα
  have h2 := (((((hasDerivAt_id s).sub_const T).exp.const_mul α).ofReal_comp.mul_const I).cexp
    ).const_mul w
  refine (h2.congr_deriv ?_).hasDerivWithinAt
  simp only [id, h0 _ h1]
  push_cast
  ring

/-- No zero is of both kinds. -/
theorem notMem_rimZeros (h : w ∈ rimZeros c 1) : w ∉ rimZeros c (-1) := fun h' => by
  obtain ⟨θ, ⟨h1, h2⟩, hθ⟩ := (((h.2.and h'.2).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  exact hθ (by simp only [mem_singleton_iff]; linarith [h1.symm.trans h2])

namespace IsRimOrbit

theorem turning_ne_zero (hc : IsTurning c) (h : IsRimOrbit c u w w') (τ : ℝ) : c (u τ) ≠ 0 :=
  fun h0 => by
    have h1 : ∀ σ, u σ = u τ := eq_of_follows hc h.hasDerivAt (v := fun _ => u τ) (fun σ => by
      simpa [h0] using hasDerivAt_const σ (u τ)) (σ := τ) rfl
    have h2 : u = fun _ => u τ := funext h1
    have h3 : w = u τ := tendsto_nhds_unique (h2 ▸ h.tendsto_atBot) tendsto_const_nhds
    have h4 : w' = u τ := tendsto_nhds_unique (h2 ▸ h.tendsto_atTop) tendsto_const_nhds
    exact notMem_rimZeros h.source_mem (h3.trans h4.symm ▸ h.target_mem)

/-- Such an orbit does not change its direction. -/
theorem turning_mul_pos (hc : IsTurning c) (h : IsRimOrbit c u w w') (σ τ : ℝ) :
    0 < c (u σ) * c (u τ) := by
  have h1 : Continuous fun τ => c (u τ) := hc.contDiff.continuous.comp h.contDiff.continuous
  by_contra! h2
  have h3 : (0 : ℝ) ∈ uIcc (c (u σ)) (c (u τ)) := by
    rw [mem_uIcc]
    rcases le_total 0 (c (u σ)) with h3 | h3
    · exact .inr ⟨nonpos_of_mul_nonpos_right h2 (h3.lt_of_ne (h.turning_ne_zero hc σ).symm), h3⟩
    · exact .inl ⟨h3, by
        by_contra! h4
        exact h2.not_gt (mul_pos_of_neg_of_neg (h3.lt_of_ne (h.turning_ne_zero hc σ)) h4)⟩
  obtain ⟨ρ, -, hρ⟩ := intermediate_value_uIcc h1.continuousOn h3
  exact h.turning_ne_zero hc ρ hρ

/-- Near its source the orbit is at small angles from it. -/
theorem exists_eq_exp (h : IsRimOrbit c u w w') {δ : ℝ} (hδ : 0 < δ) :
    ∃ (T α : ℝ), |α| < δ ∧ u T = w * exp (α * I) := by
  have hw : ‖w‖ = 1 := h.source_mem.1
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero)
  have hθ : Tendsto (fun τ => arg (u τ / w)) atBot (𝓝 0) := by
    have h1 : Tendsto (fun τ => u τ / w) atBot (𝓝 1) := by
      simpa [hw0] using h.tendsto_atBot.div_const w
    have h2 := (continuousAt_arg (x := 1) (by simp)).tendsto.comp h1
    rwa [arg_one] at h2
  obtain ⟨T, hT⟩ := (hθ.eventually (Metric.ball_mem_nhds 0 hδ)).exists
  refine ⟨T, arg (u T / w), by simpa using hT, ?_⟩
  have h1 := Complex.norm_mul_exp_arg_mul_I (u T / w)
  rw [norm_div, h.norm_eq, hw, div_one, Complex.ofReal_one, one_mul] at h1
  rw [h1, mul_div_cancel₀ _ hw0]

/-- **Two orbits from one zero in one direction** differ by a time. -/
theorem exists_add (hc : IsTurning c) (h : IsRimOrbit c u w w') (h' : IsRimOrbit c v w w₁)
    (hs : 0 < c (u 0) * c (v 0)) : ∃ s, ∀ τ, v τ = u (τ + s) := by
  suffices hm : ∃ σ τ, v τ = u σ by
    obtain ⟨σ, τ, hm⟩ := hm
    refine ⟨σ - τ, eq_of_follows hc h'.hasDerivAt (v := fun ρ => u (ρ + (σ - τ)))
      (fun ρ => (h.hasDerivAt _).comp_add_const ρ _) (σ := τ) ?_⟩
    rw [hm, add_sub_cancel]
  obtain ⟨δ, hδ, H⟩ := RimField.exists_eq_exp hc h.source_mem
  obtain ⟨T, α, hα, hT⟩ := h.exists_eq_exp hδ
  obtain ⟨T', α', hα', hT'⟩ := h'.exists_eq_exp hδ
  have h1 : 0 < α * α' := by
    have h2 := h.turning_mul_pos hc T 0
    have h3 := h'.turning_mul_pos hc 0 T'
    rw [hT, (H α hα).1] at h2
    rw [hT', (H α' hα').1] at h3
    nlinarith [mul_pos (mul_pos h2 hs) h3, sq_nonneg (c (u 0) * c (v 0))]
  have h2 : 0 < α' / α := by
    rw [← mul_div_mul_left _ _ (left_ne_zero_of_mul h1.ne')]
    exact div_pos h1 (mul_self_pos.2 (left_ne_zero_of_mul h1.ne'))
  rcases le_total (Real.log (α' / α)) 0 with h3 | h3
  · refine ⟨T + Real.log (α' / α), T', ?_⟩
    rw [(H α hα).2 u h.hasDerivAt T hT _ (by linarith), hT', add_sub_cancel_left, Real.exp_log h2,
      mul_div_cancel₀ _ (left_ne_zero_of_mul h1.ne')]
  · refine ⟨T, T' - Real.log (α' / α), ?_⟩
    rw [(H α' hα').2 v h'.hasDerivAt T' hT' _ (by linarith), hT, sub_sub_cancel_left, Real.exp_neg,
      Real.exp_log h2, inv_div, mul_div_cancel₀ _ (right_ne_zero_of_mul h1.ne')]

/-- **Two orbits to one zero in one direction** differ by a time. -/
theorem exists_add' (hc : IsTurning c) (h : IsRimOrbit c u w w') (h' : IsRimOrbit c v w₁ w')
    (hs : 0 < c (u 0) * c (v 0)) : ∃ s, ∀ τ, v τ = u (τ + s) := by
  obtain ⟨s, h1⟩ := h.reverse.exists_add hc.neg h'.reverse (by simpa using hs)
  refine ⟨-s, fun τ => ?_⟩
  have h2 := h1 (-τ)
  rw [neg_neg] at h2
  rw [h2]
  congr 1
  ring

end IsRimOrbit

/-- **From a zero where `c` grows** an orbit goes in either direction. -/
theorem exists_isRimOrbit_of_source (hc : IsTurning c) (hw : w ∈ rimZeros c 1) {k : ℝ}
    (hk : k ≠ 0) : ∃ u w', IsRimOrbit c u w w' ∧ 0 < k * c (u 0) := by
  obtain ⟨δ, hδ, H⟩ := exists_eq_exp hc hw
  set α : ℝ := δ / 2 / |k| * k
  have hα : |α| < δ := by
    rw [abs_mul, abs_of_pos (by positivity), div_mul_cancel₀ _ (abs_pos.2 hk).ne']
    exact half_lt_self hδ
  have hα0 : 0 < k * α := by
    have : 0 < k * k := mul_self_pos.2 hk
    have h1 : k * α = δ / 2 / |k| * (k * k) := by ring
    rw [h1]
    positivity
  have hv : c (w * exp (α * I)) = α := (H α hα).1
  obtain ⟨u, w₁, w', hu, hu0⟩ := exists_isRimOrbit hc (v := w * exp (α * I))
    (by rw [norm_mul, hw.1, Complex.norm_exp_ofReal_mul_I, one_mul])
    (by rw [hv]; exact right_ne_zero_of_mul hα0.ne')
  obtain rfl : w₁ = w := by
    refine tendsto_nhds_unique hu.tendsto_atBot ?_
    have h1 : Tendsto (fun τ : ℝ => w * exp ((α * Real.exp (τ - 0) : ℝ) * I)) atBot (𝓝 w) := by
      have h2 : Tendsto (fun τ : ℝ => α * Real.exp (τ - 0)) atBot (𝓝 0) := by
        simpa using Real.tendsto_exp_atBot.const_mul α
      have h3 : Continuous fun a : ℝ => w * exp (a * I) := by fun_prop
      have h4 := (h3.tendsto 0).comp h2
      rwa [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h4
    exact h1.congr' ((eventually_le_atBot 0).mono fun τ hτ =>
      ((H α hα).2 u hu.hasDerivAt 0 hu0 τ hτ).symm)
  exact ⟨u, w', hu, by rwa [hu0, hv]⟩

end FurtherProofs.TautFoliation.RimField

end
