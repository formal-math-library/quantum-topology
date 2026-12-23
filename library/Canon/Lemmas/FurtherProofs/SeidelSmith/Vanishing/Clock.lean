/-
Curves that follow a field at different speeds.
-/
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Changes of time

The horizontal lifts of the motion of the time to the fibres of a function follow its gradient
field, but at another speed: they reach a critical point at the time one, where the orbits of the
field need infinite time.  Both are carried into each other.

## Main results

* `FurtherProofs.SeidelSmith.exists_clock`
* `FurtherProofs.SeidelSmith.exists_orbit_of_line`
* `FurtherProofs.SeidelSmith.exists_line_of_orbit`
-/

open Filter Set Topology

namespace FurtherProofs.SeidelSmith

/-- **Change of time.**  A continuous speed that is bounded below has a clock. -/
theorem exists_clock {a : ℝ → ℝ} (ha : Continuous a) {c : ℝ} (hc : 0 < c) (hca : ∀ t, c ≤ a t) :
    ∃ m : ℝ → ℝ, m 0 = 0 ∧ StrictMono m ∧ Tendsto m atTop atTop ∧
      ∀ t, HasDerivAt m (a (m t))⁻¹ t := by
  let A : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, a r
  have hA : ∀ t, HasDerivAt A (a t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt
  have hA' : StrictMono A := strictMono_of_deriv_pos fun t => by
    rw [(hA t).deriv]
    exact hc.trans_le (hca t)
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun t => (hA t).continuousAt
  have h0 : A 0 = 0 := intervalIntegral.integral_same
  have hd : ∀ t, HasDerivAt (fun t => A t - c * t) (a t - c) t := fun t =>
    ((hA t).sub ((hasDerivAt_id t).const_mul c)).congr_deriv (by simp)
  have hmono : Monotone fun t => A t - c * t := monotone_of_deriv_nonneg
    (fun t => (hd t).differentiableAt) fun t => by
      rw [(hd t).deriv]
      exact sub_nonneg.2 (hca t)
  have hs : Function.Surjective A := hAc.surjective
    (tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono fun t ht => by
      have := hmono ht
      simp only [h0, mul_zero, sub_zero, sub_nonneg] at this
      exact this) (tendsto_id.const_mul_atTop hc))
    (tendsto_atBot_mono' _ ((eventually_le_atBot 0).mono fun t ht => by
      have := hmono ht
      simp only [h0, mul_zero, sub_zero, sub_nonpos] at this
      exact this) (tendsto_id.const_mul_atBot hc))
  let e := hA'.orderIsoOfSurjective A hs
  have he : ∀ t, A (e.symm t) = t := fun t => e.apply_symm_apply t
  refine ⟨e.symm, e.symm_apply_eq.2 h0.symm, e.symm.strictMono, e.symm.tendsto_atTop, fun t =>
    (hA _).of_local_left_inverse e.symm.continuous.continuousAt (hc.trans_le (hca _)).ne'
      (Eventually.of_forall he)⟩

/-- **From lines to orbits.**  A curve that follows the field `Y` at a speed comparable with the
inverse of the time to its end is an orbit of `Y` with another time, and this orbit converges
exponentially. -/
theorem exists_orbit_of_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : E → E}
    {u : ℝ → E} {k : E} {a : ℝ → ℝ} {M c C s₀ : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (hs₀ : s₀ < 1)
    (ha : ContinuousOn a (Ico s₀ 1)) (hac : ∀ s ∈ Ico s₀ 1, (1 - s) * a s ∈ Icc c C)
    (hu : ∀ s ∈ Ico s₀ 1, HasDerivWithinAt u (a s • Y (u s)) (Ico s₀ 1) s)
    (h1 : ∀ s ∈ Ico s₀ 1, ‖u s - k‖ ≤ M * (1 - s)) :
    ∃ x : ℝ → E, x 0 = u s₀ ∧ ContinuousOn x (Ici 0) ∧ (∀ t, 0 < t → HasDerivAt x (Y (x t)) t) ∧
      ∀ t, 0 ≤ t → ‖x t - k‖ ≤ M * (1 - s₀) * Real.exp (-C⁻¹ * t) := by
  have hτ : 0 < 1 - s₀ := sub_pos.2 hs₀
  -- the logarithmic time
  let S : ℝ → ℝ := fun σ => 1 - (1 - s₀) * Real.exp (-σ)
  have hS : ∀ σ, 0 ≤ σ → S σ ∈ Ico s₀ 1 := fun σ hσ => by
    have h4 : Real.exp (-σ) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hσ)
    exact ⟨by simp only [S]; nlinarith, sub_lt_self _ (mul_pos hτ (Real.exp_pos _))⟩
  let A : ℝ → ℝ := fun s => (1 - s) * a s
  have hA : Continuous fun σ => A (S (max σ 0)) :=
    ((by fun_prop : Continuous fun s : ℝ => 1 - s).continuousOn.mul ha).comp_continuous
      (by fun_prop) fun σ => hS _ (le_max_right _ _)
  obtain ⟨m, hm0, hmono, -, hm⟩ := exists_clock hA hc fun σ => (hac _ (hS _ (le_max_right _ _))).1
  have hm1 : ∀ t, 0 ≤ t → 0 ≤ m t := fun t ht => hm0 ▸ hmono.monotone ht
  have hmc : Continuous m := continuous_iff_continuousAt.2 fun t => (hm t).continuousAt
  refine ⟨fun t => u (S (m t)), by simp [hm0, S], ?_, fun t ht => ?_, fun t ht => ?_⟩
  · refine ContinuousOn.comp (t := Ico s₀ 1) (fun s hs => (hu s hs).continuousWithinAt) ?_
      fun t ht => hS _ (hm1 t ht)
    exact Continuous.continuousOn (by fun_prop)
  · have h4 : 0 < m t := hm0 ▸ hmono ht
    have h5 := hS _ h4.le
    have h6 : s₀ < S (m t) := by
      have h7 : Real.exp (-m t) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 h4)
      simp only [S]
      nlinarith
    have h7 : HasDerivAt (fun t => S (m t)) ((1 - S (m t)) * (A (S (m t)))⁻¹) t := by
      have h8 := ((HasDerivAt.exp (hm t).fun_neg).const_mul (1 - s₀)).const_sub 1
      rw [max_eq_left h4.le] at h8
      refine h8.congr_deriv ?_
      simp only [S]
      ring
    refine (((hu _ h5).hasDerivAt (Ico_mem_nhds h6 h5.2)).scomp t h7).congr_deriv ?_
    have h8 : (1 - S (m t)) * a (S (m t)) ≠ 0 := (hc.trans_le (hac _ h5).1).ne'
    rw [smul_smul, mul_right_comm, mul_inv_cancel₀ h8, one_smul]
  · have hd : ∀ r, HasDerivAt (fun r => m r - C⁻¹ * r) ((A (S (max (m r) 0)))⁻¹ - C⁻¹) r := fun r =>
      ((hm r).sub ((hasDerivAt_id r).const_mul _)).congr_deriv (by simp)
    have h4 : Monotone fun r => m r - C⁻¹ * r := monotone_of_deriv_nonneg
      (fun r => (hd r).differentiableAt) fun r => by
        have h5 := hac _ (hS (max (m r) 0) (le_max_right _ _))
        rw [(hd r).deriv]
        exact sub_nonneg.2 (inv_anti₀ (hc.trans_le h5.1) h5.2)
    have h5 := h4 ht
    simp only [hm0, mul_zero, sub_zero, sub_nonneg] at h5
    refine (h1 _ (hS _ (hm1 t ht))).trans ?_
    simp only [S, sub_sub_cancel]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)

/-- **From orbits to lines.**  Let `H` be a positive function along an orbit `x` of the field `Y`
that decreases from `(ρ τ)²` to zero at the rate `2 f`.  With the time `s` for which `H` is
`(ρ (1 - s))²` the orbit becomes a line. -/
theorem exists_line_of_orbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : E → E}
    {f : E → ℝ} {x : ℝ → E} {k : E} {H : ℝ → ℝ} {ρ τ c : ℝ} (hρ : ρ ≠ 0) (hτ : 0 < τ) (hc : 0 < c)
    (hxc : ContinuousOn x (Ici 0)) (hx : ∀ t, 0 < t → HasDerivAt x (Y (x t)) t)
    (hY : ∀ t, 0 ≤ t → ContinuousAt Y (x t)) (hf : ∀ t, 0 ≤ t → ContinuousAt f (x t))
    (hHc : ContinuousOn H (Ici 0)) (hH : ∀ t, 0 < t → HasDerivAt H (-(2 * f (x t))) t)
    (h0 : H 0 = (ρ * τ) ^ 2) (hpos : ∀ t, 0 ≤ t → 0 < H t) (hlow : ∀ t, 0 ≤ t → c * H t ≤ f (x t))
    (hk : Tendsto x atTop (𝓝 k)) :
    ∃ u : ℝ → E, u (1 - τ) = x 0 ∧ Tendsto u (𝓝[<] 1) (𝓝 k) ∧ ∀ s ∈ Ico (1 - τ) 1,
      (∃ t, 0 ≤ t ∧ u s = x t ∧ H t = (ρ * (1 - s)) ^ 2) ∧
      HasDerivWithinAt u ((ρ ^ 2 * (1 - s) / f (u s)) • Y (u s)) (Ico (1 - τ) 1) s := by
  have hYx : ContinuousOn (fun t => Y (x t)) (Ici 0) := fun t ht =>
    ContinuousAt.comp_continuousWithinAt (hY t ht) (hxc t ht)
  have hfx : ContinuousOn (fun t => f (x t)) (Ici 0) := fun t ht =>
    ContinuousAt.comp_continuousWithinAt (hf t ht) (hxc t ht)
  have hmax : Continuous fun t : ℝ => max t 0 := by fun_prop
  have ha : Continuous fun t => f (x (max t 0)) / H (max t 0) :=
    (hfx.div hHc fun t ht => (hpos t ht).ne').comp_continuous hmax
      fun t => mem_Ici.2 (le_max_right _ _)
  obtain ⟨m, hm0, hmono, hmlim, hm⟩ := exists_clock ha hc fun t => by
    have h1 : 0 ≤ max t 0 := le_max_right _ _
    rw [le_div_iff₀ (hpos _ h1)]
    exact hlow _ h1
  have hm1 : ∀ t, 0 ≤ t → 0 ≤ m t := fun t ht => hm0 ▸ hmono.monotone ht
  have hmc : Continuous m := continuous_iff_continuousAt.2 fun t => (hm t).continuousAt
  have hm' : ∀ t, 0 < t → HasDerivAt m (H (m t) / f (x (m t))) t := fun t ht => by
    have h1 := hm t
    rwa [max_eq_left (hm1 t ht.le), inv_div] at h1
  have hf0 : ∀ t, 0 ≤ t → 0 < f (x t) := fun t ht =>
    (mul_pos hc (hpos t ht)).trans_le (hlow t ht)
  -- the value of the function in the new time
  have hHm : ∀ σ, 0 ≤ σ → H (m σ) = (ρ * τ) ^ 2 * Real.exp (-(2 * σ)) := by
    let G : ℝ → ℝ := fun σ => H (m σ) * Real.exp (2 * σ)
    have hG : ∀ σ, 0 < σ → HasDerivAt G 0 σ := fun σ hσ => by
      have h1 : 0 < m σ := hm0 ▸ hmono hσ
      have h2 : HasDerivAt (fun σ => Real.exp (2 * σ)) (Real.exp (2 * σ) * 2) σ := by
        simpa using HasDerivAt.exp ((hasDerivAt_id σ).const_mul 2)
      refine (((hH _ h1).comp σ (hm' σ hσ)).mul h2).congr_deriv ?_
      have h3 := (hf0 _ h1.le).ne'
      simp only [Function.comp_apply]
      field_simp
      ring
    have hGc : ContinuousOn G (Ici 0) :=
      (hHc.comp hmc.continuousOn fun σ hσ => hm1 σ hσ).mul (by fun_prop)
    have hGd : DifferentiableOn ℝ G (interior (Ici 0)) := by
      rw [interior_Ici]
      exact fun σ hσ => (hG σ hσ).differentiableAt.differentiableWithinAt
    intro σ hσ
    have h1 := monotoneOn_of_deriv_nonneg (convex_Ici 0) hGc hGd (fun σ hσ => by
      rw [interior_Ici] at hσ
      exact (hG σ hσ).deriv.ge) (mem_Ici.2 le_rfl) (mem_Ici.2 hσ) hσ
    have h2 := antitoneOn_of_deriv_nonpos (convex_Ici 0) hGc hGd (fun σ hσ => by
      rw [interior_Ici] at hσ
      exact (hG σ hσ).deriv.le) (mem_Ici.2 le_rfl) (mem_Ici.2 hσ) hσ
    have h3 : H (m σ) * Real.exp (2 * σ) = (ρ * τ) ^ 2 := by
      have h4 := le_antisymm h2 h1
      simpa [G, hm0, h0] using h4
    rw [← h3, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  -- the new time
  let σ : ℝ → ℝ := fun s => Real.log τ - Real.log (1 - s)
  have hσ : ∀ s ∈ Ico (1 - τ) 1, 0 ≤ σ s := fun s hs =>
    sub_nonneg.2 (Real.log_le_log (sub_pos.2 hs.2) (by linarith [hs.1]))
  have hσc : ContinuousOn σ (Ico (1 - τ) 1) := fun s hs => by
    have h1 : ContinuousAt (fun s : ℝ => Real.log (1 - s)) s :=
      (Real.continuousAt_log (sub_pos.2 hs.2).ne').comp (f := fun s : ℝ => 1 - s) (by fun_prop)
    exact (continuousAt_const.sub h1).continuousWithinAt
  have hHσ : ∀ s ∈ Ico (1 - τ) 1, H (m (σ s)) = (ρ * (1 - s)) ^ 2 := fun s hs => by
    have h1 := sub_pos.2 hs.2
    rw [hHm _ (hσ s hs)]
    have h2 : Real.exp (-(2 * σ s)) = ((1 - s) / τ) ^ 2 := by
      have h3 : -(2 * σ s) = 2 * Real.log ((1 - s) / τ) := by
        rw [Real.log_div h1.ne' hτ.ne']
        ring
      rw [h3, two_mul, Real.exp_add, Real.exp_log (div_pos h1 hτ), sq]
    rw [h2]
    field_simp
  let u : ℝ → E := fun s => x (m (σ s))
  have huc : ContinuousOn u (Ico (1 - τ) 1) :=
    hxc.comp (hmc.comp_continuousOn hσc) fun s hs => hm1 _ (hσ s hs)
  let V : ℝ → E := fun s => (ρ ^ 2 * (1 - s) / f (u s)) • Y (u s)
  have hu : ∀ s ∈ Ioo (1 - τ) 1, HasDerivAt u (V s) s := fun s hs => by
    have h1 := sub_pos.2 hs.2
    have h2 : 0 < σ s := sub_pos.2 (Real.log_lt_log h1 (by linarith [hs.1]))
    have h3 : 0 < m (σ s) := hm0 ▸ hmono h2
    have h4 : HasDerivAt σ (1 - s)⁻¹ s := by
      have h5 := (((hasDerivAt_id s).const_sub 1).log h1.ne').const_sub (Real.log τ)
      exact h5.congr_deriv (by simp [neg_div])
    refine ((hx _ h3).scomp s ((hm' _ h2).comp s h4)).congr_deriv ?_
    simp only [V, u]
    rw [hHσ s (Ioo_subset_Ico_self hs)]
    congr 1
    field_simp
  refine ⟨u, ?_, ?_, fun s hs => ⟨⟨m (σ s), hm1 _ (hσ s hs), rfl, hHσ s hs⟩, ?_⟩⟩
  · simp [u, σ, hm0]
  · refine hk.comp (hmlim.comp ?_)
    have h1 : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun s hs =>
        mem_Ioi.2 (sub_pos.2 hs)⟩
      exact ((continuous_const.sub continuous_id).tendsto' 1 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun s : ℝ => -Real.log (1 - s)) (𝓝[<] 1) atTop :=
      tendsto_neg_atBot_atTop.comp ((Real.tendsto_log_nhdsNE_zero.mono_left
        (nhdsWithin_mono 0 fun s hs => (mem_Ioi.1 hs).ne')).comp h1)
    exact tendsto_atTop_add_const_left _ (Real.log τ) h2
  · have hYu : ContinuousOn (fun s => Y (u s)) (Ico (1 - τ) 1) :=
      hYx.comp (hmc.comp_continuousOn hσc) fun s hs => hm1 _ (hσ s hs)
    have hVc : ContinuousOn V (Ico (1 - τ) 1) :=
      ((by fun_prop : Continuous fun s : ℝ => ρ ^ 2 * (1 - s)).continuousOn.div
        (hfx.comp (hmc.comp_continuousOn hσc) fun s hs => hm1 _ (hσ s hs))
        fun s hs => (hf0 _ (hm1 _ (hσ s hs))).ne').smul hYu
    rcases hs.1.eq_or_lt with rfl | h1
    · have h2 : Ioo (1 - τ) 1 ∈ 𝓝[>] (1 - τ) := Ioo_mem_nhdsGT hs.2
      refine (hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo (1 - τ) 1)
        (fun s hs => (hu s hs).differentiableAt.differentiableWithinAt)
        ((huc _ hs).mono Ioo_subset_Ico_self) h2 ?_).mono Ico_subset_Ici_self
      have h3 : Tendsto V (𝓝[>] (1 - τ)) (𝓝 (V (1 - τ))) :=
        (hVc _ hs).tendsto.mono_left (nhdsWithin_le_of_mem (mem_of_superset h2 Ioo_subset_Ico_self))
      exact h3.congr' (by filter_upwards [h2] with s hs using (hu s hs).deriv.symm)
    · exact (hu s ⟨h1, hs.2⟩).hasDerivWithinAt

end FurtherProofs.SeidelSmith
