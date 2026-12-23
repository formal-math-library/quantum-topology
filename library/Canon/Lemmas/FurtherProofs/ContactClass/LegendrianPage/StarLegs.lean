/-
Legs at the centre of a star on a surface.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.LoopSystem

/-!
# Legs at the centre of a star

A curve that ends in the centre of a chart along a ray is this ray near the centre.  So the loops of
a system are a star of rays near their common point.

## Main results

* `FurtherProofs.ContactClass.eventually_mem_leg_iff`: one curve.
* `FurtherProofs.ContactClass.IsLoopSystem.eventually_mem_iff`: the loops.
-/

open Set Function Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.ContactClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {χ : ℂ → X}

/-- A curve that comes to the centre of a chart in the end only, along a ray, is this ray near the
centre. -/
theorem eventually_mem_leg_iff [T2Space X] (hχ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ χ 0)
    {l : ℝ → X} {ℓ v : ℝ} {b : ℂ} (hℓ : 0 < ℓ) (hv : 0 < v) (hb : ‖b‖ = 1)
    (hl : ContinuousOn l (Icc 0 ℓ)) (hw : ∀ s ∈ Ico 0 ℓ, l s ≠ χ 0)
    (hend : ∀ᶠ s in 𝓝 (0 : ℝ), l (ℓ - s) = χ ((v * s : ℝ) * b)) :
    ∀ᶠ z in 𝓝 (0 : ℂ), χ z ∈ l '' Icc 0 ℓ ↔ ∃ t : ℝ, 0 ≤ t ∧ z = t * b := by
  obtain ⟨Φ, hΦ, hχΦ⟩ := hχ
  have hline : Tendsto (fun s : ℝ => ((v * s : ℝ) : ℂ) * b) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨ε, hε, hεl⟩ := Metric.eventually_nhds_iff_ball.1
    ((hend.and (hline.eventually_mem (Φ.open_source.mem_nhds hΦ))).and (gt_mem_nhds hℓ))
  have hK : IsClosed (l '' Icc 0 (ℓ - ε)) :=
    (isCompact_Icc.image_of_continuousOn (hl.mono (Icc_subset_Icc_right (by linarith)))).isClosed
  have hc : ContinuousAt χ 0 := (Φ.contMDiffOn_toFun.contMDiffAt
    (Φ.open_source.mem_nhds hΦ)).continuousAt.congr (hχΦ.eventuallyEq_of_mem
      (Φ.open_source.mem_nhds hΦ)).symm
  filter_upwards [hc.eventually_mem (hK.isOpen_compl.mem_nhds (by
    rintro ⟨s, hs, he⟩
    exact hw s ⟨hs.1, by linarith [hs.2]⟩ he)), Φ.open_source.mem_nhds hΦ,
    ball_mem_nhds (0 : ℂ) (mul_pos hv hε)] with z hz hzΦ hzε
  constructor
  · rintro ⟨s, hs, he⟩
    have h1 : ℓ - s < ε := by
      by_contra! h1
      exact hz ⟨s, ⟨hs.1, by linarith⟩, he⟩
    have h2 := hεl (ℓ - s) (by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg (by linarith [hs.2])]
      exact h1)
    rw [sub_sub_cancel, he, hχΦ hzΦ, hχΦ h2.1.2] at h2
    exact ⟨v * (ℓ - s), by nlinarith [hs.2], Φ.injOn hzΦ h2.1.2 h2.1.1⟩
  · rintro ⟨t, ht, rfl⟩
    rw [mem_ball_zero_iff, norm_mul, hb, mul_one, Complex.norm_real, Real.norm_of_nonneg ht] at hzε
    have h1 : t / v < ε := (div_lt_iff₀' hv).2 hzε
    have h2 : 0 ≤ t / v := by positivity
    have h3 := hεl (t / v) (by rwa [mem_ball_zero_iff, Real.norm_of_nonneg h2])
    refine ⟨ℓ - t / v, ⟨by linarith [h3.2], by linarith⟩, ?_⟩
    rw [h3.1.1, mul_div_cancel₀ _ hv.ne']

/-- Near their common point the loops of a system are a star of rays. -/
theorem IsLoopSystem.eventually_mem_iff [T2Space X] {κ : Type*} [Finite κ] {w : X} {g : κ → ℝ → X}
    {a : κ × Bool → ℂ} {S : κ → ℝ × ℝ → X} (h : IsLoopSystem (E := E) g w χ a S) (hw : χ 0 = w) :
    ∀ᶠ z in 𝓝 (0 : ℂ), χ z ∈ ⋃ i, g i '' Icc 0 1 ↔ ∃ b ∈ range a, ∃ t : ℝ, 0 ≤ t ∧ z = t * b := by
  have h1 := fun i => eventually_mem_leg_iff h.isLocalDiffeomorphAt_star (v := 1) (ℓ := 1 / 2)
    (b := a (i, false)) (l := fun s => g i (1 / 2 - s)) (by norm_num) one_pos (h.norm_ray _)
    ((h.contMDiff i).continuous.comp (by fun_prop)).continuousOn (fun s hs => by
      rw [hw]
      exact h.apply_ne ⟨by linarith [hs.2], by linarith [hs.1]⟩) (by
      filter_upwards [h.apply_ray i] with u hu
      rw [sub_sub_cancel, hu.1, one_mul])
  have h2 := fun i => eventually_mem_leg_iff h.isLocalDiffeomorphAt_star (v := 1) (ℓ := 1 / 2)
    (b := a (i, true)) (l := fun s => g i (1 / 2 + s)) (by norm_num) one_pos (h.norm_ray _)
    ((h.contMDiff i).continuous.comp (by fun_prop)).continuousOn (fun s hs => by
      rw [hw]
      exact h.apply_ne ⟨by linarith [hs.1], by linarith [hs.2]⟩) (by
      filter_upwards [h.apply_ray i] with u hu
      rw [← add_sub_assoc, add_halves, hu.2, one_mul])
  filter_upwards [eventually_all.2 h1, eventually_all.2 h2] with z h1 h2
  constructor
  · intro hz
    obtain ⟨i, u, hu, he⟩ := mem_iUnion.1 hz
    rcases le_total u (1 / 2) with h3 | h3
    · exact ⟨_, mem_range_self (i, false), (h1 i).1 ⟨1 / 2 - u, ⟨by linarith, by linarith [hu.1]⟩,
        (congrArg (g i) (sub_sub_cancel _ _)).trans he⟩⟩
    · exact ⟨_, mem_range_self (i, true), (h2 i).1 ⟨u - 1 / 2, ⟨by linarith, by linarith [hu.2]⟩,
        (congrArg (g i) (add_sub_cancel _ _)).trans he⟩⟩
  · rintro ⟨_, ⟨⟨i, b⟩, rfl⟩, ht⟩
    cases b
    · obtain ⟨s, hs, he⟩ := (h1 i).2 ht
      exact mem_iUnion.2 ⟨i, 1 / 2 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, he⟩
    · obtain ⟨s, hs, he⟩ := (h2 i).2 ht
      exact mem_iUnion.2 ⟨i, 1 / 2 + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, he⟩

end FurtherProofs.ContactClass
