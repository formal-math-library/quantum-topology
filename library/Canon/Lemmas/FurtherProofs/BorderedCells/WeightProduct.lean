/-
Products of weights on the disc.
-/
import Canon.Lemmas.FurtherProofs.BorderedCells.Comparison

/-!
# Products of weights

The product of two weights for the same structures of the disc is a weight when near every point of
the closed disc one of the two is constant.

## Main results

* `FurtherProofs.BorderedCells.IsWeight.mul`: the product.
-/

open Set MeasureTheory Filter Metric
open scoped Topology

noncomputable section

namespace FurtherProofs.BorderedCells

variable {κ : ℝ → ℂ → ℂ →L[ℝ] ℂ} {S S₁ S₂ : Set ℂ} {w w₁ w₂ : ℂ → ℝ}

/-- The constant weight. -/
theorem isWeight_one : IsWeight κ ∅ fun _ => 1 where
  contDiffOn := contDiffOn_const
  mem_Ioc z _ := ⟨one_pos, le_rfl⟩
  contDiffOn_comp := by simpa using contDiffOn_const
  curl_nonneg r _ z _ := by simp
  tendsto_zero c hc := hc.elim
  exists_le c _ _ := ⟨1, one_pos, Eventually.of_forall fun _ => le_rfl⟩
  integrableOn := by simp

/-- **The product** of two weights of which one is one near every point of the disc. -/
theorem IsWeight.mul (h₁ : IsWeight κ S₁ w₁) (h₂ : IsWeight κ S₂ w₂)
    (h : ∀ z ∈ ball (0 : ℂ) 1, w₁ =ᶠ[𝓝 z] (fun _ => 1) ∨ w₂ =ᶠ[𝓝 z] fun _ => 1) :
    IsWeight κ (S₁ ∪ S₂) fun z => w₁ z * w₂ z := by
  have hcase : ∀ z ∈ ball (0 : ℂ) 1, (fun z => w₁ z * w₂ z) =ᶠ[𝓝 z] w₂ ∨
      (fun z => w₁ z * w₂ z) =ᶠ[𝓝 z] w₁ := fun z hz => (h z hz).imp
    (fun h => h.mono fun y hy => by simp [hy]) fun h => h.mono fun y hy => by simp [hy]
  have hsq : ∀ {f g : ℂ → ℝ} {z : ℂ}, f =ᶠ[𝓝 z] g →
      fderiv ℝ (fun y => f y ^ 2) =ᶠ[𝓝 z] fderiv ℝ fun y => g y ^ 2 := fun hfg =>
    (hfg.pow_const 2).fderiv
  refine ⟨h₁.contDiffOn.mul h₂.contDiffOn, fun z hz => ?_, ?_, fun r hr z hz => ?_, fun c hc => ?_,
    fun c hc hcS => ?_, ?_⟩
  · obtain ⟨h1, h1'⟩ := h₁.mem_Ioc z hz
    obtain ⟨h2, h2'⟩ := h₂.mem_Ioc z hz
    exact ⟨mul_pos h1 h2, mul_le_one₀ h1' h2.le h2'⟩
  · rintro ⟨r, z⟩ ⟨hr, hz⟩
    have key : ∀ {v : ℂ → ℝ}, (fun z => w₁ z * w₂ z) =ᶠ[𝓝 z] v → ContDiffWithinAt ℝ 1
        (fun q : ℝ × ℂ => (fderiv ℝ (fun y => v y ^ 2) q.2).comp (κ q.1 q.2))
          (Ioo (0 : ℝ) 1 ×ˢ ball 0 1) (r, z) → ContDiffWithinAt ℝ 1
        (fun q : ℝ × ℂ => (fderiv ℝ (fun y => (w₁ y * w₂ y) ^ 2) q.2).comp (κ q.1 q.2))
          (Ioo (0 : ℝ) 1 ×ˢ ball 0 1) (r, z) := fun hv hc => by
      have hq : Tendsto (fun q : ℝ × ℂ => q.2) (𝓝[Ioo (0 : ℝ) 1 ×ˢ ball 0 1] (r, z)) (𝓝 z) :=
        continuousWithinAt_snd
      refine hc.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hq.eventually (hsq hv)] with q hq
        rw [hq]
      · rw [(hsq hv).self_of_nhds]
    rcases hcase z hz with hv | hv
    exacts [key hv (h₂.contDiffOn_comp _ ⟨hr, hz⟩), key hv (h₁.contDiffOn_comp _ ⟨hr, hz⟩)]
  · have key : ∀ {v : ℂ → ℝ}, (fun z => w₁ z * w₂ z) =ᶠ[𝓝 z] v →
        fderiv ℝ (fun y => (fderiv ℝ (fun y => (w₁ y * w₂ y) ^ 2) y).comp (κ r y)) z =
          fderiv ℝ (fun y => (fderiv ℝ (fun y => v y ^ 2) y).comp (κ r y)) z := fun hv =>
      Filter.EventuallyEq.fderiv_eq ((hsq hv).mono fun y hy => by simp only [hy])
    rcases hcase z hz with hv | hv <;> rw [key hv]
    exacts [h₂.curl_nonneg r hr z hz, h₁.curl_nonneg r hr z hz]
  · have key : ∀ {v v' : ℂ → ℝ}, (∀ z ∈ ball (0 : ℂ) 1, v z ∈ Ioc (0 : ℝ) 1) →
        Tendsto v' (𝓝[ball 0 1] c) (𝓝 0) → (∀ z ∈ ball (0 : ℂ) 1, v' z ∈ Ioc (0 : ℝ) 1) →
          Tendsto (fun z => v z * v' z) (𝓝[ball 0 1] c) (𝓝 0) := fun hv hl hv' => by
      refine squeeze_zero' ?_ ?_ hl
      · filter_upwards [self_mem_nhdsWithin] with z hz
          using mul_nonneg (hv z hz).1.le (hv' z hz).1.le
      · filter_upwards [self_mem_nhdsWithin] with z hz
          using mul_le_of_le_one_left (hv' z hz).1.le (hv z hz).2
    rcases hc with hc | hc
    · simpa only [mul_comm] using key h₂.mem_Ioc (h₁.tendsto_zero c hc) h₁.mem_Ioc
    · exact key h₁.mem_Ioc (h₂.tendsto_zero c hc) h₂.mem_Ioc
  · obtain ⟨m, hm, h1⟩ := h₁.exists_le c hc fun h => hcS (.inl h)
    obtain ⟨m', hm', h2⟩ := h₂.exists_le c hc fun h => hcS (.inr h)
    refine ⟨m * m', mul_pos hm hm', ?_⟩
    filter_upwards [h1, h2] with z hz hz' using mul_le_mul hz hz' hm'.le (hm.le.trans hz)
  · have hB := isOpen_ball (x := (0 : ℂ)) (ε := 1)
    have hm : ContDiffOn ℝ 2 (fun z => w₁ z * w₂ z) (ball 0 1) := h₁.contDiffOn.mul h₂.contDiffOn
    refine (h₁.integrableOn.add h₂.integrableOn).mono' (ContinuousOn.aestronglyMeasurable
      (((hm.continuousOn_fderiv_of_isOpen hB (by norm_num)).norm.pow 2).div hm.continuousOn
        fun z hz => (mul_pos (h₁.mem_Ioc z hz).1 (h₂.mem_Ioc z hz).1).ne') measurableSet_ball)
      ((ae_restrict_mem measurableSet_ball).mono fun z hz => ?_)
    have h1 := (h₁.mem_Ioc z hz).1
    have h2 := (h₂.mem_Ioc z hz).1
    have e1 : 0 ≤ ‖fderiv ℝ w₁ z‖ ^ 2 / w₁ z := by positivity
    have e2 : 0 ≤ ‖fderiv ℝ w₂ z‖ ^ 2 / w₂ z := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (mul_pos h1 h2).le)]
    rcases hcase z hz with hv | hv <;>
      rw [hv.fderiv_eq, show w₁ z * w₂ z = _ from hv.self_of_nhds]
    · exact le_add_of_nonneg_left e1
    · exact le_add_of_nonneg_right e2

end FurtherProofs.BorderedCells
