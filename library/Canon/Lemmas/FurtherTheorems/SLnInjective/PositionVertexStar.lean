/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.FoldStage
import Canon.Lemmas.Skein.SLnCut.VertexRays

/-!
# Curves leaving a point in general position

Framed curves which leave a point with velocities and framings near those of a configuration in
general position are embedded and meet only at the point.  Near the point they can be replaced by
straight lines with other velocities and another framing near the given ones, through such curves.

## Main definitions

* `FurtherTheorems.SLnInjective.IsStar`: curves near a configuration.
* `FurtherTheorems.SLnInjective.starCurve`, `starFraming`: the replaced curves and framings.

## Main results

* `FurtherTheorems.SLnInjective.IsStar.eq_or_eq_zero`: the curves meet only at the point.
* `FurtherTheorems.SLnInjective.IsStar.replace`: replacing the curves near the point.
-/

open scoped ContDiff Topology
open Set Filter Function

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein.SLnCut

variable {κ : Type*} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Y : Set κ} {q F F' G : X}
  {v v' w : κ → X} {η η' ρ : ℝ} {Γ Φ : κ → ℝ → X}

/-- All framings and velocities within `η` of `F` and `v` are in general position. -/
def IsGeneral (Y : Set κ) (F : X) (v : κ → X) (η : ℝ) : Prop :=
  ∀ F' v', ‖F' - F‖ ≤ η → (∀ i ∈ Y, ‖v' i - v i‖ ≤ η) → IsVertexConfig Y F' v'

/-- A configuration in general position is so with a margin. -/
theorem exists_isGeneral [Finite κ] (h : IsVertexConfig Y F v) : ∃ η > 0, IsGeneral Y F v η := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  obtain ⟨η, hη, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (isOpen_setOf_isVertexConfig.mem_nhds (show (F, v) ∈ {p : X × (κ → X) | _} from h))
  refine ⟨η, hη, fun F' v' hF hv => ?_⟩
  have hmem : (F', fun i => if i ∈ Y then v' i else v i) ∈ Metric.closedBall (F, v) η := by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_pi_le_iff hη.le]
    refine ⟨by rwa [dist_eq_norm], fun i => ?_⟩
    by_cases hi : i ∈ Y
    · simpa [hi, dist_eq_norm] using hv i hi
    · simpa [hi] using hη.le
  have h' : IsVertexConfig Y F' fun i => if i ∈ Y then v' i else v i := hball hmem
  exact h'.congr fun i hi => if_pos hi

/-- A configuration near one that is in general position with a margin is so, too. -/
theorem IsGeneral.of_near (h : IsGeneral Y F v (η + η')) (hF : ‖F' - F‖ ≤ η)
    (hv : ∀ i ∈ Y, ‖v' i - v i‖ ≤ η) : IsGeneral Y F' v' η' := fun F₁ v₁ hF₁ hv₁ =>
  h F₁ v₁ (by
    rw [← sub_add_sub_cancel F₁ F' F, add_comm η]
    exact (norm_add_le _ _).trans (add_le_add hF₁ hF)) fun i hi => by
    rw [← sub_add_sub_cancel (v₁ i) (v' i) (v i), add_comm η]
    exact (norm_add_le _ _).trans (add_le_add (hv₁ i hi) (hv i hi))

/-- The framed curves `Γ i`, `Φ i`, `i ∈ Y`, leave the point `q` at the time `0` with one framing,
and up to the time `ρ` their velocities and framings are within `η` of `v i` and `F`. -/
structure IsStar (Y : Set κ) (q F : X) (v : κ → X) (η ρ : ℝ) (Γ Φ : κ → ℝ → X) : Prop where
  /-- They are smooth. -/
  contDiffOn : ∀ i ∈ Y, ContDiffOn ℝ ∞ (Γ i) (Ico 0 ρ)
  /-- The framings are continuous. -/
  continuousOn : ∀ i ∈ Y, ContinuousOn (Φ i) (Ico 0 ρ)
  /-- They begin at the point. -/
  apply_zero : ∀ i ∈ Y, Γ i 0 = q
  /-- They have one framing there. -/
  framing_zero : ∀ i ∈ Y, ∀ j ∈ Y, Φ i 0 = Φ j 0
  /-- The velocities are near the given ones. -/
  velocity : ∀ i ∈ Y, ∀ s ∈ Ico 0 ρ, ‖derivWithin (Γ i) (Ico 0 ρ) s - v i‖ ≤ η
  /-- The framings are near the given one. -/
  framing : ∀ i ∈ Y, ∀ s ∈ Ico 0 ρ, ‖Φ i s - F‖ ≤ η

namespace IsStar

variable (h : IsStar Y q F v η ρ Γ Φ)
include h

/-- The curves have one-sided derivatives. -/
theorem hasDerivWithinAt {i : κ} (hi : i ∈ Y) {s : ℝ} (hs : s ∈ Ico 0 ρ) :
    HasDerivWithinAt (Γ i) (derivWithin (Γ i) (Ico 0 ρ) s) (Ico 0 ρ) s :=
  ((h.contDiffOn i hi).differentiableOn (by simp) s hs).hasDerivWithinAt

/-- The chords are near the given velocities. -/
theorem norm_sub_sub_smul_le {i : κ} (hi : i ∈ Y) {s s' : ℝ} (hs : s ∈ Ico 0 ρ)
    (hs' : s' ∈ Ico 0 ρ) : ‖Γ i s' - Γ i s - (s' - s) • v i‖ ≤ η * |s' - s| := by
  have hd : ∀ t ∈ Ico 0 ρ, HasDerivWithinAt (fun t => Γ i t - t • v i)
      (derivWithin (Γ i) (Ico 0 ρ) t - v i) (Ico 0 ρ) t := fun t ht =>
    (h.hasDerivWithinAt hi ht).sub (((hasDerivWithinAt_id t _).smul_const (v i)).congr_deriv
      (one_smul ℝ _))
  have := (convex_Ico 0 ρ).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun t ht => h.velocity i hi t ht) hs hs'
  rw [Real.norm_eq_abs] at this
  refine le_trans (le_of_eq ?_) this
  congr 1
  module

variable (hgen : IsGeneral Y F v η)
include hgen

/-- The curves leave the point in general position. -/
theorem isVertexConfig_zero {i : κ} (hi : i ∈ Y) (hρ : 0 < ρ) :
    IsVertexConfig Y (Φ i 0) fun j => derivWithin (Γ j) (Ico 0 ρ) 0 :=
  hgen _ _ (h.framing i hi 0 ⟨le_rfl, hρ⟩) fun j hj => h.velocity j hj 0 ⟨le_rfl, hρ⟩

variable (hη : 0 ≤ η)
include hη

/-- The framings are not along the velocities. -/
theorem linearIndependent {i : κ} (hi : i ∈ Y) {s : ℝ} (hs : s ∈ Ico 0 ρ) :
    LinearIndependent ℝ ![derivWithin (Γ i) (Ico 0 ρ) s, Φ i s] := by
  classical
  have h1 := (hgen (Φ i s) (update v i (derivWithin (Γ i) (Ico 0 ρ) s)) (h.framing i hi s hs)
    fun j hj => ?_) i hi
  · simpa using h1.1
  · rcases eq_or_ne j i with rfl | hne
    · simpa using h.velocity j hj s hs
    · simpa [hne] using hη

/-- A curve does not meet itself. -/
theorem injOn {i : κ} (hi : i ∈ Y) : InjOn (Γ i) (Ico 0 ρ) := by
  classical
  intro s hs s' hs' he
  by_contra hne
  have h1 := h.norm_sub_sub_smul_le hi hs hs'
  rw [he, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, mul_comm] at h1
  have h2 : ‖v i‖ ≤ η := le_of_mul_le_mul_right h1 (abs_pos.2 (sub_ne_zero.2 (Ne.symm hne)))
  refine (hgen F (update v i 0) (by simpa using hη) fun j hj => ?_).ne_zero hi (by simp)
  rcases eq_or_ne j i with rfl | hji
  · simpa using h2
  · simpa [hji] using hη

/-- **The curves meet only at the point.** -/
theorem eq_or_eq_zero {i j : κ} (hi : i ∈ Y) (hj : j ∈ Y) {s s' : ℝ} (hs : s ∈ Ico 0 ρ)
    (hs' : s' ∈ Ico 0 ρ) (he : Γ i s = Γ j s') : (i = j ∧ s = s') ∨ (s = 0 ∧ s' = 0) := by
  classical
  have h0 : (0 : ℝ) ∈ Ico 0 ρ := ⟨le_rfl, hs.1.trans_lt hs.2⟩
  rcases eq_or_ne i j with rfl | hij
  · exact .inl ⟨rfl, h.injOn hgen hη hi hs hs' he⟩
  refine .inr ?_
  rcases hs.1.eq_or_lt with rfl | hs0
  · rw [h.apply_zero i hi, ← h.apply_zero j hj] at he
    exact ⟨rfl, (h.injOn hgen hη hj h0 hs' he).symm⟩
  rcases hs'.1.eq_or_lt with rfl | hs0'
  · rw [h.apply_zero j hj, ← h.apply_zero i hi] at he
    exact ⟨h.injOn hgen hη hi hs h0 he, rfl⟩
  exfalso
  have hchord : ∀ k ∈ Y, ∀ t ∈ Ico 0 ρ, 0 < t → ‖t⁻¹ • (Γ k t - q) - v k‖ ≤ η := by
    intro k hk t ht ht0
    have h1 := h.norm_sub_sub_smul_le hk h0 ht
    rw [h.apply_zero k hk, sub_zero, abs_of_pos ht0] at h1
    rw [show t⁻¹ • (Γ k t - q) - v k = t⁻¹ • (Γ k t - q - t • v k) by
      rw [smul_sub t⁻¹ (Γ k t - q), inv_smul_smul₀ ht0.ne'], norm_smul, norm_inv,
      Real.norm_eq_abs, abs_of_pos ht0, inv_mul_le_iff₀ ht0, mul_comm]
    exact h1
  refine (hgen F (update (update v j (s'⁻¹ • (Γ j s' - q))) i (s⁻¹ • (Γ i s - q)))
    (by simpa using hη) fun k hk => ?_).ne_smul_add hj hi hij (a := s' / s) (r := 0)
    (div_pos hs0' hs0) ?_
  · rcases eq_or_ne k i with rfl | hki
    · simpa using hchord k hk s hs hs0
    rcases eq_or_ne k j with rfl | hkj
    · simpa [hki] using hchord k hk s' hs' hs0'
    · simpa [hki, hkj] using hη
  · rw [update_self, update_of_ne hij.symm, update_self, he, smul_smul, zero_smul, add_zero,
      div_mul_eq_mul_div, mul_inv_cancel₀ hs0'.ne', one_div]

end IsStar

/-- The curves `Γ`, at the times before `r / 2` replaced by a point between them and the straight
lines from `q` with the velocities `w`. -/
def starCurve (q : X) (w : κ → X) (r τ : ℝ) (Γ : κ → ℝ → X) (i : κ) (s : ℝ) : X :=
  Γ i s + (τ * foldBump r s) • (q + s • w i - Γ i s)

/-- The framings `Φ`, at the times before `r / 2` replaced by a point between them and `G`. -/
def starFraming (G : X) (r τ : ℝ) (Φ : κ → ℝ → X) (i : κ) (s : ℝ) : X :=
  Φ i s + (τ * foldBump r s) • (G - Φ i s)

/-- Near the point the replaced curves are straight lines with constant framing. -/
theorem starCurve_one_eq {r s : ℝ} (hr : 0 < r) (hs : |s| ≤ r / 2) (i : κ) :
    starCurve q w r 1 Γ i s = q + s • w i ∧ starFraming G r 1 Φ i s = G := by
  simp [starCurve, starFraming, foldBump_eq_one hr hs]

/-- From `3 / 4 * r` on nothing is replaced. -/
theorem starCurve_eq_of_le {r s τ : ℝ} (hr : 0 < r) (hs : r ≤ |s|) (i : κ) :
    starCurve q w r τ Γ i s = Γ i s ∧ starFraming G r τ Φ i s = Φ i s := by
  simp [starCurve, starFraming, foldBump_eq_zero hr hs]

/-- **Replacing the curves near the point.**  The replaced curves have velocities and framings
near those of the curves, with a bound that does not depend on how near the point they are
replaced. -/
theorem IsStar.replace {ε δ C r τ : ℝ} (h : IsStar Y q F v ε ρ Γ Φ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hw : ∀ i ∈ Y, ‖w i - v i‖ ≤ δ) (hG : ‖G - F‖ ≤ δ) (hr : 0 < r)
    (hC : ∀ s, |deriv (foldBump r) s| * r ≤ C) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsStar Y q F v ((1 + C) * (ε + δ)) ρ (starCurve q w r τ Γ) (starFraming G r τ Φ) := by
  have hC0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ |deriv (foldBump r) 0| * r).trans (hC 0)
  have hweight : ∀ s, τ * foldBump r s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨mul_nonneg hτ.1 (foldBump_mem r s).1, mul_le_one₀ hτ.2 (foldBump_mem r s).1
      (foldBump_mem r s).2⟩
  have hsum : ε + δ ≤ (1 + C) * (ε + δ) := by nlinarith
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi j hj => ?_, fun i hi s hs => ?_,
    fun i hi s hs => ?_⟩
  · exact (h.contDiffOn i hi).add ((contDiff_const.mul (contDiff_foldBump r)).contDiffOn.smul
      ((contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn.sub (h.contDiffOn i hi)))
  · exact (h.continuousOn i hi).add
      ((continuous_const.mul (contDiff_foldBump r).continuous).continuousOn.smul
        (continuousOn_const.sub (h.continuousOn i hi)))
  · simp [starCurve, h.apply_zero i hi]
  · simp only [starFraming, h.framing_zero i hi j hj]
  · have hD : HasDerivWithinAt (starCurve q w r τ Γ i) (derivWithin (Γ i) (Ico 0 ρ) s +
        ((τ * foldBump r s) • (w i - derivWithin (Γ i) (Ico 0 ρ) s) +
          (τ * deriv (foldBump r) s) • (q + s • w i - Γ i s))) (Ico 0 ρ) s :=
      (h.hasDerivWithinAt hi hs).add
        ((((contDiff_foldBump r).differentiable (by simp) s).hasDerivAt.const_mul
          τ).hasDerivWithinAt.smul ((((hasDerivWithinAt_id s _).smul_const (w i)).const_add q
            |>.congr_deriv (one_smul ℝ _)).sub (h.hasDerivWithinAt hi hs)))
    rw [hD.derivWithin (uniqueDiffOn_Ico 0 ρ s hs)]
    have herr : ‖(τ * deriv (foldBump r) s) • (q + s • w i - Γ i s)‖ ≤ C * (ε + δ) := by
      rcases le_or_gt s r with hsr | hsr
      · have h0 : (0 : ℝ) ∈ Ico 0 ρ := ⟨le_rfl, hs.1.trans_lt hs.2⟩
        have h1 := h.norm_sub_sub_smul_le hi h0 hs
        rw [h.apply_zero i hi, sub_zero, abs_of_nonneg hs.1] at h1
        have h2 : ‖q + s • w i - Γ i s‖ ≤ (ε + δ) * s := by
          rw [show q + s • w i - Γ i s = s • (w i - v i) - (Γ i s - q - s • v i) by module]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
          nlinarith [mul_le_mul_of_nonneg_left (hw i hi) hs.1]
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hτ.1]
        calc τ * |deriv (foldBump r) s| * ‖q + s • w i - Γ i s‖
            ≤ 1 * |deriv (foldBump r) s| * ((ε + δ) * r) := by
              gcongr
              · exact hτ.2
              · exact h2.trans (mul_le_mul_of_nonneg_left hsr (by positivity))
          _ = |deriv (foldBump r) s| * r * (ε + δ) := by ring
          _ ≤ C * (ε + δ) := mul_le_mul_of_nonneg_right (hC s) (by positivity)
      · have hz : foldBump r =ᶠ[𝓝 s] fun _ => 0 := by
          filter_upwards [eventually_gt_nhds hsr] with x hx
          exact foldBump_eq_zero hr (hx.le.trans (le_abs_self x))
        rw [hz.deriv_eq, deriv_const, mul_zero, zero_smul, norm_zero]
        positivity
    have hb := hweight s
    set β := τ * foldBump r s
    calc _ = ‖(1 - β) • (derivWithin (Γ i) (Ico 0 ρ) s - v i) + β • (w i - v i) +
          (τ * deriv (foldBump r) s) • (q + s • w i - Γ i s)‖ := by
          congr 1; module
      _ ≤ ‖derivWithin (Γ i) (Ico 0 ρ) s - v i‖ + ‖w i - v i‖ +
          ‖(τ * deriv (foldBump r) s) • (q + s • w i - Γ i s)‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_))
            le_rfl) <;> rw [norm_smul, Real.norm_eq_abs]
          · rw [abs_of_nonneg (sub_nonneg.2 hb.2)]
            exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hb.1])
          · rw [abs_of_nonneg hb.1]
            exact mul_le_of_le_one_left (norm_nonneg _) hb.2
      _ ≤ (1 + C) * (ε + δ) := by
          linarith [h.velocity i hi s hs, hw i hi]
  · have hb := hweight s
    simp only [starFraming]
    set β := τ * foldBump r s
    rw [show Φ i s + β • (G - Φ i s) - F = (1 - β) • (Φ i s - F) + β • (G - F) by module]
    refine (norm_add_le _ _).trans (le_trans (add_le_add ?_ ?_) hsum) <;>
      rw [norm_smul, Real.norm_eq_abs]
    · rw [abs_of_nonneg (sub_nonneg.2 hb.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hb.1])).trans (h.framing i hi s hs)
    · rw [abs_of_nonneg hb.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb.2).trans hG

end FurtherTheorems.SLnInjective
