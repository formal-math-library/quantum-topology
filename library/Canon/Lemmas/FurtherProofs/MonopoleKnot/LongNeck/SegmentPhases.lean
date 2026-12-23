/-
Longer and longer segments of trajectories near one monopole.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.BoundedGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Segment

/-!
# Long segments near a monopole

Trajectories on longer and longer segments are near one monopole away from the ends of the segments.
After gauge transformations near one, which do not depend on the time, the distance decays
exponentially away from both ends, with bounds which do not depend on the trajectory.

## Main result

* `FurtherProofs.MonopoleKnot.IsMonopole.exists_phase_segment`: the gauge transformations.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer SmoothConvergence
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hM : IsMorse he u q univ) {x : MonopoleFloer.Field Y} (hx : IsMonopole he u q x) {t₀ : ℝ}
  {ℓ : ℕ → ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y}
  (hz : ∀ n, IsFlowOn he u (fun _ => q) (Icc t₀ (ℓ n - t₀)) (z n))
  (hzx : ∀ k, ∀ ε > 0, ∃ R, ∀ᶠ n in atTop, ∀ t ∈ Icc R (ℓ n - R), fieldNorm e k (z n t - x) ≤ ε)
include hu hu0 hq hM hx hz hzx

/-- The velocity decays away from the ends of the segments. -/
private theorem exists_velocity_segment_le : ∃ δ > 0, ∀ k, ∃ C R : ℝ, ∀ᶠ n in atTop,
    ∀ t ∈ Icc R (ℓ n - R), pathNormNat e k (fun s => timeDeriv 1 (z n) (t + s)) ≤
      C * (Real.exp (-δ * t) + Real.exp (-δ * (ℓ n - t))) := by
  have hg := isSmoothMap_gradient (contMDiff_direction he u hu hu0) hq.smooth
  obtain ⟨δ, hδ, h1⟩ := hM.exists_pathNormNat_velocity_le hu hu0 hq
  refine ⟨δ, hδ, fun k => ?_⟩
  obtain ⟨η, hη, C, hC⟩ := h1 k (1 + fieldNorm e k x)
  obtain ⟨ε, hε, B, hB, hgrad⟩ := exists_fieldNorm_gradient_near hu hu0 hq le_rfl hx.smooth
  have hη5 : 0 < √(η / 5) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨R₁, h2⟩ := hzx 3 (min ε (√(η / 5) / (B + 1))) (by positivity)
  obtain ⟨R₂, h3⟩ := hzx k 1 one_pos
  set R := max (max R₁ R₂) t₀ + 3
  have hR₁ : R₁ + 3 ≤ R := add_le_add_left ((le_max_left _ _).trans (le_max_left _ _)) 3
  have hR₂ : R₂ + 3 ≤ R := add_le_add_left ((le_max_right _ _).trans (le_max_left _ _)) 3
  have hR₃ : t₀ + 3 ≤ R := add_le_add_left (le_max_right _ _) 3
  refine ⟨|C| * √η * Real.exp (δ * R), R, ?_⟩
  filter_upwards [h2, h3] with n h2 h3 t ht
  have hs := isSmoothField_slice (hz n).1
  have h4 (t : ℝ) (ht : t ∈ Icc R (ℓ n - R)) : localEnergy e (z n) t ≤ η := by
    have h5 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t - 2) (b := t + 3)
      (f := fun s => fieldNorm e 0 (timeDeriv 1 (z n) s) ^ 2) (C := η / 5) fun s hs' => by
        rw [uIoc_of_le (by linarith)] at hs'
        have h6 := h2 s ⟨by linarith [ht.1, hs'.1], by linarith [ht.2, hs'.2]⟩
        have h7 := hgrad _ (hs s) ((fieldNorm_mono (by norm_num) _).trans
          (h6.trans (min_le_left _ _)))
        rw [hx.gradient_eq_zero, sub_zero] at h7
        have h8 : fieldNorm e 0 (timeDeriv 1 (z n) s) ≤ √(η / 5) := by
          rw [(hz n).2 s ⟨by linarith [ht.1, hs'.1], by linarith [ht.2, hs'.2]⟩, ← neg_one_smul ℝ,
            fieldNorm_smul he 0 (isSmoothField_apply hg (hs _)), abs_neg, abs_one, one_mul]
          refine (fieldNorm_mono (Nat.zero_le _) _).trans (h7.trans ((mul_le_mul_of_nonneg_left
            (h6.trans (min_le_right _ _)) hB).trans ?_))
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) h8 2).trans_eq (Real.sq_sqrt (by positivity))
    refine (le_abs_self _).trans (h5.trans_eq ?_)
    rw [add_sub_sub_cancel, abs_of_pos (by norm_num)]
    ring
  have hR : R ∈ Icc R (ℓ n - R) := ⟨le_rfl, ht.1.trans ht.2⟩
  refine (hC (z n) R (ℓ n - R) ((hz n).mono (Icc_subset_Icc (by linarith) (by linarith))).isFlowIn
    h4 ⟨R, hR, ?_⟩ t ht).trans ?_
  · have h5 := fieldNorm_add_le he k (x := z n R - x) ⟨(hs R).1.sub hx.smooth.1,
      (hs R).2.sub hx.smooth.2⟩ hx.smooth
    rw [sub_add_cancel] at h5
    exact h5.trans (add_le_add_left (h3 R ⟨by linarith, by linarith [hR.2]⟩) _)
  · have h5 := Real.sqrt_le_sqrt (h4 R hR)
    have h6 := Real.sqrt_le_sqrt (h4 (ℓ n - R) ⟨hR.2, le_rfl⟩)
    have h7 (r : ℝ) : Real.exp (-δ * (r - R)) = Real.exp (δ * R) * Real.exp (-δ * r) := by
      rw [← Real.exp_add]
      ring_nf
    have h8 : ℓ n - R - t = ℓ n - t - R := by ring
    rw [h8, h7, h7]
    calc _ ≤ |C| * (√η * (Real.exp (δ * R) * Real.exp (-δ * t)) +
          √η * (Real.exp (δ * R) * Real.exp (-δ * (ℓ n - t)))) := by
          refine mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C)
          gcongr
      _ = _ := by ring

/-- The gauge transformations for trajectories. -/
private theorem exists_phase_of_isFlowOn (hℓ : Tendsto ℓ atTop atTop) :
    ∃ f : ℕ → Y → ℝ, (∀ n, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (f n)) ∧
      (∀ p, TendstoNearM (𝓡 3) atTop f (fun _ => 0) p) ∧ ∃ δ > 0, ∀ k, ∃ C R : ℝ, ∀ᶠ n in atTop,
        ∀ t ∈ Icc R (ℓ n - R), pathNormNat e k (fun s => gaugeField he u
          (fun p => Complex.exp (f n p * Complex.I)) (z n (t + s)) - x) ≤
            C * (Real.exp (-δ * t) + Real.exp (-δ * (ℓ n - t))) := by
  have hn₀ := contMDiff_direction he u hu hu0
  have hs (n : ℕ) := isSmoothField_slice (hz n).1
  obtain ⟨δ, hδ, h1⟩ := exists_velocity_segment_le hu hu0 hq hM hx hz hzx
  have hmid (R : ℝ) : ∀ᶠ n in atTop, ℓ n / 2 ∈ Icc R (ℓ n - R) := by
    filter_upwards [hℓ.eventually_ge_atTop (2 * R)] with n hn
    constructor <;> linarith
  -- the velocity at single times
  have h2 (k : ℕ) : ∃ C R : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc R (ℓ n - R),
      fieldNorm e k (timeDeriv 1 (z n) t) ≤
        C * (Real.exp (-δ * t) + Real.exp (-δ * (ℓ n - t))) := by
    obtain ⟨A, hA, h2⟩ := exists_fieldNorm_le_pathNormNat he k
    obtain ⟨C, R, h3⟩ := h1 (k + 1)
    refine ⟨A * |C|, R, by positivity, h3.mono fun n h3 t ht => ?_⟩
    have h4 := h2 (fun s => timeDeriv 1 (z n) (t + s)) (isSmoothFamily_comp
      (MonopoleFloer.isSmoothFamily_timeDeriv (hz n).1 1) (contDiff_const.add contDiff_id)) 0
        (by simp)
    rw [add_zero] at h4
    rw [mul_assoc]
    exact h4.trans (mul_le_mul_of_nonneg_left ((h3 t ht).trans (mul_le_mul_of_nonneg_right
      (le_abs_self C) (by positivity))) hA)
  -- the gauge transformations fit at the middle of the segments
  obtain ⟨f, hf, hf0, hfx⟩ := (hM.isMorseAt x (mem_univ x)
    hx.toIsStationary).exists_gaugeField_sub_le_of_tendsto hu hu0 hq
    hx.spinor_ne_zero (y := fun n => z n (ℓ n / 2)) (fun n => hs n _)
    (fun k => tendsto_fieldNorm_zero fun ε hε => by
      obtain ⟨R, hR⟩ := hzx k ε hε
      exact (hR.and (hmid R)).mono fun n hn => hn.1 _ hn.2)
    (ρ := fun n => Real.exp (-(δ / 4) * ℓ n)) fun k C => by
      obtain ⟨B, R, hB, h3⟩ := h2 k
      have h4 : Tendsto (fun n => |C| * (B * 2) * Real.exp (-(δ / 4) * ℓ n)) atTop
          (𝓝 (|C| * (B * 2) * 0)) :=
        (Real.tendsto_exp_atBot.comp (hℓ.const_mul_atTop_of_neg (by linarith))).const_mul _
      rw [mul_zero] at h4
      filter_upwards [h3, hmid R, hmid t₀, h4.eventually_le_const one_pos] with n h3 hn hn' h4
      have h5 := h3 _ hn
      have h6 : Real.exp (-δ * (ℓ n / 2)) + Real.exp (-δ * (ℓ n - ℓ n / 2)) =
          2 * (Real.exp (-(δ / 4) * ℓ n) * Real.exp (-(δ / 4) * ℓ n)) := by
        rw [← Real.exp_add, two_mul]
        ring_nf
      rw [h6, (hz n).2 _ hn', ← neg_one_smul ℝ, fieldNorm_smul he k (isSmoothField_apply
        (isSmoothMap_gradient hn₀ hq.smooth) (hs n _)), abs_neg, abs_one, one_mul] at h5
      calc _ ≤ |C| * (B * (2 * (Real.exp (-(δ / 4) * ℓ n) * Real.exp (-(δ / 4) * ℓ n)))) :=
            mul_le_mul (le_abs_self C) h5 (Real.sqrt_nonneg _) (abs_nonneg C)
        _ = |C| * (B * 2) * Real.exp (-(δ / 4) * ℓ n) * Real.exp (-(δ / 4) * ℓ n) := by ring
        _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le h4
  set g : ℕ → Y → ℂ := fun n p => Complex.exp (f n p * Complex.I)
  have hg (n : ℕ) : g n ∈ gaugeGroup Y := by
    simpa only [one_mul] using exp_mem_gaugeGroup (hf n) 1
  refine ⟨f, hf, hf0, δ / 2, half_pos hδ, fun k => ?_⟩
  obtain ⟨A, hA, h3⟩ := exists_fieldNorm_le_pathNormNat he (k + 1)
  obtain ⟨D, hD⟩ := exists_pathNormNat_turnField_le (he := he) hu hu0 (k + 2)
    (fieldNorm e (k + 2) x + 1)
  obtain ⟨C, R, h4⟩ := h1 (k + 2)
  obtain ⟨R₁, h5⟩ := hzx (k + 2) 1 one_pos
  set R' := max (max R R₁) 0
  have hR : R ≤ R' := (le_max_left _ _).trans (le_max_left _ _)
  have hR₁ : R₁ ≤ R' := (le_max_right _ _).trans (le_max_left _ _)
  have hR₀ : 0 ≤ R' := le_max_right _ _
  set K := |D| * |C|
  refine ⟨K * (2 + A * (2 * δ⁻¹)) + 1, R', ?_⟩
  filter_upwards [h4, h5, hfx (k + 2), hmid R'] with n h4 h5 h6 hm t ht
  set w : ℝ → MonopoleFloer.Field Y := fun t => gaugeField he u (g n) (z n t) with hw
  have hws : IsSmoothFamily w := isSmoothFamily_gaugeField he hu hu0 (hz n).1
    ((hg n).1.comp contMDiff_snd) fun _ => (hg n).2
  have hwt (t : ℝ) := isSmoothField_slice hws t
  have hv := MonopoleFloer.isSmoothFamily_timeDeriv hws 1
  set Ψ : ℝ → ℝ := fun t => Real.exp (-δ * t) + Real.exp (-δ * (ℓ n - t)) with hΨ
  have hΨ0 (t : ℝ) : 0 ≤ Ψ t := by positivity
  have h0 {y : MonopoleFloer.Field Y} (hy : IsSmoothField y) {r : ℝ}
      (h : fieldNorm e (k + 2) (y - x) ≤ r) (hr : r ≤ 1) :
      fieldNorm e (k + 2) y ≤ fieldNorm e (k + 2) x + 1 := by
    have h7 := fieldNorm_add_le he (k + 2) (x := y - x) (isSmoothField_sub hy hx.smooth) hx.smooth
    rw [sub_add_cancel] at h7
    linarith
  -- the velocity of the transforms
  have h7 {t : ℝ} (ht : t ∈ Icc R' (ℓ n - R')) :
      pathNormNat e (k + 2) (fun s => timeDeriv 1 w (t + s)) ≤ K * Ψ t := by
    rw [show (fun s => timeDeriv 1 w (t + s)) =
      fun s => turnField he u (g n) (timeDeriv 1 (z n) (t + s)) from
        funext fun s => timeDeriv_gaugeField he (g n) (hz n).1 (t + s), mul_assoc]
    refine (hD (g n) (hg n) (z n (ℓ n / 2)) (hs n _) (h0 (hs n _) (h5 _ ⟨by linarith [hm.1],
      by linarith [hm.2]⟩) le_rfl) (h0 (hwt _) h6 (Real.exp_le_one_iff.2 (by nlinarith [hm.1]))) _
        (isSmoothFamily_comp (MonopoleFloer.isSmoothFamily_timeDeriv (hz n).1 1)
          (contDiff_const.add contDiff_id))).trans (mul_le_mul (le_abs_self D)
            ((h4 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans
              (mul_le_mul_of_nonneg_right (le_abs_self C) (hΨ0 t))) (Real.sqrt_nonneg _)
                (abs_nonneg D))
  have h8 {t : ℝ} (ht : t ∈ Icc R' (ℓ n - R')) :
      fieldNorm e (k + 1) (timeDeriv 1 w t) ≤ A * K * Ψ t := by
    have h9 := h3 (fun s => timeDeriv 1 w (t + s))
      (isSmoothFamily_comp hv (contDiff_const.add contDiff_id)) 0 (by simp)
    rw [add_zero] at h9
    rw [mul_assoc]
    exact h9.trans (mul_le_mul_of_nonneg_left (h7 ht) hA)
  -- the way from the middle
  have h9 {s t : ℝ} (hs : s ∈ Icc R' (ℓ n - R')) (ht : t ∈ Icc R' (ℓ n - R')) :
      fieldNorm e (k + 1) (w t - w s) ≤ A * K * (δ⁻¹ * (Ψ s + Ψ t)) := by
    wlog hst : s ≤ t generalizing s t
    · rw [fieldNorm_sub_comm he (hwt t) (hwt s), add_comm (Ψ s)]
      exact this ht hs (le_of_not_ge hst)
    have hc : Continuous fun r => fieldNorm e (k + 1) (timeDeriv 1 w r) :=
      continuous_fieldNorm_family he hv _
    refine (fieldNorm_sub_le_integral_timeDeriv he (k + 1) hws hst).trans
      ((intervalIntegral.integral_mono_on hst (hc.intervalIntegrable _ _)
        ((show Continuous fun r => A * K * Ψ r by fun_prop).intervalIntegrable _ _)
          fun r hr => h8 ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩).trans ?_)
    rw [intervalIntegral.integral_const_mul]
    have h10 := integral_exp_add_exp_le zero_le_one zero_le_one hδ 0 (ℓ n) s t
    simp only [one_mul, sub_zero] at h10
    refine mul_le_mul_of_nonneg_left (h10.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hδ.le)))
      (by positivity)
    simp only [hΨ]
    linarith [Real.exp_pos (-δ * (ℓ n - s)), Real.exp_pos (-δ * t)]
  -- the sum of the exponentials is least in the middle
  have h10 (c : ℝ) : 2 * Real.exp (-(c / 2) * ℓ n) ≤
      Real.exp (-c * t) + Real.exp (-c * (ℓ n - t)) := by
    have h11 (r : ℝ) : Real.exp (-c * r) = Real.exp (-(c / 2) * r) ^ 2 := by
      rw [← Real.exp_nat_mul]
      ring_nf
    have h12 : Real.exp (-(c / 2) * ℓ n) =
        Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * (ℓ n - t)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h11, h11, h12, ← mul_assoc]
    exact two_mul_le_add_sq _ _
  have h11 : Ψ (ℓ n / 2) ≤ Ψ t := by
    refine (le_of_eq ?_).trans (h10 δ)
    simp only [hΨ]
    ring_nf
  have h12 : Ψ t ≤ Real.exp (-(δ / 2) * t) + Real.exp (-(δ / 2) * (ℓ n - t)) :=
    add_le_add (Real.exp_le_exp.2 (by nlinarith [ht.1]))
      (Real.exp_le_exp.2 (by nlinarith [ht.2]))
  have h13 := h10 (δ / 2)
  rw [div_div, show (2 * 2 : ℝ) = 4 by norm_num] at h13
  -- the distance
  have hws' : IsSmoothFamily fun s => w (t + s) :=
    isSmoothFamily_comp hws (contDiff_const.add contDiff_id)
  have hv' : IsSmoothFamily fun s => timeDeriv 1 w (t + s) :=
    isSmoothFamily_comp hv (contDiff_const.add contDiff_id)
  have hζ : IsSmoothFamily fun s => w (t + s) - x :=
    ⟨hws'.1.sub (isSmoothFamily_const hx.smooth).1, hws'.2.sub (isSmoothFamily_const hx.smooth).2⟩
  have hζ' : timeDeriv 1 (fun s => w (t + s) - x) = fun s => timeDeriv 1 w (t + s) := by
    funext s
    simp only [timeDeriv_one]
    exact Prod.ext
      (funext fun y => (deriv_sub_const _).trans (deriv_comp_const_add (fun s => (w s).1 y) t s))
      (funext fun y => (deriv_sub_const _).trans (deriv_comp_const_add (fun s => (w s).2 y) t s))
  have h14 := (pathNormNat_succ_le he hv' k).1
  have h15 := (pathNormNat_succ_le he hv' (k + 1)).1
  have h16 := h7 ht
  refine (pathNormNat_succ_le he hζ k).1.trans ((pathNormNat_succ_le_add k _
    (B := K * (1 + A * (2 * δ⁻¹)) * Ψ t + Real.exp (-(δ / 4) * ℓ n)) fun s hs => ?_).trans ?_)
  · have h17 := fieldNorm_sub_le he (hwt (t + s)) (hwt t) hx.smooth (k + 1)
    have h18 := fieldNorm_sub_le he (hwt t) (hwt (ℓ n / 2)) hx.smooth (k + 1)
    have h19 := fieldNorm_sub_le_pathNormNat he (k + 1) hws (r := t) (s := t + s) (t := t)
      ⟨le_rfl, by linarith⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h20 := h9 hm ht
    have h21 : A * K * (δ⁻¹ * (Ψ (ℓ n / 2) + Ψ t)) ≤ A * K * (δ⁻¹ * (Ψ t + Ψ t)) := by gcongr
    have h22 := (fieldNorm_mono (Nat.le_succ (k + 1)) (w (ℓ n / 2) - x)).trans h6
    linarith
  · rw [hζ']
    have h17 : K * (2 + A * (2 * δ⁻¹)) * Ψ t ≤ K * (2 + A * (2 * δ⁻¹)) *
        (Real.exp (-(δ / 2) * t) + Real.exp (-(δ / 2) * (ℓ n - t))) := by gcongr
    linarith [Real.exp_pos (-(δ / 4) * ℓ n)]

omit hz in
/-- **Long segments near a monopole.**  After gauge transformations near one the distance decays
away from both ends, with bounds which do not depend on the path.  The paths are trajectories after
their times are multiplied by the sign `σ`. -/
theorem IsMonopole.exists_phase_segment (hℓ : Tendsto ℓ atTop atTop) {σ : ℝ} (hσ : σ * σ = 1)
    (hz : ∀ n, IsFlowOn he u (fun _ => q) {t | σ * t ∈ Icc t₀ (ℓ n - t₀)} fun t => z n (σ * t)) :
    ∃ f : ℕ → Y → ℝ, (∀ n, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (f n)) ∧
      (∀ p, TendstoNearM (𝓡 3) atTop f (fun _ => 0) p) ∧ ∃ δ > 0, ∀ k, ∃ C R : ℝ, ∀ᶠ n in atTop,
        ∀ t ∈ Icc R (ℓ n - R), pathNormNat e k (fun s => gaugeField he u
          (fun p => Complex.exp (f n p * Complex.I)) (z n (t + s)) - x) ≤
            C * (Real.exp (-δ * t) + Real.exp (-δ * (ℓ n - t))) ∧
          pathNormNat e k (fun s => gaugeField he u
            (fun p => Complex.exp (f n p * Complex.I)) (z n (ℓ n - (t + s))) - x) ≤
              C * (Real.exp (-δ * t) + Real.exp (-δ * (ℓ n - t))) := by
  have hzs (n : ℕ) : IsSmoothFamily (z n) := by
    have h1 := isSmoothFamily_comp (hz n).1 (f := fun t : ℝ => σ * t)
      (contDiff_const.mul contDiff_id)
    simpa only [← mul_assoc, hσ, one_mul] using h1
  -- the paths run backwards
  have key {z : ℕ → ℝ → MonopoleFloer.Field Y} (hz : ∀ n, IsSmoothFamily (z n)) {f : ℕ → Y → ℝ}
      (hf : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (f n)) {k : ℕ} {δ C R : ℝ} (hδ : 0 < δ)
      (h : ∀ᶠ n in atTop, ∀ t ∈ Icc R (ℓ n - R), pathNormNat e k (fun s => gaugeField he u
        (fun p => Complex.exp (f n p * Complex.I)) (z n (t + s)) - x) ≤
          C * (Real.exp (-δ * t) + Real.exp (-δ * (ℓ n - t)))) :
      ∀ᶠ n in atTop, ∀ t ∈ Icc (R + 1) (ℓ n - (R + 1)), pathNormNat e k (fun s => gaugeField he u
        (fun p => Complex.exp (f n p * Complex.I)) (z n (t + s)) - x) ≤ |C| * Real.exp δ *
          (Real.exp (-δ * t) + Real.exp (-δ * (ℓ n - t))) ∧ pathNormNat e k (fun s =>
            gaugeField he u (fun p => Complex.exp (f n p * Complex.I)) (z n (ℓ n - (t + s))) - x) ≤
              |C| * Real.exp δ * (Real.exp (-δ * t) + Real.exp (-δ * (ℓ n - t))) := by
    filter_upwards [h] with n h t ht
    have h0 {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : C * a ≤ |C| * b :=
      mul_le_mul (le_abs_self C) hab ha (abs_nonneg C)
    have h1 (r : ℝ) : Real.exp (-δ * (r - 1)) = Real.exp δ * Real.exp (-δ * r) := by
      rw [← Real.exp_add]
      ring_nf
    have h2 (r : ℝ) : Real.exp (-δ * r) ≤ Real.exp δ * Real.exp (-δ * r) :=
      le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp hδ.le)
    have hg : (fun p => Complex.exp (f n p * Complex.I)) ∈ gaugeGroup Y := by
      simpa only [one_mul] using exp_mem_gaugeGroup (hf n) 1
    constructor
    · refine (h t ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans ?_
      rw [mul_assoc, mul_add (Real.exp δ)]
      exact h0 (by positivity) (add_le_add (h2 _) (h2 _))
    · have h3 := h (ℓ n - t - 1) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h4 : IsSmoothFamily fun s => gaugeField he u (fun p => Complex.exp (f n p * Complex.I))
          (z n (ℓ n - t - 1 + s)) - x := by
        have h5 := isSmoothFamily_gaugeField he hu hu0 (isSmoothFamily_comp (hz n)
          (contDiff_const.add contDiff_id : ContDiff ℝ ∞ (ℓ n - t - 1 + ·)))
            (G := fun _ p => Complex.exp (f n p * Complex.I)) (hg.1.comp contMDiff_snd)
              fun _ => hg.2
        exact ⟨h5.1.sub (isSmoothFamily_const hx.smooth).1,
          h5.2.sub (isSmoothFamily_const hx.smooth).2⟩
      rw [← pathNormNat_reverse he k h4] at h3
      have h5 (s : ℝ) : ℓ n - t - 1 + (1 - s) = ℓ n - (t + s) := by ring
      simp only [h5] at h3
      refine h3.trans ?_
      have h6 : Real.exp (-δ * (ℓ n - (ℓ n - t - 1))) ≤ Real.exp δ * Real.exp (-δ * t) :=
        (Real.exp_le_exp.2 (by nlinarith)).trans (h2 t)
      rw [mul_assoc, mul_add (Real.exp δ), h1, add_comm]
      exact h0 (by positivity) (add_le_add h6 le_rfl)
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
  · simp only [one_mul] at hz
    obtain ⟨f, hf, hf0, δ, hδ, h1⟩ := exists_phase_of_isFlowOn hu hu0 hq hM hx hz hzx hℓ
    refine ⟨f, hf, hf0, δ, hδ, fun k => ?_⟩
    obtain ⟨C, R, h2⟩ := h1 k
    exact ⟨_, _, key hzs hf hδ h2⟩
  · set y : ℕ → ℝ → MonopoleFloer.Field Y := fun n s => z n (ℓ n - s) with hy
    have hys (n : ℕ) : IsSmoothFamily (y n) :=
      isSmoothFamily_comp (hzs n) (contDiff_const.sub contDiff_id)
    have hyf (n : ℕ) : IsFlowOn he u (fun _ => q) (Icc t₀ (ℓ n - t₀)) (y n) := by
      have h1 := (hz n).shift (-ℓ n)
      have h2 (s : ℝ) : -1 * (s + -ℓ n) = ℓ n - s := by ring
      simp only [h2] at h1
      exact h1.mono fun t ht => by
        simp only [mem_preimage, mem_ofPred_eq, h2]
        constructor <;> linarith [ht.1, ht.2]
    obtain ⟨f, hf, hf0, δ, hδ, h1⟩ := exists_phase_of_isFlowOn hu hu0 hq hM hx hyf
      (fun k ε hε => by
        obtain ⟨R, hR⟩ := hzx k ε hε
        exact ⟨R, hR.mono fun n hn t ht => hn _ ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩) hℓ
    refine ⟨f, hf, hf0, δ, hδ, fun k => ?_⟩
    obtain ⟨C, R, h2⟩ := h1 k
    refine ⟨_, _, (key hys hf hδ h2).mono fun n hn t ht => (hn t ht).symm.imp (fun h3 => ?_) id⟩
    simpa only [hy, sub_sub_cancel] using h3

end FurtherProofs.MonopoleKnot
