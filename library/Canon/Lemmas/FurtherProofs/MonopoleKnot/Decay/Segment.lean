/-
Quiet segments of trajectories are near zeros of the gradient.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Drift
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Near
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.PathLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.SmallEnergy

/-!
# Quiet segments are exponentially near one zero of the gradient

A segment of a trajectory with little energy near each time is near one zero of the gradient, in a
suitable gauge, and the distance decays exponentially away from the ends of the segment, in all
norms.

## Main results

* `FurtherProofs.MonopoleKnot.integral_exp_add_exp_le`: integrals of sums of two exponentials.
* `FurtherProofs.MonopoleKnot.IsMorse.exists_pathNormNat_sub_le`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The integral of a sum of two exponentials. -/
theorem integral_exp_add_exp_le {A B δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 < δ)
    (a b s t : ℝ) : ∫ r in s..t, (A * Real.exp (-δ * (r - a)) + B * Real.exp (-δ * (b - r))) ≤
      δ⁻¹ * (A * Real.exp (-δ * (s - a)) + B * Real.exp (-δ * (b - t))) := by
  have h (r : ℝ) : HasDerivAt (fun r => δ⁻¹ * (B * Real.exp (-δ * (b - r)) -
      A * Real.exp (-δ * (r - a))))
      (A * Real.exp (-δ * (r - a)) + B * Real.exp (-δ * (b - r))) r := by
    have h1 := ((((hasDerivAt_id r).const_sub b).const_mul (-δ)).exp.const_mul B).sub
      ((((hasDerivAt_id r).sub_const a).const_mul (-δ)).exp.const_mul A)
    refine (h1.const_mul δ⁻¹).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h r)
    (Continuous.intervalIntegrable (by fun_prop) _ _), ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hδ.le)
  have h1 : 0 ≤ A * Real.exp (-δ * (t - a)) := by positivity
  have h2 : 0 ≤ B * Real.exp (-δ * (b - s)) := by positivity
  linarith

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {Ω : Set (MonopoleFloer.Field Y)}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  [ConnectedSpace Y] (hM : IsMorse he u q Ω)
include hu hu0 hq hM

/-- **Quiet segments are exponentially near one zero of the gradient.** -/
theorem IsMorse.exists_pathNormNat_sub_le {S : Set (MonopoleFloer.Field Y)}
    (hS : IsStationarySystem he u q Ω S) : ∃ δ > 0, ∀ k : ℕ, ∃ η > 0, ∃ C : ℝ,
    ∀ (z : ℝ → MonopoleFloer.Field Y) (a b : ℝ), a ≤ b →
    IsFlowIn he u q Ω (Icc (a - 2) (b + 3)) z → (∀ t ∈ Icc a b, localEnergy e z t ≤ η) →
    ∃ x ∈ S, ∃ g ∈ gaugeGroup Y, ∀ t ∈ Icc a b,
      pathNormNat e k (fun s => gaugeField he u g (z (t + s)) - x) ≤
        C * (√(localEnergy e z a) * Real.exp (-δ * (t - a)) +
          √(localEnergy e z b) * Real.exp (-δ * (b - t))) := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨δ, hδ, h1⟩ := hM.exists_pathNormNat_velocity_le hu hu0 hq
  refine ⟨δ, hδ, fun k => ?_⟩
  -- constants for all zeros in `S`
  choose! ε hε C hC using fun x (hx : x ∈ S) =>
    (hM.isMorseAt x (hS.subset hx) (hS.isStationary x hx)).exists_gaugeField_sub_le_and hu hu0 hq
      (k := k + 2) le_add_self
  obtain ⟨ε₀, hle, hε₀⟩ := (((eventually_all_finite hS.finite).2 fun x hx =>
    (eventually_le_nhds (hε x hx)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r)).exists
  obtain ⟨C₀, hC₀⟩ := (hS.finite.image C).bddAbove
  obtain ⟨R, hR⟩ := (hS.finite.image fun x => fieldNorm e (k + 2) x).bddAbove
  obtain ⟨η₁, hη₁, C₁, h1⟩ := h1 (k + 2) (ε₀ + R)
  obtain ⟨η₂, hη₂, h2⟩ := hS.exists_near hu hu0 hq hM.toIsRegion (k + 2) hε₀
  obtain ⟨A, hA, h3⟩ := exists_fieldNorm_le_pathNormNat he (k + 1)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, |C₁| * (2 + A * (2 * δ⁻¹) + |C₀| * A),
    fun z a b hab hz hE => ?_⟩
  set Φ : ℝ → ℝ := fun t => √(localEnergy e z a) * Real.exp (-δ * (t - a)) +
    √(localEnergy e z b) * Real.exp (-δ * (b - t)) with hΦ
  have hΦ0 (t : ℝ) : 0 ≤ Φ t := by positivity
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab)
    (show Continuous Φ by fun_prop).continuousOn
  rw [isMinOn_iff] at hmin
  obtain ⟨x, hx, g, hg, h4⟩ := h2 z m (hz.mono (Icc_subset_Icc (by linarith [hm.1])
    (by linarith [hm.2]))) ((hE m hm).trans (min_le_right _ _))
  have hxs := (hS.isStationary x hx).smooth
  have hgz := isSmoothField_gaugeField (he := he) hn hg (isSmoothField_slice hz.1.1 m)
  obtain ⟨g', hg', h5, h6⟩ := hC x hx _ hgz ((h4 m ⟨by linarith, by linarith⟩).trans (hle x hx))
  rw [gaugeField_gaugeField hu0 hg' hg] at h5 h6
  set G : Y → ℂ := fun y => g y * g' y
  have hG : G ∈ gaugeGroup Y := mul_mem_gaugeGroup hg hg'
  set w : ℝ → MonopoleFloer.Field Y := fun t => gaugeField he u G (z t) with hw
  have hwz : IsFlowIn he u q Ω (Icc (a - 2) (b + 3)) w :=
    hz.gaugeField hM.toIsRegion hu hu0 hq hG
  have hws (t : ℝ) := isSmoothField_slice hwz.1.1 t
  have hv := MonopoleFloer.isSmoothFamily_timeDeriv hwz.1.1 1
  have hwE (t : ℝ) : localEnergy e w t = localEnergy e z t := localEnergy_gaugeField hz.1.1 hu0 hG t
  -- the velocity
  have h7 {t : ℝ} (ht : t ∈ Icc a b) :
      pathNormNat e (k + 2) (fun s => timeDeriv 1 w (t + s)) ≤ |C₁| * Φ t := by
    have h8 := h1 w a b hwz (fun t ht => (hwE t).trans_le ((hE t ht).trans (min_le_left _ _)))
      ⟨m, hm, ?_⟩ t ht
    · rw [hwE, hwE] at h8
      exact h8.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hΦ0 t))
    · have h9 := fieldNorm_add_le he (k + 2) (x := w m - x) ⟨(hws m).1.sub hxs.1,
        (hws m).2.sub hxs.2⟩ hxs
      rw [sub_add_cancel] at h9
      exact h9.trans (add_le_add (h5.trans (h4 m ⟨by linarith, by linarith⟩))
        (hR (mem_image_of_mem _ hx)))
  have h8 {t : ℝ} (ht : t ∈ Icc a b) :
      fieldNorm e (k + 1) (timeDeriv 1 w t) ≤ A * |C₁| * Φ t := by
    have h9 := h3 (fun s => timeDeriv 1 w (t + s))
      (isSmoothFamily_comp hv (contDiff_const.add contDiff_id)) 0 (by simp)
    rw [add_zero] at h9
    rw [mul_assoc]
    exact h9.trans (mul_le_mul_of_nonneg_left (h7 ht) hA)
  -- the way from `m`
  have h9 {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      fieldNorm e (k + 1) (w t - w s) ≤ A * |C₁| * (δ⁻¹ * (Φ s + Φ t)) := by
    wlog hst : s ≤ t generalizing s t
    · rw [fieldNorm_sub_comm he (hws t) (hws s), add_comm (Φ s)]
      exact this ht hs (le_of_not_ge hst)
    have hc : Continuous fun r => fieldNorm e (k + 1) (timeDeriv 1 w r) :=
      continuous_fieldNorm_family he hv _
    refine (fieldNorm_sub_le_integral_timeDeriv he (k + 1) hwz.1.1 hst).trans
      ((intervalIntegral.integral_mono_on hst (hc.intervalIntegrable _ _)
        ((show Continuous fun r => A * |C₁| * Φ r by fun_prop).intervalIntegrable _ _)
          fun r hr => h8 ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩).trans ?_)
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ((integral_exp_add_exp_le (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) hδ a b s t).trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hδ.le)))
      (by positivity)
    simp only [hΦ]
    linarith [show 0 ≤ √(localEnergy e z b) * Real.exp (-δ * (b - s)) by positivity,
      show 0 ≤ √(localEnergy e z a) * Real.exp (-δ * (t - a)) by positivity]
  -- the distance at the time `m`
  have h10 : fieldNorm e (k + 1) (w m - x) ≤ |C₀| * A * |C₁| * Φ m := by
    have h11 : gradient he u q (w m) = -timeDeriv 1 w m := by
      rw [hwz.1.2 m ⟨by linarith [hm.1], by linarith [hm.2]⟩, neg_neg]
    have h12 := isSmoothField_slice hv m
    have h13 := fieldNorm_smul he (k + 1) h12 (-1)
    rw [neg_one_smul, abs_neg, abs_one, one_mul] at h13
    refine (fieldNorm_mono (Nat.le_succ _) _).trans (h6.trans ?_)
    rw [show gaugeField he u G (z m) = w m from rfl, h11, show k + 2 - 1 = k + 1 from rfl, h13,
      mul_assoc |C₀|, mul_assoc]
    exact mul_le_mul ((hC₀ (mem_image_of_mem _ hx)).trans (le_abs_self _)) (h8 hm)
      (Real.sqrt_nonneg _) (abs_nonneg _)
  refine ⟨x, hx, G, hG, fun t ht => ?_⟩
  have hws' : IsSmoothFamily fun s => w (t + s) :=
    isSmoothFamily_comp hwz.1.1 (contDiff_const.add contDiff_id)
  have hζ : IsSmoothFamily fun s => w (t + s) - x :=
    ⟨hws'.1.sub (isSmoothFamily_const hxs).1, hws'.2.sub (isSmoothFamily_const hxs).2⟩
  have hζ' : timeDeriv 1 (fun s => w (t + s) - x) = fun s => timeDeriv 1 w (t + s) := by
    funext s
    simp only [timeDeriv_one]
    exact Prod.ext
      (funext fun y => (deriv_sub_const _).trans (deriv_comp_const_add (fun s => (w s).1 y) t s))
      (funext fun y => (deriv_sub_const _).trans (deriv_comp_const_add (fun s => (w s).2 y) t s))
  have hv' : IsSmoothFamily fun s => timeDeriv 1 w (t + s) :=
    isSmoothFamily_comp hv (contDiff_const.add contDiff_id)
  have h11 := (pathNormNat_succ_le he hv' k).1
  have h12 := (pathNormNat_succ_le he hv' (k + 1)).1
  have h13 := h7 ht
  refine (pathNormNat_succ_le he hζ k).1.trans ((pathNormNat_succ_le_add k _
    (B := |C₁| * (1 + A * (2 * δ⁻¹) + |C₀| * A) * Φ t) fun s hs => ?_).trans ?_)
  · have h14 := fieldNorm_sub_le he (hws (t + s)) (hws t) hxs (k + 1)
    have h15 := fieldNorm_sub_le he (hws t) (hws m) hxs (k + 1)
    have h16 := fieldNorm_sub_le_pathNormNat he (k + 1) hwz.1.1 (r := t) (s := t + s) (t := t)
      ⟨le_rfl, by linarith⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h17 := h9 hm ht
    have h18 := hmin t ht
    have h19 : A * |C₁| * (δ⁻¹ * (Φ m + Φ t)) ≤ A * |C₁| * (δ⁻¹ * (Φ t + Φ t)) := by gcongr
    have h20 : |C₀| * A * |C₁| * Φ m ≤ |C₀| * A * |C₁| * Φ t := by gcongr
    linarith
  · rw [hζ']
    linarith

end FurtherProofs.MonopoleKnot
