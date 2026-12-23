/-
Changes of the radius in the unit ball.
-/
import Canon.Lemmas.Lasagna.CoreFilling.Radius
import Canon.Lemmas.Lasagna.UnitBall.ImageDiagram

/-!
# Changes of the radius

A radial diffeomorphism of `ℝ⁴`, the stage of an isotopy supported in the open unit ball, carries
the radius `a` to any radius `b` and is linear up to it; both it and its inverse are given along
every ray by smooth functions of the radius.

## Main definitions and results

* `Lasagna.IsRadialChange a b Θ κ`: such a family and its function of the radius.
* `Lasagna.exists_isRadialChange`: existence, with the inverse.
* `Lasagna.IsRadialChange.deriv_pos`: the radius grows.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The family ends with a radial map which carries the radius `a` to `b`, is linear up to `a`
and has `κ` as its function of the radius. -/
structure IsRadialChange (a b : ℝ) (Θ : ℝ → E4 → E4) (κ : ℝ → ℝ) : Prop where
  /-- The family is supported in the open ball. -/
  supported : Manifold.IsSupportedFamily (ball 0 1) Θ
  /-- The function of the radius is smooth. -/
  contDiff_radius : ContDiff ℝ ∞ κ
  /-- The stage `1` acts on the rays by the function of the radius. -/
  apply_smul : ∀ ρ : ℝ, 0 ≤ ρ → ∀ p : E4, ‖p‖ = 1 → Θ 1 (ρ • p) = κ ρ • p
  /-- It is linear up to the radius `a`. -/
  apply_of_le : ∀ x : E4, ‖x‖ ≤ a → Θ 1 x = (b / a) • x
  /-- It carries `a` to `b`. -/
  map_radius : κ a = b
  /-- It fixes the radius `1`. -/
  map_one : κ 1 = 1
  /-- Radii from `a` on go to radii from `b` on. -/
  mapsTo : MapsTo κ (Icc a 1) (Icc b 1)

/-- **Changes of the radius exist**, with their inverses. -/
theorem exists_isRadialChange {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    ∃ (Θ Θ' : ℝ → E4 → E4) (κ κ' : ℝ → ℝ), IsRadialChange a b Θ κ ∧ IsRadialChange b a Θ' κ' ∧
      (∀ x, Θ' 1 (Θ 1 x) = x ∧ Θ 1 (Θ' 1 x) = x) ∧
      (∀ ρ ∈ Icc a 1, κ' (κ ρ) = ρ) ∧ ∀ η ∈ Icc b 1, κ (κ' η) = η := by
  suffices ∀ {a b : ℝ}, 0 < b → b ≤ a → a < 1 →
      ∃ (Θ Θ' : ℝ → E4 → E4) (κ κ' : ℝ → ℝ), IsRadialChange a b Θ κ ∧ IsRadialChange b a Θ' κ' ∧
        (∀ x, Θ' 1 (Θ 1 x) = x ∧ Θ 1 (Θ' 1 x) = x) ∧
        (∀ ρ ∈ Icc a 1, κ' (κ ρ) = ρ) ∧ ∀ η ∈ Icc b 1, κ (κ' η) = η by
    rcases le_total b a with h | h
    · exact this hb.1 h ha.2
    · obtain ⟨Θ, Θ', κ, κ', h1, h2, h3, h4, h5⟩ := this ha.1 h hb.2
      exact ⟨Θ', Θ, κ', κ, h2, h1, fun x => (h3 x).symm, h5, h4⟩
  intro a b hb hle ha
  have ha0 : 0 < a := hb.trans_le hle
  obtain ⟨Θ, k, hΘ, hk, hka, hΘk, -⟩ := exists_supportedFamily_shrink hb hle ha
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  set e : E4 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  -- the functions of the radius
  let κ : ℝ → ℝ := fun ρ => inner ℝ e (Θ 1 (ρ • e))
  let κ' : ℝ → ℝ := fun η => inner ℝ e (Θ' 1 (η • e))
  have hκs : ∀ {F : ℝ → E4 → E4}, Manifold.IsSupportedFamily (ball 0 1) F →
      ContDiff ℝ ∞ fun ρ : ℝ => inner ℝ e (F 1 (ρ • e)) := fun {F} hF =>
    contDiff_const.inner ℝ ((hF.contDiff 1).comp (contDiff_id.smul contDiff_const))
  have hcoord : ∀ s : ℝ, inner ℝ e (s • e) = s := fun s => by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have hray : ∀ ρ : ℝ, 0 ≤ ρ → ∀ p : E4, ‖p‖ = 1 → Θ 1 (ρ • p) = (k ρ * ρ) • p :=
    fun ρ hρ p hp => by rw [hΘk, RadialProfile.radialMap_smul hρ hp]
  have hκ : ∀ ρ : ℝ, 0 ≤ ρ → κ ρ = k ρ * ρ := fun ρ hρ => by
    show inner ℝ e (Θ 1 (ρ • e)) = _
    rw [hray ρ hρ e he, hcoord]
  have hsurj : ∀ η : ℝ, 0 ≤ η → ∃ ρ, 0 ≤ ρ ∧ k ρ * ρ = η ∧
      ∀ p : E4, ‖p‖ = 1 → Θ' 1 (η • p) = ρ • p := fun η hη => by
    rcases le_or_gt η 1 with h | h
    · obtain ⟨ρ, hρ, hρe⟩ := hk.exists_profile_eq (b := 0) (s := η) ⟨le_rfl, zero_le_one⟩
        ⟨by simpa using hη, h⟩
      refine ⟨ρ, hρ.1, hρe, fun p hp => ?_⟩
      rw [← hρe, ← hray ρ hρ.1 p hp, (hinv 1 _).1]
    · have hfix : ∀ p : E4, ‖p‖ = 1 → η • p ∉ ball (0 : E4) 1 := fun p hp => by
        rw [mem_ball_zero_iff, norm_smul, hp, Real.norm_of_nonneg hη, mul_one]
        exact not_lt.2 h.le
      refine ⟨η, hη, ?_, fun p hp => hΘ'.eq_of_notMem 1 (hfix p hp)⟩
      have h1 := hray η hη e he
      rw [hΘ.eq_of_notMem 1 (hfix e he)] at h1
      simpa [hcoord] using (congrArg (fun v => inner ℝ e v) h1).symm
  have hray' : ∀ η : ℝ, 0 ≤ η → ∀ p : E4, ‖p‖ = 1 → Θ' 1 (η • p) = κ' η • p := fun η hη p hp => by
    obtain ⟨ρ, -, -, hρ⟩ := hsurj η hη
    show _ = inner ℝ e (Θ' 1 (η • e)) • p
    rw [hρ p hp, hρ e he, hcoord]
  have hlin : ∀ x : E4, ‖x‖ ≤ a → Θ 1 x = (b / a) • x := fun x hx => by
    rw [hΘk, hk.radialMap_of_le hx, ← hk.eq_zero a le_rfl, ← hka, mul_div_cancel_right₀ _ ha0.ne']
  have hlin' : ∀ x : E4, ‖x‖ ≤ b → Θ' 1 x = (a / b) • x := fun x hx => by
    have h1 : ‖(a / b) • x‖ ≤ a := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hb]
      exact mul_le_mul_of_nonneg_left hx ha0.le
    have h2 := hlin _ h1
    rw [smul_smul, show b / a * (a / b) = 1 by field_simp, one_smul] at h2
    exact (congrArg (Θ' 1) h2.symm).trans (hinv 1 _).1
  have hκa : κ a = b := by rw [hκ a ha0.le, hka]
  have h01 : κ 1 = 1 := by rw [hκ 1 zero_le_one, hk.map_one, one_mul]
  have hback : ∀ ρ : ℝ, 0 ≤ ρ → κ' (κ ρ) = ρ := fun ρ hρ => by
    show inner ℝ e (Θ' 1 (κ ρ • e)) = ρ
    rw [hκ ρ hρ, ← hray ρ hρ e he, (hinv 1 _).1, hcoord]
  have hmono : StrictMonoOn (fun t => k t * t) (Icc (0 : ℝ) 1) := hk.strictMonoOn_profile
  have hforth : ∀ η ∈ Icc b 1, κ' η ∈ Icc a 1 ∧ κ (κ' η) = η := fun η hη => by
    obtain ⟨ρ, hρ, hρe⟩ := hk.exists_profile_eq (b := 0) (s := η) ⟨le_rfl, zero_le_one⟩
      ⟨by simpa using hb.le.trans hη.1, hη.2⟩
    have hκρ : κ ρ = η := by rw [hκ ρ hρ.1, hρe]
    rw [← hκρ, hback ρ hρ.1]
    refine ⟨⟨not_lt.1 fun hlt => ?_, hρ.2⟩, rfl⟩
    have := hmono hρ ⟨ha0.le, ha.le⟩ hlt
    simp only [hρe, hka] at this
    linarith [hη.1]
  refine ⟨Θ, Θ', κ, κ',
    ⟨hΘ, hκs hΘ, fun ρ hρ p hp => by rw [hκ ρ hρ, hray ρ hρ p hp], hlin, hκa, h01, fun ρ hρ => ?_⟩,
    ⟨hΘ', hκs hΘ', hray', hlin', ?_, ?_, fun η hη => (hforth η hη).1⟩,
    fun x => hinv 1 x, fun ρ hρ => hback ρ (ha0.le.trans hρ.1), fun η hη => (hforth η hη).2⟩
  · rw [hκ ρ (ha0.le.trans hρ.1)]
    constructor
    · rw [← hka]
      exact hmono.monotoneOn ⟨ha0.le, ha.le⟩ ⟨ha0.le.trans hρ.1, hρ.2⟩ hρ.1
    · have := hmono.monotoneOn ⟨ha0.le.trans hρ.1, hρ.2⟩ ⟨zero_le_one, le_rfl⟩ hρ.2
      simpa [hk.map_one] using this
  · rw [← hκa, hback a ha0.le]
  · rw [← h01, hback 1 zero_le_one, h01]

namespace IsRadialChange

variable {a b : ℝ} {Θ : ℝ → E4 → E4} {κ : ℝ → ℝ}

/-- Up to the radius `a` the function of the radius is linear. -/
theorem eq_mul_of_le (h : IsRadialChange a b Θ κ) {ρ : ℝ} (h0 : 0 ≤ ρ) (ha : ρ ≤ a) :
    κ ρ = b / a * ρ := by
  have he : ‖(EuclideanSpace.single 0 1 : E4)‖ = 1 := by simp
  have h1 := (h.apply_smul ρ h0 _ he).symm.trans
    (h.apply_of_le _ (by rwa [norm_smul, he, mul_one, Real.norm_of_nonneg h0]))
  rw [smul_smul] at h1
  exact smul_left_injective ℝ (norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero)) h1

/-- Near a positive radius it acts on the rays by the function of the radius. -/
theorem eventually_apply_smul (h : IsRadialChange a b Θ κ) {ρ : ℝ} (h0 : 0 < ρ) :
    ∀ᶠ r in 𝓝 ρ, ∀ p : E4, ‖p‖ = 1 → Θ 1 (r • p) = κ r • p :=
  (lt_mem_nhds h0).mono fun _ hr p hp => h.apply_smul _ hr.le p hp

/-- The radius grows from `a` to `1`. -/
theorem deriv_pos (h : IsRadialChange a b Θ κ) (ha : 0 < a) (ha1 : a < 1) (hb1 : b < 1) :
    ∀ ρ ∈ Icc a 1, 0 < deriv κ ρ := by
  have hκd : Differentiable ℝ κ := h.contDiff_radius.differentiable (by simp)
  have hne : ∀ ρ ∈ Icc a 1, deriv κ ρ ≠ 0 := fun ρ hρ h0 => by
    have hρ0 : 0 < ρ := ha.trans_le hρ.1
    set e : E4 := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    have h1 : HasDerivAt (fun r : ℝ => Θ 1 (r • e)) (fderiv ℝ (Θ 1) (ρ • e) e) ρ := by
      exact (((h.supported.contDiff 1).differentiable (by simp) (ρ • e)).hasFDerivAt.comp_hasDerivAt
        ρ ((hasDerivAt_id ρ).smul_const e)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun r : ℝ => Θ 1 (r • e)) (deriv κ ρ • e) ρ :=
      ((hκd ρ).hasDerivAt.smul_const e).congr_of_eventuallyEq
        ((h.eventually_apply_smul hρ0).mono fun r hr => hr e he)
    have h3 := h1.unique h2
    rw [h0, zero_smul, ← (fderiv ℝ (Θ 1) (ρ • e)).map_zero] at h3
    exact norm_ne_zero_iff.1 (he.trans_ne one_ne_zero) ((h.supported.bijective_fderiv 1 _).injective h3)
  obtain ⟨ξ, hξ, hξd⟩ := exists_deriv_eq_slope κ ha1 hκd.continuous.continuousOn
    hκd.differentiableOn
  have hξ0 : 0 < deriv κ ξ := by
    rw [hξd, h.map_one, h.map_radius]
    exact div_pos (sub_pos.2 hb1) (sub_pos.2 ha1)
  intro ρ hρ
  by_contra hle
  have hc : Continuous (deriv κ) := h.contDiff_radius.continuous_deriv (by simp)
  have hξI : ξ ∈ Icc a 1 := ⟨hξ.1.le, hξ.2.le⟩
  have h0 : (0 : ℝ) ∈ uIcc (deriv κ ρ) (deriv κ ξ) := Icc_subset_uIcc ⟨not_lt.1 hle, hξ0.le⟩
  obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc hc.continuousOn h0
  exact hne z ((ordConnected_Icc.uIcc_subset hρ hξI) hz) hz0

end IsRadialChange

/-- A family supported in the open ball is an isotopy of the closed ball. -/
theorem isBallIsotopy_of_supportedFamily {Θ : ℝ → E4 → E4}
    (h : Manifold.IsSupportedFamily (ball 0 1) Θ) : IsBallIsotopy Θ where
  contDiff := h.1
  map_zero := h.2.1
  fix_sphere t x hx := h.eq_of_notMem t (by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hx]
    exact lt_irrefl 1)
  bijOn t := by
    have hmem : ∀ x : E4, x ∈ closedBall (0 : E4) 1 → Θ t x ∈ closedBall (0 : E4) 1 := fun x hx => by
      by_cases hb : x ∈ ball (0 : E4) 1
      · exact ball_subset_closedBall (h.mapsTo t hb)
      · rwa [h.eq_of_notMem t hb]
    refine ⟨hmem, (h.bijective t).1.injOn, fun y hy => ?_⟩
    obtain ⟨x, rfl⟩ := (h.bijective t).2 y
    refine ⟨x, ?_, rfl⟩
    by_contra hx
    rw [h.eq_of_notMem t fun hb => hx (ball_subset_closedBall hb)] at hy
    exact hx hy
  bijective_fderiv t x _ := h.bijective_fderiv t x

end Lasagna

end
