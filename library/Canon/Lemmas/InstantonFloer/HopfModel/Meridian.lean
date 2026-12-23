/-
The meridian circles of the first great circle of the Hopf link, and the holonomy of the flat
model around them.
-/
import Canon.Lemmas.InstantonFloer.HopfModel.Homotopy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Meridians of the first circle of the Hopf link

For `0 < s < 1` and an angle `ψ` the circle `τ ↦ (√(1 - s²) e^{iψ}, -s e^{iτ})` links the first
great circle at the point of angle `ψ`, and it misses the arc unless `ψ` is a multiple of `2π`.
Its base point `(√(1 - s²) e^{iψ}, -s)` is on the side away from the arc.  The holonomy of the flat
model around it is `-j` where `cos ψ ≤ 0`, and elsewhere it is, up to sign,
`SingularInstanton.meridianAxis ψ`, which makes half a turn about `i` from `j` to `-j` while `ψ`
passes the arc from `-π/2` to `π/2`.
-/

open scoped Quaternion ContDiff Topology Real
open Metric Filter

noncomputable section

namespace SingularInstanton

/-- The meridian circle of radius `s` of the first great circle at the angle `ψ`, based away from
the arc. -/
def meridianLoop (s ψ τ : ℝ) : ℍ[ℝ] :=
  (Real.sqrt (1 - s ^ 2) * Real.cos ψ) • 1 + (Real.sqrt (1 - s ^ 2) * Real.sin ψ) • imUnit 0 +
    (-s * Real.cos τ) • imUnit 1 + (-s * Real.sin τ) • imUnit 2

/-- The coordinates of a meridian circle. -/
theorem coordPair_meridianLoop (s ψ τ : ℝ) : coordPair (meridianLoop s ψ τ) =
    (⟨Real.sqrt (1 - s ^ 2) * Real.cos ψ, Real.sqrt (1 - s ^ 2) * Real.sin ψ⟩,
      ⟨-s * Real.cos τ, -s * Real.sin τ⟩) := by
  simp [coordPair_apply, coordOne_apply, coordTwo_apply, meridianLoop, imUnit_coords, re_imUnit]

/-- The swapped coordinates of a meridian circle. -/
theorem coordPairSwap_meridianLoop (s ψ τ : ℝ) : coordPairSwap (meridianLoop s ψ τ) =
    (⟨-s * Real.cos τ, -s * Real.sin τ⟩,
      ⟨Real.sqrt (1 - s ^ 2) * Real.cos ψ, Real.sqrt (1 - s ^ 2) * Real.sin ψ⟩) := by
  simp [coordPairSwap_apply, coordOne_apply, coordTwo_apply, meridianLoop, imUnit_coords,
    re_imUnit]

/-- A meridian circle lies on the sphere. -/
theorem norm_meridianLoop {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ψ τ : ℝ) :
    ‖meridianLoop s ψ τ‖ = 1 := by
  have h : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 :=
    Real.sq_sqrt (by nlinarith [hs.1, hs.2])
  have e : ‖meridianLoop s ψ τ‖ ^ 2 = 1 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [meridianLoop, imUnit_coords, re_imUnit]
    linear_combination (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) * h +
      s ^ 2 * Real.sin_sq_add_cos_sq τ + (1 - s ^ 2) * Real.sin_sq_add_cos_sq ψ
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [e, one_pow])

/-- A meridian circle is smooth in both variables. -/
theorem contDiff_meridianLoop (s ψ : ℝ) : ContDiff ℝ ∞ (meridianLoop s ψ) := by
  unfold meridianLoop
  fun_prop

/-- The base point of a meridian circle depends continuously on the angle. -/
theorem continuous_meridianLoop_base (s : ℝ) : Continuous fun ψ => meridianLoop s ψ 0 := by
  unfold meridianLoop
  fun_prop

/-- Away from the arc a point of a meridian torus lies in the complement: the angle `ψ` is no
multiple of `2π`, or the angle `τ` is no odd multiple of `π`. -/
theorem meridianLoop_mem {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) {ψ τ : ℝ}
    (h : Real.cos ψ ≠ 1 ∨ Real.cos τ ≠ -1) :
    meridianLoop s ψ τ ∈ greatHopf.complement := by
  have hR : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.2 (by nlinarith [hs.1, hs.2])
  refine mem_complement_greatHopf_iff.2 ⟨norm_meridianLoop hs ψ τ, ?_⟩
  rw [coordPair_meridianLoop]
  refine ⟨fun e => ?_, fun e => ?_, ?_⟩
  · have h1 := congrArg Complex.re e
    have h2 := congrArg Complex.im e
    simp [hR.ne'] at h1 h2
    nlinarith [Real.sin_sq_add_cos_sq ψ]
  · have h1 := congrArg Complex.re e
    have h2 := congrArg Complex.im e
    simp [hs.1.ne'] at h1 h2
    nlinarith [Real.sin_sq_add_cos_sq τ]
  · rcases h with h | h
    · by_cases hsin : Real.sin ψ = 0
      · have : Real.cos ψ = -1 :=
          ((Real.sin_eq_zero_iff_cos_eq.1 hsin).resolve_left h)
        exact Or.inr (Or.inl (by simp [this, hR]))
      · exact Or.inl (by simp [hR.ne', hsin])
    · by_cases hsin : Real.sin τ = 0
      · have : Real.cos τ = 1 := (Real.sin_eq_zero_iff_cos_eq.1 hsin).resolve_right h
        exact Or.inr (Or.inr (Or.inr (by simp [this, hs.1])))
      · exact Or.inr (Or.inr (Or.inl (by simp [hs.1.ne', hsin])))

/-- A meridian circle at an angle that is no multiple of `2π` is a loop of the complement. -/
theorem isHopfLoop_meridianLoop {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) {ψ : ℝ}
    (hψ : Real.cos ψ ≠ 1) : IsHopfLoop (meridianLoop s ψ) where
  contDiff := (contDiff_meridianLoop s ψ).of_le (by simp)
  periodic τ := by simp [meridianLoop]
  mem _ := meridianLoop_mem hs (Or.inl hψ)

/-- The unit imaginary quaternion that is, up to sign, the holonomy around the meridian at the
angle `ψ` where `cos ψ ≥ 0`: `cos (π D) j - sin (π D) k` for the smooth step
`D = smoothTransition (2 sin ψ + 1/2)`. -/
def meridianAxis (ψ : ℝ) : ℍ[ℝ] :=
  Real.cos (π * Real.smoothTransition (2 * Real.sin ψ + 1 / 2)) • imUnit 1 -
    Real.sin (π * Real.smoothTransition (2 * Real.sin ψ + 1 / 2)) • imUnit 2

/-- The axis has real part zero. -/
theorem re_meridianAxis (ψ : ℝ) : (meridianAxis ψ).re = 0 := by
  simp [meridianAxis, re_imUnit]

/-- The axis depends continuously on the angle. -/
theorem continuous_meridianAxis : Continuous meridianAxis := by
  have h : Continuous fun ψ => Real.smoothTransition (2 * Real.sin ψ + 1 / 2) :=
    Real.smoothTransition.continuous.comp (by fun_prop)
  unfold meridianAxis
  fun_prop

/-- Conjugating `-j` by a quarter-turn power of `-i`. -/
theorem quarterTurn_conj_neg_imUnit_one (r : ℝ) :
    quarterTurn (imUnit 0) r * (-imUnit 1) * quarterTurn (imUnit 0) (-r) =
      -(Real.cos (π * r) • imUnit 1 - Real.sin (π * r) • imUnit 2) := by
  have e : π * r = 2 * (π / 2 * r) := by ring
  have hneg : π / 2 * -r = -(π / 2 * r) := by ring
  ext <;> simp [quarterTurn, e, hneg, re_imUnit, imUnit_coords, Real.sin_two_mul,
    Real.cos_two_mul'] <;> ring

/-- The value of the potential on the number of the circle of radius `R`: the step, where the
potential is locally a step, and the smooth step elsewhere. -/
theorem potential_circle {R : ℝ} (hR : 0 < R) (z : ℂ) (ψ : ℝ) :
    potential (z, ⟨R * Real.cos ψ, R * Real.sin ψ⟩) =
      if 0 < Real.cos ψ ∧ |Real.sin ψ| < bandWidth z then
        Real.smoothTransition (Real.sin ψ / bandWidth z + 1 / 2)
      else if 0 ≤ Real.sin ψ then 1 else 0 := by
  have hn : ‖(⟨R * Real.cos ψ, R * Real.sin ψ⟩ : ℂ)‖ = R := by
    rw [Complex.norm_eq_sqrt_sq_add_sq,
      show (R * Real.cos ψ) ^ 2 + (R * Real.sin ψ) ^ 2 = R ^ 2 by
        linear_combination R ^ 2 * Real.sin_sq_add_cos_sq ψ, Real.sqrt_sq hR.le]
  have hsine : sineArg ⟨R * Real.cos ψ, R * Real.sin ψ⟩ = Real.sin ψ := by
    rw [sineArg, hn]
    field_simp
  unfold potential
  simp only [hsine, mul_pos_iff_of_pos_left hR, mul_nonneg_iff_of_pos_left hR]

/-- The 1-form along a loop integrates to the increase of the potential over an interval on which
either the second coordinate has positive real part or the loop stays outside the band. -/
theorem potentialLift_sub_of_forall {c : ℝ → ℍ[ℝ]} (hc : IsHopfLoop c) {T : ℍ[ℝ] →L[ℝ] ℂ × ℂ}
    (hT : ∀ τ, T (c τ) ∈ twoCone) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ τ ∈ Set.Icc a b, 0 < (T (c τ)).2.re) :
    potentialLift T c b - potentialLift T c a = potential (T (c b)) - potential (T (c a)) := by
  have hd : ∀ τ ∈ Set.Icc a b,
      HasDerivAt (fun t => potentialLift T c t - potential (T (c t))) 0 τ := fun τ hτ => by
    have hp := (contDiffAt_potential (hT τ) (h τ hτ)).differentiableAt (by simp)
    have hf : HasFDerivAt potential (potentialForm (T (c τ))) (T (c τ)) := by
      rw [potentialForm, if_pos (h τ hτ)]
      exact hp.hasFDerivAt
    exact ((hasDerivAt_potentialLift hc hT τ).sub (hf.comp_hasDerivAt τ (T.hasFDerivAt.comp_hasDerivAt τ
      ((hc.contDiff.differentiable (by simp)) τ).hasDerivAt))).congr_deriv (sub_self _)
  have := constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) b ⟨hab, le_rfl⟩
  linarith

/-- The lift is constant over an interval that stays outside the band. -/
theorem potentialLift_eq_of_offBand {c : ℝ → ℍ[ℝ]} (hc : IsHopfLoop c)
    {T : ℍ[ℝ] →L[ℝ] ℂ × ℂ} (hT : ∀ τ, T (c τ) ∈ twoCone) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ τ ∈ Set.Icc a b, OffBand (T (c τ))) :
    potentialLift T c b = potentialLift T c a := by
  have hd : ∀ τ ∈ Set.Icc a b, HasDerivAt (potentialLift T c) 0 τ := fun τ hτ => by
    simpa [(eventually_potentialLift hc hT (h τ hτ)).self_of_nhds.1] using
      hasDerivAt_potentialLift hc hT τ
  exact constant_of_has_deriv_right_zero
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) b ⟨hab, le_rfl⟩

/-- A solution of the transport equation of the model around a meridian circle, started at `1`,
ends at the axis of the meridian or at its negative where `cos ψ ≥ 0`, and at `-j` where
`cos ψ ≤ 0`. -/
theorem transport_meridianLoop {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) {ψ : ℝ}
    (hψ : Real.cos ψ ≠ 1) {v : ℝ → ℍ[ℝ]} (hv0 : v 0 = 1)
    (hv : ∀ t, HasDerivAt v (-(alongCurve hopfModel (meridianLoop s ψ) t) * v t) t) :
    (0 ≤ Real.cos ψ → v (2 * π) = meridianAxis ψ ∨ v (2 * π) = -meridianAxis ψ) ∧
      (Real.cos ψ ≤ 0 → v (2 * π) = -imUnit 1) := by
  set c := meridianLoop s ψ with hcdef
  have hc : IsHopfLoop c := isHopfLoop_meridianLoop hs hψ
  have hT1 := fun τ => (hc.coord_mem τ).1
  have hT2 := fun τ => (hc.coord_mem τ).2
  have hR : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.2 (by nlinarith [hs.1, hs.2])
  set R := Real.sqrt (1 - s ^ 2)
  set z₁ : ℂ := ⟨R * Real.cos ψ, R * Real.sin ψ⟩ with hz₁def
  set b := bandWidth z₁ with hbdef
  have hz₁n : ‖z₁‖ = R := by
    rw [hz₁def, Complex.norm_eq_sqrt_sq_add_sq,
      show (R * Real.cos ψ) ^ 2 + (R * Real.sin ψ) ^ 2 = R ^ 2 by
        linear_combination R ^ 2 * Real.sin_sq_add_cos_sq ψ, Real.sqrt_sq hR.le]
  have hb : b = (1 - Real.cos ψ) / 4 := by
    rw [hbdef, bandWidth, hz₁n, hz₁def]
    field_simp
  have hb0 : 0 < b := by
    rw [hb]
    linarith [lt_of_le_of_ne (Real.cos_le_one ψ) hψ]
  have hb1 : b ≤ 1 / 2 := (bandWidth_mem z₁).2
  have hsinsq := Real.sin_sq_add_cos_sq ψ
  -- the angle of the band of the first piece
  set a := Real.arcsin b with hadef
  have hsa : Real.sin a = b := Real.sin_arcsin (by linarith) (by linarith)
  have ha0 : 0 < a := Real.arcsin_pos.2 hb0
  have ha1 : a < π / 2 := Real.arcsin_lt_pi_div_two.2 (by linarith)
  have hca : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha1⟩
  -- coordinates
  have e1 : ∀ τ, coordPair (c τ) = (z₁, ⟨s * -Real.cos τ, s * -Real.sin τ⟩) := fun τ => by
    rw [hcdef, coordPair_meridianLoop]
    simp
    rfl
  have e2 : ∀ τ, coordPairSwap (c τ) = (⟨s * -Real.cos τ, s * -Real.sin τ⟩, z₁) := fun τ => by
    rw [hcdef, coordPairSwap_meridianLoop]
    simp
    rfl
  have hflip : ∀ τ : ℝ, (⟨s * -Real.cos τ, s * -Real.sin τ⟩ : ℂ) =
      ⟨s * Real.cos (τ + π), s * Real.sin (τ + π)⟩ := fun τ => by
    rw [Real.cos_add_pi, Real.sin_add_pi]
  have hzn : ∀ τ : ℝ, ‖(⟨s * -Real.cos τ, s * -Real.sin τ⟩ : ℂ)‖ = s := fun τ => by
    rw [Complex.norm_eq_sqrt_sq_add_sq,
      show (s * -Real.cos τ) ^ 2 + (s * -Real.sin τ) ^ 2 = s ^ 2 by
        linear_combination s ^ 2 * Real.sin_sq_add_cos_sq τ, Real.sqrt_sq hs.1.le]
  have hsine : ∀ τ, sineArg (coordPair (c τ)).2 = -Real.sin τ := fun τ => by
    rw [e1, sineArg, hzn]
    have := hs.1.ne'
    field_simp
  have hsine2 : ∀ τ, sineArg (coordPairSwap (c τ)).2 = Real.sin ψ := fun τ => by
    rw [e2, sineArg, hz₁n]
    simp [hz₁def]
    field_simp
  have hbw2 : ∀ τ, bandWidth (coordPairSwap (c τ)).1 = (1 + Real.cos τ) / 4 := fun τ => by
    rw [e2, bandWidth, hzn]
    have := hs.1.ne'
    field_simp
    ring
  -- the first piece vanishes outside the band
  have hout : ∀ τ ∈ Set.Icc 0 (π - a) ∪ Set.Icc (π + a) (2 * π), OffBand (coordPair (c τ)) := by
    intro τ hτ
    by_cases hre : (coordPair (c τ)).2.re ≤ 0
    · exact Or.inl hre
    refine Or.inr ?_
    rw [hsine, e1]
    show b / 2 < |(-Real.sin τ)|
    have hcos : Real.cos τ < 0 := by
      rw [e1] at hre
      simp only [mul_neg, not_le, neg_pos] at hre
      exact (pos_iff_neg_of_mul_neg hre).1 hs.1
    have hgt : ∀ u, u ∈ Set.Icc a (π / 2) → b ≤ Real.sin u := fun u hu => by
      rw [← hsa]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hu.2 hu.1
    rw [abs_neg]
    rcases hτ with hτ | hτ
    · have hτ2 : π / 2 < τ := by
        by_contra hle
        exact absurd (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hτ.1], not_lt.1 hle⟩) hcos.not_ge
      have := hgt (π - τ) ⟨by linarith [hτ.2], by linarith⟩
      rw [Real.sin_pi_sub] at this
      linarith [le_abs_self (Real.sin τ)]
    · have hτ2 : τ < 3 * π / 2 := by
        by_contra hle
        have h1 := Real.cos_nonneg_of_mem_Icc (x := τ - 2 * π)
          ⟨by linarith [not_lt.1 hle], by linarith [hτ.2, Real.pi_pos]⟩
        rw [Real.cos_sub_two_pi] at h1
        exact absurd h1 hcos.not_ge
      have := hgt (τ - π) ⟨by linarith [hτ.1], by linarith⟩
      rw [Real.sin_sub_pi] at this
      linarith [neg_le_abs (Real.sin τ)]
  -- the second piece vanishes inside the band
  have hin : ∀ τ ∈ Set.Icc (π - a) (π + a), OffBand (coordPairSwap (c τ)) := by
    intro τ hτ
    by_cases hcψ : Real.cos ψ ≤ 0
    · refine Or.inl ?_
      rw [e2]
      exact mul_nonpos_of_nonneg_of_nonpos hR.le hcψ
    refine Or.inr ?_
    rw [hsine2, hbw2]
    have h1 : Real.cos a ≤ -Real.cos τ := by
      rw [← Real.cos_sub_pi, ← Real.cos_abs (τ - π)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
        (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    have h2 : 1 - Real.cos a ≤ b ^ 2 := by
      rw [← hsa]
      nlinarith [Real.sin_sq_add_cos_sq a, Real.cos_le_one a]
    have h3 : 1 - Real.cos ψ ≤ |Real.sin ψ| ^ 2 := by
      rw [sq_abs]
      nlinarith [Real.cos_le_one ψ]
    nlinarith [abs_nonneg (Real.sin ψ), Real.abs_sin_le_one ψ]
  have hzero : ∀ {T : ℍ[ℝ] →L[ℝ] ℂ × ℂ}, (∀ τ, T (c τ) ∈ twoCone) → ∀ τ, OffBand (T (c τ)) →
      potentialForm (T (c τ)) (T (deriv c τ)) = 0 := fun hT τ h => by
    rw [(eventually_potentialLift hc hT h).self_of_nhds.1]
    rfl
  have hstep2 : ∀ u w, u ≤ w → Set.Icc u w ⊆ Set.Icc 0 (π - a) ∪ Set.Icc (π + a) (2 * π) →
      v w = quarterTurn (imUnit 0) (potentialLift coordPairSwap c w -
        potentialLift coordPairSwap c u) * v u := fun u w huw hsub =>
    transport_step hc hv hT2 0 huw fun t ht => by
      rw [hc.alongCurve_hopfModel, hzero hT1 t (hout t (hsub ht)), mul_zero, zero_smul, zero_add]
  have hmid : v (π + a) = quarterTurn (imUnit 1) (potentialLift coordPair c (π + a) -
      potentialLift coordPair c (π - a)) * v (π - a) :=
    transport_step hc hv hT1 1 (by linarith) fun t ht => by
      rw [hc.alongCurve_hopfModel, hzero hT2 t (hin t ht), mul_zero, zero_smul, add_zero]
  -- the first piece makes one step
  have hone : potentialLift coordPair c (π + a) - potentialLift coordPair c (π - a) = 1 := by
    rw [potentialLift_sub_of_forall hc hT1 (by linarith) fun τ hτ => by
      rw [e1]
      refine mul_pos hs.1 (neg_pos.2 (Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_)) <;>
        linarith [hτ.1, hτ.2]]
    rw [e1, e1, hflip, hflip, potential_circle hs.1, potential_circle hs.1]
    have p1 : Real.sin (π - a + π) = -b := by rw [Real.sin_add_pi, Real.sin_pi_sub, hsa]
    have p2 : Real.sin (π + a + π) = b := by
      rw [Real.sin_add_pi, add_comm π a, Real.sin_add_pi, neg_neg, hsa]
    rw [p1, p2, abs_neg, abs_of_pos hb0, ← hbdef]
    simp [hb0.le, hb0]
  -- the second piece
  set D := potential (coordPairSwap (c 0)) with hDdef
  set n : ℝ := if 0 ≤ Real.sin ψ then 1 else 0 with hndef
  have hincr : ∀ u w, u ≤ w → potentialLift coordPairSwap c w - potentialLift coordPairSwap c u =
      potential (coordPairSwap (c w)) - potential (coordPairSwap (c u)) := fun u w huw => by
    by_cases hcψ : 0 < Real.cos ψ
    · exact potentialLift_sub_of_forall hc hT2 huw fun τ _ => by
        rw [e2]
        exact mul_pos hR hcψ
    · rw [potentialLift_eq_of_offBand hc hT2 huw fun τ _ => Or.inl <| by
        rw [e2]
        exact mul_nonpos_of_nonneg_of_nonpos hR.le (not_lt.1 hcψ), sub_self, e2, e2, hz₁def,
        potential_circle hR, potential_circle hR]
      simp [hcψ]
  have hband : ∀ τ ∈ Set.Icc (π - a) (π + a), potential (coordPairSwap (c τ)) = n := by
    intro τ hτ
    by_cases hcψ : Real.cos ψ ≤ 0
    · rw [e2, hz₁def, potential_circle hR, if_neg fun e => hcψ.not_gt e.1]
    · have h := hin τ hτ
      rcases h with h | h
      · rw [e2] at h
        exact absurd h (not_le.2 (mul_pos hR (not_le.1 hcψ)))
      · rw [(potential_eventuallyEq_of_bandWidth_lt (hT2 τ) h).self_of_nhds, e2, hndef]
        simp only [hz₁def, mul_nonneg_iff_of_pos_left hR]
  have hper : potential (coordPairSwap (c (2 * π))) = D := by rw [hc.periodic.eq]
  have hu : v (π - a) = quarterTurn (imUnit 0) (n - D) := by
    rw [hstep2 0 (π - a) (by linarith) Set.subset_union_left, hincr _ _ (by linarith),
      hband _ ⟨le_rfl, by linarith⟩, hv0, mul_one]
  have hend : v (2 * π) = quarterTurn (imUnit 0) (D - n) * (-imUnit 1) *
      quarterTurn (imUnit 0) (-(D - n)) := by
    rw [hstep2 (π + a) (2 * π) (by linarith) Set.subset_union_right, hincr _ _ (by linarith),
      hband _ ⟨by linarith, le_rfl⟩, hper, hmid, hone, hu, neg_sub, mul_assoc]
    congr 1
    simp [quarterTurn]
  rw [quarterTurn_conj_neg_imUnit_one] at hend
  refine ⟨fun hcψ => ?_, fun hcψ => ?_⟩
  · have hw : bandWidth (⟨s * -Real.cos 0, s * -Real.sin 0⟩ : ℂ) = 1 / 2 := by
      rw [bandWidth, hzn]
      have := hs.1.ne'
      simp
      field_simp
      ring
    have hD : D = Real.smoothTransition (2 * Real.sin ψ + 1 / 2) := by
      rw [hDdef, e2, hz₁def, potential_circle hR, hw]
      split_ifs with hA hi
      · congr 1
        ring
      · refine (Real.smoothTransition.one_of_one_le ?_).symm
        by_contra hlt
        rcases hcψ.lt_or_eq with hpos | hzero'
        · exact hA ⟨hpos, by rw [abs_of_nonneg hi]; linarith⟩
        · rw [← hzero'] at hsinsq
          nlinarith
      · refine (Real.smoothTransition.zero_of_nonpos ?_).symm
        by_contra hlt
        rcases hcψ.lt_or_eq with hpos | hzero'
        · exact hA ⟨hpos, by rw [abs_of_neg (not_le.1 hi)]; linarith⟩
        · rw [← hzero'] at hsinsq
          nlinarith
    have hn01 : n = 0 ∨ n = 1 := by
      rw [hndef]
      split_ifs <;> simp
    rcases hn01 with hn | hn
    · refine Or.inr ?_
      rw [hend, hn, sub_zero, hD, meridianAxis]
    · refine Or.inl ?_
      rw [hend, hn, hD, meridianAxis, mul_sub, mul_one, Real.cos_sub_pi, Real.sin_sub_pi]
      module
  · have hD : D = n := by
      rw [hDdef, hndef, e2, hz₁def, potential_circle hR]
      simp [hcψ.not_gt]
    rw [hend, hD, sub_self]
    simp

end SingularInstanton
