/-
Continuity of scalings towards `i` of continuous fields of structures.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.FieldOperators
import Canon.Lemmas.FloerAnalysis.Stab.CayleyTransform

/-!
# Scalings of continuous fields

The scalings `Jσ` towards `i` of a structure `J` with deviation `μ` satisfy
`(Jσ + i) (1 + σ μ) = 2 i`.  So where they are bounded and close to `i` for one small positive
parameter, uniformly in the point, the deviations and the inverses that scaling needs are bounded,
the closure of the values stays where scaling is continuous, and a uniformly continuous family of
structures has uniformly continuous scalings.

## Main results

* `FloerTheory.RectangleSigns.exists_scaling_bounds`: the bounds.
* `FloerTheory.RectangleSigns.isFieldContinuous_scaled`: the continuity.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis
open scoped Topology

noncomputable section

namespace FloerTheory.RectangleSigns

/-- Where the inverses of units are bounded the units stay units in the closure. -/
theorem isUnit_of_mem_closure {R : Type*} [NormedRing R] [CompleteSpace R] {S : Set R} {N : ℝ}
    (hS : ∀ a ∈ S, IsUnit a ∧ ‖Ring.inverse a‖ ≤ N) {b : R} (hb : b ∈ closure S) : IsUnit b := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact isUnit_of_subsingleton b
  obtain ⟨a, ha, hab⟩ := Metric.mem_closure_iff.1 hb (|N| + 1)⁻¹ (by positivity)
  obtain ⟨⟨u, rfl⟩, hN⟩ := hS a ha
  rw [Ring.inverse_unit] at hN
  refine ⟨u.ofNearby b ?_, rfl⟩
  rw [← dist_eq_norm]
  exact hab.trans_le (inv_anti₀ (norm_pos_iff.2 (Units.ne_zero _))
    (hN.trans ((le_abs_self N).trans (le_add_of_nonneg_right zero_le_one))))

variable {d : ℕ}

/-- The multiplication by `i` is an isometry. -/
theorem norm_scaling_mulI_apply (v : Fin d → ℂ) : ‖Scaling.mulI (Fin d → ℂ) v‖ = ‖v‖ := by
  show ‖Complex.I • v‖ = _
  rw [norm_smul, Complex.norm_I, one_mul]

/-- The scaled structure plus `i` times `1 + σ μ` is `2 i`. -/
theorem scaleToI_add_mul {J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hJ : J * J = -1)
    (hu : IsUnit (J + Scaling.mulI (Fin d → ℂ))) {σ : ℝ}
    (hσ : IsUnit (1 + σ • Scaling.deviation J)) :
    (Scaling.scaleToI σ J + Scaling.mulI (Fin d → ℂ)) * (1 + σ • Scaling.deviation J) =
      (2 : ℝ) • Scaling.mulI (Fin d → ℂ) := by
  rw [add_mul, Scaling.scaleToI, Scaling.ofDeviation, mul_assoc, Ring.inverse_mul_cancel _ hσ,
    mul_one, add_mul, mul_add, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
    Scaling.mulI_mul_deviation hJ hu]
  module

/-- **The bounds.** A bound on the scalings and their closeness to `i` at one parameter bound the
deviation and the inverses that scaling needs. -/
theorem exists_scaling_bounds {J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hJ : J * J = -1)
    (hu : IsUnit (J + Scaling.mulI (Fin d → ℂ)))
    (hs : ∀ σ ∈ Icc (0 : ℝ) 1, IsUnit (1 + σ • Scaling.deviation J)) {B σ₀ : ℝ}
    (hB : ∀ σ ∈ Icc (0 : ℝ) 1, ‖Scaling.scaleToI σ J‖ ≤ B) (hσ₀ : 0 < σ₀) (hσ₁ : σ₀ ≤ 1)
    (hclose : ‖Scaling.scaleToI σ₀ J - Scaling.mulI (Fin d → ℂ)‖ ≤ 1) :
    ‖J‖ ≤ B ∧ ‖Ring.inverse (J + Scaling.mulI (Fin d → ℂ))‖ ≤ (1 + 3 / σ₀) ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, ‖Ring.inverse (1 + σ • Scaling.deviation J)‖ ≤ B + 1 := by
  set I := Scaling.mulI (Fin d → ℂ) with hI
  set μ := Scaling.deviation J
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hB0 : 0 ≤ B := (ContinuousLinearMap.opNorm_nonneg _).trans (hB 1 hone)
  have half : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ w, (2 : ℝ) * ‖w‖ =
      ‖(Scaling.scaleToI σ J + I) ((1 + σ • μ) w)‖ := fun σ hσ w => by
    rw [← mul_apply_eq_comp, scaleToI_add_mul hJ hu (hs σ hσ), smul_apply, norm_smul,
      norm_scaling_mulI_apply]
    norm_num
  have hμ : ∀ w, ‖μ w‖ ≤ 3 / σ₀ * ‖w‖ := fun w => by
    set v := (1 + σ₀ • μ) w
    have h1 := half σ₀ ⟨hσ₀.le, hσ₁⟩ w
    have e : (Scaling.scaleToI σ₀ J + I) v =
        (Scaling.scaleToI σ₀ J - I) v + (2 : ℝ) • I v := by
      simp only [add_apply, sub_apply]
      module
    rw [e] at h1
    have h2 : ‖(2 : ℝ) • I v‖ = 2 * ‖v‖ := by
      rw [norm_smul, hI, norm_scaling_mulI_apply]; norm_num
    have h3 : ‖(Scaling.scaleToI σ₀ J - I) v‖ ≤ ‖v‖ :=
      ((Scaling.scaleToI σ₀ J - I).le_opNorm v).trans
        (mul_le_of_le_one_left (norm_nonneg _) hclose)
    have hv : ‖v‖ ≤ 2 * ‖w‖ := by
      have := norm_sub_le ((Scaling.scaleToI σ₀ J - I) v + (2 : ℝ) • I v)
        ((Scaling.scaleToI σ₀ J - I) v)
      rw [add_sub_cancel_left, h2, ← h1] at this
      linarith
    have e₂ : σ₀ • μ w = v - w := by simp [v]
    rw [div_mul_eq_mul_div, le_div_iff₀ hσ₀, mul_comm,
      ← abs_of_pos hσ₀, ← Real.norm_eq_abs, ← norm_smul, e₂]
    linarith [norm_sub_le v w]
  refine ⟨by simpa [Scaling.scaleToI_one hJ hu] using hB 1 hone, ?_, fun σ hσ => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    obtain ⟨w, hw⟩ : ∃ w, (1 + (1 : ℝ) • μ) w = Ring.inverse (J + I) v :=
      (ContinuousLinearMap.isUnit_iff_bijective.1 (hs 1 hone)).2 _
    have h1 := half 1 hone w
    rw [Scaling.scaleToI_one hJ hu, hw, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu,
      one_apply_eq_self] at h1
    rw [← hw, one_smul, add_apply, one_apply_eq_self]
    refine ((norm_add_le w (μ w)).trans (add_le_add le_rfl (hμ w))).trans ?_
    rw [← h1, add_mul, one_mul]
    nlinarith [mul_nonneg (div_nonneg (zero_le_three (α := ℝ)) hσ₀.le) (norm_nonneg w),
      norm_nonneg w]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h1 := half σ hσ (Ring.inverse (1 + σ • μ) v)
    rw [← mul_apply_eq_comp (1 + σ • μ), Ring.mul_inverse_cancel _ (hs σ hσ),
      one_apply_eq_self] at h1
    have h2 : ‖(Scaling.scaleToI σ J + I) v‖ ≤ (B + 1) * ‖v‖ := by
      rw [add_apply, add_mul, one_mul]
      exact (norm_add_le _ _).trans (add_le_add ((Scaling.scaleToI σ J).le_of_opNorm_le (hB σ hσ) v)
        (le_of_eq (norm_scaling_mulI_apply v)))
    nlinarith [norm_nonneg (Ring.inverse (1 + σ • μ) v)]

/-- Scaling towards `i` is continuous where it is defined. -/
theorem continuousAt_scaleToI {M : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℝ}
    (hu : IsUnit (M + Scaling.mulI (Fin d → ℂ)))
    (hs : IsUnit (1 + σ • Scaling.deviation M)) :
    ContinuousAt (fun q : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => Scaling.scaleToI q.1 q.2)
      (σ, M) := by
  have h1 := ((Scaling.contDiffAt_deviation (n := 1) hu).continuousAt.comp
    (f := Prod.snd) (x := (σ, M)) continuousAt_snd)
  exact (Scaling.contDiffAt_ofDeviation (n := 1) hs).continuousAt.comp
    (f := fun q : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => q.1 • Scaling.deviation q.2)
    (continuousAt_fst.smul h1)

/-- The closure of a set of structures whose scalings are bounded and, at one parameter, close to
`i` is compact and scaling is defined on it. -/
theorem isCompact_closure_scaling {S : Set ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))}
    (hu : ∀ M ∈ S, M * M = -1 ∧ IsUnit (M + Scaling.mulI (Fin d → ℂ)) ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, IsUnit (1 + σ • Scaling.deviation M))
    {B σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : σ₀ ≤ 1)
    (hb : ∀ M ∈ S, (∀ σ ∈ Icc (0 : ℝ) 1, ‖Scaling.scaleToI σ M‖ ≤ B) ∧
      ‖Scaling.scaleToI σ₀ M - Scaling.mulI (Fin d → ℂ)‖ ≤ 1) :
    IsCompact (closure S) ∧ ∀ M ∈ closure S, IsUnit (M + Scaling.mulI (Fin d → ℂ)) ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, IsUnit (1 + σ • Scaling.deviation M) := by
  have hS : ∀ M ∈ S, ‖M‖ ≤ B ∧
      ‖Ring.inverse (M + Scaling.mulI (Fin d → ℂ))‖ ≤ 1 + 3 / σ₀ ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, ‖Ring.inverse (1 + σ • Scaling.deviation M)‖ ≤ B + 1 := fun M hM =>
    exists_scaling_bounds (hu M hM).1 (hu M hM).2.1 (hu M hM).2.2 (hb M hM).1 hσ₀ hσ₁ (hb M hM).2
  have hadd : ∀ M ∈ closure S, IsUnit (M + Scaling.mulI (Fin d → ℂ)) := fun M hM =>
    isUnit_of_mem_closure (S := (· + Scaling.mulI (Fin d → ℂ)) '' S)
      (by rintro _ ⟨a, ha, rfl⟩; exact ⟨(hu a ha).2.1, (hS a ha).2.1⟩)
      (mem_closure_image (continuous_add_const _).continuousAt hM)
  refine ⟨((isBounded_closedBall (x := 0) (r := B)).subset
    fun M hM => mem_closedBall_zero_iff.2 (hS M hM).1).isCompact_closure,
    fun M hM => ⟨hadd M hM, fun σ hσ => ?_⟩⟩
  refine isUnit_of_mem_closure (S := (fun M => 1 + σ • Scaling.deviation M) '' S)
    (by rintro _ ⟨a, ha, rfl⟩; exact ⟨(hu a ha).2.2 σ hσ, (hS a ha).2.2 σ hσ⟩)
    (mem_closure_image (f := fun M => 1 + σ • Scaling.deviation M) ?_ hM)
  exact continuousAt_const.add
    ((Scaling.contDiffAt_deviation (n := 1) (hadd M hM)).continuousAt.const_smul σ)

/-- **The scalings of a continuous field of structures** are continuous in the parameter and the
scaling. -/
theorem isFieldContinuous_scaled {Z : Type*} [TopologicalSpace Z] {K : Set Z}
    {F : Z → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hF : IsFieldContinuous F K)
    (hu : ∀ z ∈ K, ∀ x ∈ interior strip, F z x * F z x = -1 ∧
      IsUnit (F z x + Scaling.mulI (Fin d → ℂ)) ∧
      ∀ σ ∈ Icc (0 : ℝ) 1, IsUnit (1 + σ • Scaling.deviation (F z x)))
    (hb : ∀ z ∈ K, ∃ B σ₀ : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 ∧ ∀ x ∈ interior strip,
      (∀ σ ∈ Icc (0 : ℝ) 1, ‖Scaling.scaleToI σ (F z x)‖ ≤ B) ∧
        ‖Scaling.scaleToI σ₀ (F z x) - Scaling.mulI (Fin d → ℂ)‖ ≤ 1) :
    IsFieldContinuous (fun (q : Z × ℝ) x => Scaling.scaleToI q.2 (F q.1 x))
      (K ×ˢ Icc (0 : ℝ) 1) := by
  rintro ⟨z₀, σ₁⟩ ⟨hz₀, hσ₁⟩ ε hε
  obtain ⟨B, σ₀, hσ₀, hσ₀', hBσ⟩ := hb z₀ hz₀
  set S := F z₀ '' interior strip with hS
  obtain ⟨hcpt, hcl⟩ := isCompact_closure_scaling (S := S)
    (by rintro M ⟨x, hx, rfl⟩; exact hu z₀ hz₀ x hx) hσ₀ hσ₀'
    (by rintro M ⟨x, hx, rfl⟩; exact hBσ x hx)
  obtain ⟨η, hη, hη'⟩ := Metric.mem_uniformity_dist.1 ((isCompact_Icc.prod hcpt)
    |>.uniformContinuousAt_of_continuousAt
      (fun q : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => Scaling.scaleToI q.1 q.2)
      (fun q hq => continuousAt_scaleToI (hcl _ hq.2).1 ((hcl _ hq.2).2 _ hq.1))
      (Metric.dist_mem_uniformity hε))
  have hev₁ : ∀ᶠ q : Z × ℝ in 𝓝[K ×ˢ Icc (0 : ℝ) 1] (z₀, σ₁),
      ∀ x ∈ interior strip, ‖F q.1 x - F z₀ x‖ ≤ η / 2 :=
    (continuousOn_fst (z₀, σ₁) (mk_mem_prod hz₀ hσ₁)).tendsto_nhdsWithin (fun q hq => hq.1)
      |>.eventually (hF z₀ hz₀ (η / 2) (half_pos hη))
  filter_upwards [hev₁, nhdsWithin_le_nhds (continuousAt_snd.preimage_mem_nhds
    (x := (z₀, σ₁)) (Metric.ball_mem_nhds σ₁ hη))] with q hq hqσ x hx
  have hd : dist (σ₁, F z₀ x) (q.2, F q.1 x) < η := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨by rw [dist_comm]; exact hqσ, ?_⟩
    rw [dist_comm, dist_eq_norm]
    linarith [hq x hx]
  have h := hη' hd ⟨hσ₁, subset_closure ⟨x, hx, rfl⟩⟩
  rw [← dist_eq_norm, dist_comm]
  exact h.le

end FloerTheory.RectangleSigns

end
