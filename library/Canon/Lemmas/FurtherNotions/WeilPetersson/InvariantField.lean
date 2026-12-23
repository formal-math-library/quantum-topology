import Canon.Lemmas.FurtherNotions.WeilPetersson.Bound
import Canon.Lemmas.FurtherNotions.WeilPetersson.Stokes

/-!
# Invariant vector fields are orthogonal to quadratic differentials

A vector field on the upper half-plane that is invariant under the deck transformations of a
hyperbolic surface of finite area is a vector field on the surface.  If it is bounded for the metric
of the Riemann sphere, with a bounded Beltrami differential `μ`, then `∫ μ φ = 0` for every
holomorphic quadratic differential `φ`: the deformation is trivial.

## Main results

* `FurtherNotions.WeilPetersson.exists_bound_mul`: the product of the vector field and a quadratic
  differential is bounded.
* `FurtherNotions.WeilPetersson.integral_beltrami_mul_eq_zero`: the orthogonality.
-/

open MeasureTheory UpperHalfPlane Teichmuller Filter
open scoped MatrixGroups Topology ComplexConjugate ModularForm Pointwise

namespace FurtherNotions.WeilPetersson

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {p : ℍ → S} {ι : S → Sbar}
  {g n : ℕ} {W : ℍ → ℂ}

/-- A vector field that is bounded for the metric of the Riemann sphere is so in every
coordinate. -/
theorem exists_norm_slash_le {C : ℝ} (hW : ∀ z : ℍ, ‖W z‖ ≤ C * (1 + ‖(z : ℂ)‖ ^ 2))
    (c : SL(2, ℝ)) : ∃ K : ℝ, ∀ z : ℍ,
      ‖(W ∣[(-2 : ℤ)] (c : GL (Fin 2) ℝ)) z‖ ≤ K * (1 + ‖(z : ℂ)‖ ^ 2) := by
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hW I)
    exact nonneg_of_mul_nonneg_left h (by positivity)
  have hlin : ∀ (a b : ℝ) (z : ℂ), ‖a * z + b‖ ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) * (1 + ‖z‖ ^ 2) :=
    fun a b z => by
    have h := norm_add_le (a * z) (b : ℂ)
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h
    calc ‖a * z + b‖ ^ 2 ≤ (|a| * ‖z‖ + |b|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ ≤ 2 * (|a| ^ 2 + |b| ^ 2) * (1 + ‖z‖ ^ 2) := by
        nlinarith [sq_nonneg (|a| * ‖z‖ - |b|), sq_nonneg (|b| * ‖z‖), sq_nonneg |a|]
      _ = _ := by rw [sq_abs, sq_abs]
  refine ⟨C * (2 * (c 1 0 ^ 2 + c 1 1 ^ 2) + 2 * (c 0 0 ^ 2 + c 0 1 ^ 2)), fun z => ?_⟩
  have hd : (denom c z : ℂ) = c 1 0 * z + c 1 1 := rfl
  rw [slash_coe_apply, neg_neg, zpow_ofNat, norm_mul, norm_pow]
  calc ‖W (c • z)‖ * ‖denom c z‖ ^ 2 ≤ C * (1 + ‖((c • z : ℍ) : ℂ)‖ ^ 2) * ‖denom c z‖ ^ 2 := by
        gcongr
        exact hW _
    _ = C * (‖denom c z‖ ^ 2 + ‖((c • z : ℍ) : ℂ) * denom c z‖ ^ 2) := by
        rw [norm_mul]
        ring
    _ ≤ C * (2 * (c 1 0 ^ 2 + c 1 1 ^ 2) * (1 + ‖(z : ℂ)‖ ^ 2) +
          2 * (c 0 0 ^ 2 + c 0 1 ^ 2) * (1 + ‖(z : ℂ)‖ ^ 2)) := by
        rw [coe_smul_mul_denom, hd]
        gcongr <;> exact hlin _ _ _
    _ = _ := by ring

/-- The norm of a one-form in the coordinate of `c`. -/
theorem norm_mul_im_smul (f : ℍ → ℂ) (c : SL(2, ℝ)) (z : ℍ) :
    ‖f (c • z)‖ * (c • z).im = ‖(f ∣[(2 : ℤ)] (c : GL (Fin 2) ℝ)) z‖ * z.im := by
  have h := congrArg norm (im_smul_mul_denom c z)
  have h0 := norm_pos_iff.2 (denom_ne_zero (c : GL (Fin 2) ℝ) z)
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (c • z).im_pos.le, Real.norm_of_nonneg z.im_pos.le] at h
  rw [slash_coe_apply, zpow_neg, zpow_ofNat, norm_mul, norm_inv, norm_pow, ← h]
  field_simp

/-- The product of a vector field and a quadratic differential in the coordinate of `c`. -/
theorem mul_slash_coe (W φ : ℍ → ℂ) (c : SL(2, ℝ)) :
    (fun z => W z * φ z) ∣[(2 : ℤ)] (c : GL (Fin 2) ℝ) = fun z =>
      (W ∣[(-2 : ℤ)] (c : GL (Fin 2) ℝ)) z * (φ ∣[(4 : ℤ)] (c : GL (Fin 2) ℝ)) z := by
  funext z
  have h0 := denom_ne_zero (c : GL (Fin 2) ℝ) z
  simp only [slash_coe_apply]
  rw [neg_neg, zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
  field_simp

/-- A function with the period `1` takes all its values in a vertical strip. -/
theorem exists_mem_strip {F : ℍ → ℝ} (hF : ∀ z, F (trans 1 • z) = F z) (w : ℍ) :
    ∃ u : ℍ, F u = F w ∧ u.im = w.im ∧ |u.re| ≤ 1 := by
  have hper : Function.Periodic (fun t : ℝ => F (trans (t - w.re) • w)) 1 := fun t => by
    change F (trans (t + 1 - w.re) • w) = F (trans (t - w.re) • w)
    rw [← hF (trans (t - w.re) • w), ← mul_smul, ← trans_add]
    congr 3
    ring
  obtain ⟨t, ht, h⟩ := hper.exists_mem_Ico₀ one_pos w.re
  refine ⟨trans (t - w.re) • w, ?_, trans_smul_im _ _, ?_⟩
  · rw [← h, sub_self, trans_zero, one_smul]
  · have h1 : (trans (t - w.re) • w).re = t := by
      have := congrArg Complex.re (trans_smul_coe (t - w.re) w)
      simpa using this
    rw [h1, abs_of_nonneg ht.1]
    exact ht.2.le

/-- **The product of an invariant vector field and a quadratic differential** is bounded for the
hyperbolic metric. -/
theorem exists_bound_mul (hp : IsFiniteAreaUniformization p) (hι : Surface.IsPuncturedSurface ι g n)
    (hWc : Continuous W) {C : ℝ} (hW : ∀ z : ℍ, ‖W z‖ ≤ C * (1 + ‖(z : ℂ)‖ ^ 2))
    (hinv : ∀ γ ∈ deckGroup p, W ∣[(-2 : ℤ)] (γ : GL (Fin 2) ℝ) = W)
    (φ : QuadraticDifferential p) : ∃ K, ∀ z : ℍ, ‖W z * φ z‖ * z.im ≤ K := by
  obtain ⟨Δ, hΔ⟩ := hp.1
  have hu := isUniformization_deckGroup hΔ
  have := discreteTopology_map_deckGroup hΔ
  have hφ : Continuous φ := φ.holo'.continuous
  have hF : ∀ γ ∈ deckGroup p, ∀ z, ‖W (γ • z) * φ (γ • z)‖ * (γ • z).im =
      ‖W z * φ z‖ * z.im := fun γ hγ z => by
    have h := norm_mul_im_smul (fun z => W z * φ z) γ z
    rwa [mul_slash_coe, hinv γ hγ, SlashInvariantFormClass.slash_action_eq φ _
      (Subgroup.mem_map_of_mem _ hγ)] at h
  refine exists_bound_of_horoball hu hι ((hWc.mul hφ).norm.mul UpperHalfPlane.continuous_im) hF
    fun v hv => ?_
  obtain ⟨c, hc⟩ := hu.exists_isCuspChart hι (sheet_spec hΔ).1 (sheet_spec hΔ).2.image_eq
    (volume_sheet_lt_top hp) hv
  have := Fact.mk (isCusp_infty_of_isCuspChart hc)
  obtain ⟨a, ha, hO⟩ := CuspFormClass.exp_decay_atImInfty' (CuspForm.translate φ
    (c : GL (Fin 2) ℝ))
  obtain ⟨K, hK⟩ := exists_norm_slash_le hW c
  obtain ⟨M, hM⟩ := hO.bound
  obtain ⟨Y₁, hY₁⟩ := (atImInfty_mem _).1 hM
  obtain ⟨Y₂, hY₂⟩ := (eventually_atTop.1
    ((isLittleO_pow_exp_pos_mul_atTop 3 ha).bound one_pos))
  refine ⟨c, hc, max 1 (max Y₁ Y₂), 3 * K * M, fun z hz => ?_⟩
  -- the point may be taken in a strip
  obtain ⟨γ, hγ, hγc⟩ := hc.exists_trans
  obtain ⟨u, hu1, hu2, hu3⟩ := exists_mem_strip
    (F := fun w => ‖W (c • w) * φ (c • w)‖ * (c • w).im)
    (fun w => by rw [← hγc]; exact hF γ hγ _) (c⁻¹ • z)
  rw [smul_inv_smul] at hu1
  have hz' : max 1 (max Y₁ Y₂) < u.im := hu2.symm ▸ hz
  have hy1 : 1 < u.im := (le_max_left _ _).trans_lt hz'
  have hd1 := hY₁ u ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hz')).le
  have hd2 := hY₂ u.im ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hz')).le
  rw [← hu1, norm_mul_im_smul (fun z => W z * φ z), mul_slash_coe, norm_mul]
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hK u)) (by positivity)
  have hu : ‖(u : ℂ)‖ ^ 2 ≤ 1 + u.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, coe_re, coe_im]
    nlinarith [sq_abs u.re, abs_nonneg u.re]
  have h0 : 1 + ‖(u : ℂ)‖ ^ 2 ≤ 3 * u.im ^ 2 := by nlinarith
  have h1 : ‖(W ∣[(-2 : ℤ)] (c : GL (Fin 2) ℝ)) u‖ ≤ K * (3 * u.im ^ 2) :=
    (hK u).trans (mul_le_mul_of_nonneg_left h0 hK0)
  have h2 : ‖(⇑φ ∣[(4 : ℤ)] (c : GL (Fin 2) ℝ)) u‖ ≤ M * Real.exp (-a * u.im) :=
    hd1.trans_eq (by rw [Real.norm_of_nonneg (Real.exp_pos _).le])
  have h3 : u.im ^ 3 ≤ Real.exp (a * u.im) := by
    simpa [abs_of_pos u.im_pos] using hd2
  have hM0 : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h2) (Real.exp_pos _)
  calc _ ≤ K * (3 * u.im ^ 2) * (M * Real.exp (-a * u.im)) * u.im := by
        gcongr
    _ = 3 * K * M * (u.im ^ 3 * Real.exp (-a * u.im)) := by ring
    _ ≤ 3 * K * M * (Real.exp (a * u.im) * Real.exp (-a * u.im)) := by gcongr
    _ = 3 * K * M := by rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]

/-- **Invariant vector fields are orthogonal to quadratic differentials.** -/
theorem integral_beltrami_mul_eq_zero (hp : IsFiniteAreaUniformization p)
    (hι : Surface.IsPuncturedSurface ι g n)
    (hWd : ContDiffOn ℝ 1 (W ∘ ofComplex) {z | 0 < z.im})
    (hW : ∃ C : ℝ, ∀ z : ℍ, ‖beltrami W z‖ ≤ C ∧ ‖W z‖ ≤ C * (1 + ‖(z : ℂ)‖ ^ 2))
    (hinv : ∀ γ ∈ deckGroup p, W ∣[(-2 : ℤ)] (γ : GL (Fin 2) ℝ) = W)
    (φ : QuadraticDifferential p) : ∫ z in sheet p, beltrami W z * φ z * z.im ^ 2 = 0 := by
  obtain ⟨C, hC⟩ := hW
  have hWc : Continuous W :=
    (hWd.continuousOn.comp_continuous continuous_coe fun z => z.im_pos).congr (comp_ofComplex W)
  obtain ⟨K₁, hK₁⟩ := exists_bound_mul hp hι hWc (fun z => (hC z).2) hinv φ
  obtain ⟨K₂, hK₂⟩ := exists_bound hp hι φ
  have hφ := UpperHalfPlane.mdifferentiable_iff.1 φ.holo'
  change DifferentiableOn ℂ (φ ∘ ofComplex) {z | 0 < z.im} at hφ
  have hbel : ∀ z, beltrami (fun z => W z * φ z) z = beltrami W z * φ z := fun z => by
    have h := hφ.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
    rw [beltrami_mul ((hWd.contDiffAt
      (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).differentiableAt one_ne_zero)
      (h.restrictScalars ℝ), beltrami_eq_zero h]
    ring
  have h := integral_sheet_beltrami_eq_zero (f := fun z => W z * φ z) (C := max K₁ (C * K₂)) hp
    (hWd.mul ((hφ.contDiffOn isOpen_upperHalfPlaneSet).restrict_scalars ℝ)) (fun γ hγ => ?_)
    fun z => ⟨(hK₁ z).trans (le_max_left _ _), ?_⟩
  · simpa only [hbel] using h
  · rw [mul_slash_coe, hinv γ hγ, SlashInvariantFormClass.slash_action_eq φ _
      (Subgroup.mem_map_of_mem _ hγ)]
  · rw [hbel, norm_mul, mul_assoc]
    exact (mul_le_mul (hC z).1 (hK₂ z) (by positivity) ((norm_nonneg _).trans (hC z).1)).trans
      (le_max_right _ _)

end FurtherNotions.WeilPetersson
