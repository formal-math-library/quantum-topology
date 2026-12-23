import Canon.Lemmas.FurtherProofs.CassonInequality.Profile

/-!
# The linear form of the partition functions is not constant

Let the partition functions of a triangulation be the values of a Laplace transform at a linear
form of the angles.  If they do not all vanish, the form is not constant on the fully balanced
shapes: otherwise the balanced deformations were isotropic for the symplectic form of the angles,
but they are too many.

## Main results

* `FurtherProofs.CassonInequality.Profile.exists_form_eq_one`
-/

noncomputable section

open Complex Filter QuantumTeichmuller
open QuantumTeichmuller.OrderedTriangulation
open scoped Real Topology

namespace FurtherProofs.CassonInequality

/-- Powers grow less than exponentials. -/
theorem exists_pow_le_exp {A d : ℝ} (hA : 0 ≤ A) (hd : 0 < d) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ v : ℝ, 0 ≤ v → (1 + v * A) ^ m ≤ C * Real.exp (d * v) := by
  refine ⟨(1 + A) ^ m * (Real.exp d * m.factorial / d ^ m), by positivity, fun v hv => ?_⟩
  have h := Real.pow_div_factorial_le_exp (d * (1 + v)) (by positivity) m
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at h
  have h1 : 1 + v * A ≤ (1 + A) * (1 + v) := by nlinarith
  calc (1 + v * A) ^ m ≤ ((1 + A) * (1 + v)) ^ m := pow_le_pow_left₀ (by positivity) h1 m
    _ = (1 + A) ^ m * (d ^ m * (1 + v) ^ m / d ^ m) := by rw [mul_pow]; field_simp
    _ ≤ (1 + A) ^ m * (Real.exp d * Real.exp (d * v) * m.factorial / d ^ m) := by gcongr
    _ = _ := by ring

variable {X : OrderedTriangulation} {b : ℂ} {Q : ℝ}

/-- The weights of a shape decay like any power. -/
theorem exists_norm_extWeight_le_of_shape (α : X.Shape) (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (m : ℕ) : ∃ N : X.Tet → ℝ, ∀ t, ∀ u x₀ : ℝ, ‖extWeight b Q (X.sign t) (α.angle t 0 / π)
      (α.angle t 2 / π) u x₀‖ ≤ N t * (1 + |u|) ^ (-(m : ℝ)) := by
  have h : ∀ t, ∃ C : ℝ, ∀ u x₀ : ℝ, ‖extWeight b Q (X.sign t) (α.angle t 0 / π)
      (α.angle t 2 / π) u x₀‖ ≤ C * (1 + |u|) ^ (-(m : ℝ)) := fun t => by
    have hπ := Real.pi_pos
    have hs := α.sum_angle t
    rw [Fin.sum_univ_three] at hs
    have h0 := α.angle_pos t 0
    have h1 := α.angle_pos t 1
    have h2 := α.angle_pos t 2
    set μ := min (α.angle t 0) (min (α.angle t 1) (α.angle t 2))
    have hμ : 0 < μ := lt_min h0 (lt_min h1 h2)
    obtain ⟨C, hC⟩ := exists_norm_extWeight_le hQ hb (div_pos hμ hπ) m
    refine ⟨C, hC (X.sign t) _ _ (by gcongr; exact min_le_left _ _)
      (by gcongr; exact (min_le_right _ _).trans (min_le_right _ _)) ?_⟩
    rw [← add_div, div_le_iff₀ hπ, sub_mul, div_mul_cancel₀ _ hπ.ne', one_mul]
    linarith [show μ ≤ α.angle t 1 from (min_le_right _ _).trans (min_le_left _ _)]
  choose N hN using h
  exact ⟨N, hN⟩

namespace Profile

variable {P : Profile X}

/-- The rate is linear in the deformation. -/
theorem rate_smul (α δ : X.Tet → Fin 3 → ℝ) (c : ℝ) : P.rate α (c • δ) = c * P.rate α δ := by
  have h : shapeRate X α (c • δ) = c * shapeRate X α δ := by
    simp only [shapeRate, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [rate, rate, h, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- **No exponential growth**: the rate vanishes on the deformations that preserve the linear form,
where the Laplace transform is not zero. -/
theorem rate_eq_zero (hX : X.IsNondegenerate) (hc : X.IsClosed) (hQ : 0 < Q)
    (hb : b + b⁻¹ = (Q : ℂ)) {α : X.Shape} (hα : α.IsFullyBalanced)
    (hne : laplace (P.wave b) Q (P.form α.angle) ≠ 0)
    {δ : X.Tet → Fin 3 → ℝ} (hδ : δ ∈ balancedSpace X) (h0 : P.form δ = 0) :
    P.rate α.angle δ = 0 := by
  obtain ⟨C, hC, h⟩ := exists_norm_laplace_le hX hc
  obtain ⟨N, hN⟩ := exists_norm_extWeight_le_of_shape α hQ hb X.decayExponent
  by_contra hr
  set κ := Q ^ 2 * |P.rate α.angle δ| with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨D, hD0, hD⟩ := exists_pow_le_exp (A := Q * ‖δ‖) (by positivity) (half_pos hκ0)
    X.decayExponent
  have hN0 : 0 ≤ ∏ t, N t := Finset.prod_nonneg fun t _ => by
    simpa using (norm_nonneg _).trans (hN t 0 0)
  have key : ∀ τ : ℝ, 0 ≤ τ → ‖laplace (P.wave b) Q (P.form α.angle)‖ ≤
      C * (∏ t, N t) * D * Real.exp (-(κ / 2 * τ)) := fun τ hτ => by
    obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℝ, |σ| = τ ∧ σ * P.rate α.angle δ = -(|P.rate α.angle δ| * τ) := by
      rcases lt_or_gt_of_ne hr with h1 | h1
      · exact ⟨τ, abs_of_nonneg hτ, by rw [abs_of_neg h1]; ring⟩
      · exact ⟨-τ, by rw [abs_neg, abs_of_nonneg hτ], by rw [abs_of_pos h1]; ring⟩
    have h1 := h P b Q hQ hb α hα δ hδ N hN σ
    rw [h0, ofReal_zero, mul_zero, zero_mul, add_zero, hσ', hσ] at h1
    refine h1.trans ?_
    have h2 := hD τ hτ
    rw [← mul_assoc] at h2
    have h3 : Q ^ 2 * -(|P.rate α.angle δ| * τ) = -(κ / 2 * τ) + -(κ / 2 * τ) := by
      rw [hκ]; ring
    rw [h3, Real.exp_add, mul_assoc (C * _), mul_assoc (C * _)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact h2
  have hlim : Tendsto (fun τ : ℝ => C * (∏ t, N t) * D * Real.exp (-(κ / 2 * τ))) atTop
      (𝓝 (C * (∏ t, N t) * D * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (half_pos hκ0))).const_mul _
  rw [mul_zero] at hlim
  exact hne (norm_le_zero_iff.1 (ge_of_tendsto hlim
    ((eventually_ge_atTop 0).mono fun τ hτ => key τ hτ)))

/-- The Laplace transform is continuous on the lines of shapes. -/
theorem eventually_laplace_ne_zero (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) {α : X.Shape}
    (hα : α.IsFullyBalanced) (hne : laplace (P.wave b) Q (P.form α.angle) ≠ 0)
    {δ : X.Tet → Fin 3 → ℝ} (hδ : δ ∈ balancedSpace X) :
    ∀ᶠ s : ℝ in 𝓝 0, laplace (P.wave b) Q (P.form (α.angle + s • δ) : ℝ) ≠ 0 := by
  rcases eq_or_ne (P.form δ) 0 with h0 | h0
  · simpa [h0] using hne
  obtain ⟨r, hr, hline⟩ := exists_isFullyBalanced_add hα hδ
  obtain ⟨β, hβ, hβe⟩ := hline (r / 2) (by rw [abs_of_pos (half_pos hr)]; linarith)
  obtain ⟨γ, hγ, hγe⟩ := hline (-(r / 2)) (by rw [abs_neg, abs_of_pos (half_pos hr)]; linarith)
  have i1 := (P.spec b Q hQ hb β hβ).1
  have i2 := (P.spec b Q hQ hb γ hγ).1
  rw [hβe, map_add, map_smul, smul_eq_mul] at i1
  rw [hγe, map_add, map_smul, smul_eq_mul] at i2
  have hd : DifferentiableAt ℂ (laplace (P.wave b) Q) (P.form α.angle) := by
    rcases lt_or_gt_of_ne h0 with h0 | h0
    · exact differentiableAt_laplace hQ i1 i2 (by rw [ofReal_re]; nlinarith)
        (by rw [ofReal_re]; nlinarith)
    · exact differentiableAt_laplace hQ i2 i1 (by rw [ofReal_re]; nlinarith)
        (by rw [ofReal_re]; nlinarith)
  have hcont : ContinuousAt
      (fun s : ℝ => laplace (P.wave b) Q (P.form (α.angle + s • δ) : ℝ)) 0 := by
    refine ContinuousAt.comp (g := laplace (P.wave b) Q)
      (f := fun s : ℝ => ((P.form (α.angle + s • δ) : ℝ) : ℂ)) ?_ ?_
    · simpa using hd.continuousAt
    · simp only [map_add, map_smul, smul_eq_mul]
      fun_prop
  exact hcont.eventually_ne (by simpa using hne)

/-- **The linear form is not constant** on the fully balanced shapes if the partition functions do
not all vanish.  A deformation that changes it has non-zero rates where the form has a given
value. -/
theorem exists_form_eq_one (hX : X.IsNondegenerate) (hc : X.IsClosed) [Nonempty X.Tet]
    (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) {α₀ : X.Shape} (hα₀ : α₀.IsFullyBalanced)
    (hne : laplace (P.wave b) Q (P.form α₀.angle) ≠ 0) :
    ∃ δ ∈ balancedSpace X, P.form δ = 1 ∧ ∀ α : X.Shape, α.IsFullyBalanced →
      ∃ β : X.Shape, β.IsFullyBalanced ∧ P.form β.angle = P.form α.angle ∧
        P.rate β.angle δ ≠ 0 := by
  obtain ⟨δ₁, hδ₁, δ, hδ, hl, hω⟩ := exists_angleForm_ne_zero (card_edge_eq hα₀) P.form
  have hanti : angleForm X δ δ₁ = -angleForm X δ₁ δ := by
    simp only [angleForm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  -- the rates along `δ₁` vanish near `α₀`
  have h1 : angleForm X δ δ₁ / (4 * π) + 2 * P.quad δ δ₁ = 0 := by
    obtain ⟨r, hr, hline⟩ := exists_isFullyBalanced_add hα₀ hδ
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
      (eventually_laplace_ne_zero hQ hb hα₀ hne hδ)
    have hs : 0 < min r ρ / 2 := by positivity
    obtain ⟨β, hβ, hβe⟩ := hline (min r ρ / 2) (by
      rw [abs_of_pos hs]; linarith [min_le_left r ρ, lt_min hr hρ])
    have h2 := hball (y := min r ρ / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs]; linarith [min_le_right r ρ, lt_min hr hρ])
    rw [← hβe] at h2
    have h3 := rate_eq_zero hX hc hQ hb hβ h2 hδ₁ hl
    rw [hβe, rate_add_smul, rate_eq_zero hX hc hQ hb hα₀ hne hδ₁ hl, zero_add] at h3
    exact (mul_eq_zero.1 h3).resolve_left hs.ne'
  have h2 : angleForm X δ₁ δ / (4 * π) + 2 * P.quad δ₁ δ ≠ 0 := by
    rw [P.quad_comm δ δ₁, hanti] at h1
    have hπ := Real.pi_pos
    intro h2
    refine hω ?_
    field_simp at h1 h2
    linarith
  have hform : P.form δ ≠ 0 := fun h0 => by
    obtain ⟨r, hr, hline⟩ := exists_isFullyBalanced_add hα₀ hδ₁
    obtain ⟨β, hβ, hβe⟩ := hline (r / 2) (by rw [abs_of_pos (half_pos hr)]; linarith)
    have h3 := rate_eq_zero (P := P) hX hc hQ hb hβ
      (by rwa [hβe, map_add, map_smul, hl, smul_zero, add_zero]) hδ h0
    rw [hβe, rate_add_smul, rate_eq_zero hX hc hQ hb hα₀ hne hδ h0, zero_add] at h3
    exact h2 ((mul_eq_zero.1 h3).resolve_left (half_pos hr).ne')
  refine ⟨(P.form δ)⁻¹ • δ, Submodule.smul_mem _ _ hδ, by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hform], fun α hα => ?_⟩
  have hscale : ∀ β : X.Shape, P.rate β.angle δ ≠ 0 → P.rate β.angle ((P.form δ)⁻¹ • δ) ≠ 0 :=
    fun β h => by rw [rate_smul]; exact mul_ne_zero (inv_ne_zero hform) h
  by_cases h : P.rate α.angle δ = 0
  · obtain ⟨r, hr, hline⟩ := exists_isFullyBalanced_add hα hδ₁
    obtain ⟨β, hβ, hβe⟩ := hline (r / 2) (by rw [abs_of_pos (half_pos hr)]; linarith)
    refine ⟨β, hβ, by rw [hβe, map_add, map_smul, hl, smul_zero, add_zero], hscale β ?_⟩
    rw [hβe, rate_add_smul, h, zero_add]
    exact mul_ne_zero (half_pos hr).ne' h2
  · exact ⟨α, hα, rfl, hscale α h⟩

end Profile

end FurtherProofs.CassonInequality

end
