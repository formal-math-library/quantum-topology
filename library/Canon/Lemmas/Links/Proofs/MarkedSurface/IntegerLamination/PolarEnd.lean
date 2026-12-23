import Canon.Bridge.Proofs.MullerSkein.Bracelet.Regular.Step
import Canon.Lemmas.Links.Proofs.MarkedSurface.IntegerLamination.Ray

/-!
# Ends of arcs at a marked point of the interior in polar coordinates

A smooth simple arc leaves a marked point of the interior with a velocity. So near the point it is
given by a smooth radius, which grows from zero with positive speed, and a smooth angle.

## Main definitions and statements

* `Published.Links.IntegerLamination.IsPolarEnd`: polar coordinates of an end.
* `Published.Links.IntegerLamination.exists_isPolarEnd`: every end has them.
* `Published.Links.IntegerLamination.IsPolarEnd.endVelocity_ne`: ends with different angles have
  different directions.
-/

noncomputable section

open Set Filter Real Canon.MarkedSurface
open scoped Manifold ContDiff Topology
open MarkedSurface (polarPoint)

namespace Published.Links.IntegerLamination

theorem planeToComplex_polarPlane (r θ : ℝ) :
    planeToComplex (polarPlane r θ) = polarPoint r (π / 2 - θ) := by
  apply Complex.ext
  · rw [planeToComplex_re, MarkedSurface.polarPoint_re, cos_pi_div_two_sub]
    rfl
  · rw [planeToComplex_im, MarkedSurface.polarPoint_im, sin_pi_div_two_sub]
    rfl

/-- **Polar coordinates of a regular germ in the plane.** -/
theorem exists_polarPlane_germ {w : ℝ → EuclideanSpace ℝ (Fin 2)} {ε : ℝ} (hε : 0 < ε)
    (hw : ContDiffOn ℝ ∞ w (Icc 0 ε)) (h0 : w 0 = 0) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (hd : HasDerivWithinAt w v (Icc 0 ε) 0) :
    ∃ ε' ∈ Ioc 0 ε, ∃ ρ θ : ℝ → ℝ, ContDiffOn ℝ ∞ ρ (Icc 0 ε') ∧ ContDiffOn ℝ ∞ θ (Icc 0 ε') ∧
      ρ 0 = 0 ∧ (∀ τ ∈ Icc 0 ε', 0 < derivWithin ρ (Icc 0 ε') τ) ∧ StrictMonoOn ρ (Icc 0 ε') ∧
      ∀ τ ∈ Icc 0 ε', w τ = polarPlane (ρ τ) (θ τ) := by
  set β := π / 2 - (planeToComplex v).arg with hβ
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (β * Complex.I))).comp
      planeToComplex.toContinuousLinearMap with hL
  have hLa : ∀ x, L x = Complex.exp (β * Complex.I) * planeToComplex x := fun x ↦ rfl
  have hLv : L v = ‖planeToComplex v‖ * Complex.I := by
    rw [hLa]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (planeToComplex v)]
    rw [mul_left_comm, ← Complex.exp_add, ← add_mul, hβ]
    push_cast
    rw [sub_add_cancel, Complex.exp_pi_div_two_mul_I]
  have hz : HasDerivWithinAt (fun τ ↦ L (w τ)) (L v) (Icc 0 ε) 0 :=
    L.hasFDerivAt.comp_hasDerivWithinAt 0 hd
  have hvn : 0 < ‖planeToComplex v‖ := norm_pos_iff.2 (by simpa using hv)
  have him : HasDerivWithinAt (fun τ ↦ (L (w τ)).im) ‖planeToComplex v‖ (Icc 0 ε) 0 := by
    have h1 : Complex.imCLM (L v) = ‖planeToComplex v‖ := by simp [hLv]
    exact h1 ▸ Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt 0 hz
  have hpos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < (L (w τ)).im := by
    have h1 := (hasDerivWithinAt_iff_tendsto_slope.1 him).eventually (lt_mem_nhds hvn)
    have h2 : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 ε \ {0}] 0 := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT hε]
      exact nhdsWithin_mono _ fun τ hτ ↦ ⟨⟨hτ.1.le, hτ.2⟩, hτ.1.ne'⟩
    filter_upwards [h2 h1, self_mem_nhdsWithin] with τ hτ hτ0
    rw [slope_def_field, h0, map_zero, Complex.zero_im, sub_zero, sub_zero] at hτ
    exact (div_pos_iff_of_pos_right hτ0).1 hτ
  obtain ⟨ε₁, hε₁, hpos⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hpos
  set ε₂ := min ε ε₁
  have hε₂ : 0 < ε₂ := lt_min hε hε₁
  have hsub : Icc 0 ε₂ ⊆ Icc 0 ε := Icc_subset_Icc_right (min_le_left _ _)
  have hd2 := (hz.mono hsub).derivWithin (uniqueDiffOn_Icc hε₂ 0 (left_mem_Icc.2 hε₂.le))
  obtain ⟨ε', hε', ρ, θ, hρ, hθ, hρ0, hρd, hρm, hpol, -⟩ := MarkedSurface.exists_polar_germ hε₂
    (z := fun τ ↦ L (w τ)) (L.contDiff.comp_contDiffOn (hw.mono hsub)) (by simp [h0])
    (by rw [hd2, hLv]; exact mul_ne_zero (by exact_mod_cast hvn.ne') Complex.I_ne_zero)
    fun τ hτ ↦ hpos ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
  refine ⟨ε', ⟨hε'.1, hε'.2.trans (min_le_left _ _)⟩, ρ, fun τ ↦ π / 2 + β - θ τ, hρ,
    contDiffOn_const.sub hθ, hρ0, hρd, hρm, fun τ hτ ↦ planeToComplex.injective ?_⟩
  have h1 := hpol τ hτ
  rw [hLa] at h1
  rw [planeToComplex_polarPlane, show π / 2 - (π / 2 + β - θ τ) = θ τ - β by ring]
  have h2 : polarPoint (ρ τ) (θ τ) = Complex.exp (β * Complex.I) * polarPoint (ρ τ) (θ τ - β) := by
    rw [MarkedSurface.polarPoint, MarkedSurface.polarPoint, mul_left_comm, ← Complex.exp_add,
      ← add_mul]
    push_cast
    rw [add_sub_cancel]
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (h1.trans h2)

variable {M : Canon.MarkedSurface} {Q : PunctureChart M}

/-- The curve `c` near the end `b` in polar coordinates about a marked point of the interior: the
radius `ρ` grows from `0` with positive speed. -/
structure IsPolarEnd (Q : PunctureChart M) (c : ℝ → M.carrier) (b : Bool) (ε : ℝ) (ρ θ : ℝ → ℝ) :
    Prop where
  /-- The window is short. -/
  window_mem : ε ∈ Ioc (0 : ℝ) (1 / 4)
  /-- The radius is smooth. -/
  contDiffOn_radius : ContDiffOn ℝ ∞ ρ (Icc 0 ε)
  /-- The angle is smooth. -/
  contDiffOn_angle : ContDiffOn ℝ ∞ θ (Icc 0 ε)
  /-- The curve starts at the marked point. -/
  radius_zero : ρ 0 = 0
  /-- The radius grows. -/
  derivWithin_pos : ∀ τ ∈ Icc 0 ε, 0 < derivWithin ρ (Icc 0 ε) τ
  /-- The points of the curve. -/
  eq_polar : ∀ τ ∈ Icc 0 ε, c (endInto b τ) = Q.polar (ρ τ) (θ τ)

/-- An end of a simple arc at a marked point of the interior has polar coordinates. -/
theorem exists_isPolarEnd {c : ℝ → M.carrier} (h : IsSimpleCurve M true c) {b : Bool}
    (hb : c (endParam b) = Q.toFun 0) : ∃ ε ρ θ, IsPolarEnd Q c b ε ρ θ := by
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun τ ↦ c (endInto b τ)) (Icc 0 1) :=
    h.contMDiffOn.comp (contDiff_endInto b).contMDiff.contMDiffOn fun τ hτ ↦ endInto_mem_Icc b hτ
  have h0 : c (endInto b 0) = Q.toFun 0 := by rw [endInto_zero, hb]
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhdsWithin_iff.1
    ((hc.continuousOn 0 (left_mem_Icc.2 zero_le_one)).preimage_mem_nhdsWithin
      (Q.isOpenMap.isOpen_range.mem_nhds (h0 ▸ mem_range_self 0)))
  set ε := min (d / 2) (1 / 4)
  have hε : 0 < ε := lt_min (half_pos hd) (by norm_num)
  have hε' : Icc 0 ε ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc_right ((min_le_right _ _).trans (by norm_num))
  have hsrc : ∀ τ ∈ Icc 0 ε, c (endInto b τ) ∈ range Q.toFun := fun τ hτ ↦ by
    refine hsub ⟨?_, hε' hτ⟩
    rw [mem_ball_zero_iff, norm_of_nonneg hτ.1]
    linarith [hτ.2.trans (min_le_left _ _)]
  have hend := endParam_mem_paramDomain b
  have hw : HasDerivWithinAt (fun τ ↦ Q.coords (c (endInto b τ)))
      ((bif b then (-1 : ℝ) else 1) • Q.coords.differential (c (endParam b))
        (curveVelocityWithin M true c (endParam b))) (Icc 0 ε) 0 := by
    have h1 := PlaneCoords.hasDerivWithinAt_comp (κ := Q.coords) h.contMDiffOn hend
      (hb ▸ mem_range_self 0)
    rw [← endInto_zero b] at h1 ⊢
    exact h1.scomp (0 : ℝ) (hasDerivWithinAt_endInto b (Icc 0 ε)) fun τ hτ ↦
      endInto_mem_Icc b (hε' hτ)
  obtain ⟨ε₁, hε₁, ρ, θ, hρ, hθ, hρ0, hρd, -, hpol⟩ := exists_polarPlane_germ hε
    (Q.coords.contMDiffOn_toFun.comp (hc.mono hε') hsrc).contDiffOn
    (by simp [hb]) (smul_ne_zero (by cases b <;> simp) fun h1 ↦ h.velocity_ne _ hend
      (Q.coords.injective_differential (hb ▸ mem_range_self 0) (h1.trans (map_zero _).symm))) hw
  refine ⟨ε₁, ρ, θ, ⟨hε₁.1, hε₁.2.trans (min_le_right _ _)⟩, hρ, hθ, hρ0, hρd, fun τ hτ ↦ ?_⟩
  rw [PunctureChart.polar, ← hpol τ hτ]
  exact (Q.coords.left_inv' (hsrc τ ⟨hτ.1, hτ.2.trans hε₁.2⟩)).symm

namespace IsPolarEnd

variable {c : ℝ → M.carrier} {b : Bool} {ε : ℝ} {ρ θ : ℝ → ℝ}

/-- Polar coordinates on a shorter window. -/
theorem mono (h : IsPolarEnd Q c b ε ρ θ) {ε' : ℝ} (hε' : ε' ∈ Ioc 0 ε) :
    IsPolarEnd Q c b ε' ρ θ := by
  have hsub : Icc 0 ε' ⊆ Icc 0 ε := Icc_subset_Icc_right hε'.2
  refine ⟨⟨hε'.1, hε'.2.trans h.window_mem.2⟩, h.contDiffOn_radius.mono hsub,
    h.contDiffOn_angle.mono hsub, h.radius_zero, fun τ hτ ↦ ?_, fun τ hτ ↦ h.eq_polar τ (hsub hτ)⟩
  rw [((h.contDiffOn_radius.differentiableOn (by simp) τ
    (hsub hτ)).hasDerivWithinAt.mono hsub).derivWithin (uniqueDiffOn_Icc hε'.1 τ hτ)]
  exact h.derivWithin_pos τ (hsub hτ)

/-- The radius is strictly increasing. -/
theorem strictMonoOn (h : IsPolarEnd Q c b ε ρ θ) : StrictMonoOn ρ (Icc 0 ε) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) h.contDiffOn_radius.continuousOn
    (fun τ hτ ↦ ((h.contDiffOn_radius.differentiableOn (by simp)) τ
      (interior_subset hτ)).hasDerivWithinAt.mono interior_subset)
    fun τ hτ ↦ h.derivWithin_pos τ (interior_subset hτ)

/-- Off the marked point the radius is positive. -/
theorem radius_pos (h : IsPolarEnd Q c b ε ρ θ) {τ : ℝ} (hτ : τ ∈ Ioc 0 ε) : 0 < ρ τ :=
  h.radius_zero ▸ h.strictMonoOn (left_mem_Icc.2 h.window_mem.1.le) (Ioc_subset_Icc_self hτ) hτ.1

/-- The curve in the coordinates of the plane has a velocity. -/
theorem exists_hasDerivWithinAt (h : IsPolarEnd Q c b ε ρ θ) {t : ℝ}
    (ht : endInto b t ∈ Ico 0 ε) : ∃ q : ℝ, HasDerivWithinAt (Q.coords ∘ c)
      ((bif b then (-1 : ℝ) else 1) • (polarPlane (derivWithin ρ (Icc 0 ε) (endInto b t))
        (θ (endInto b t)) + polarPlane (ρ (endInto b t) * q) (θ (endInto b t) + π / 2)))
      (Icc 0 1) t := by
  have ht' := Ico_subset_Icc_self ht
  refine ⟨derivWithin θ (Icc 0 ε) (endInto b t), ?_⟩
  have h1 := (hasDerivWithinAt_polarPlane
    ((h.contDiffOn_radius.differentiableOn (by simp)) _ ht').hasDerivWithinAt
    ((h.contDiffOn_angle.differentiableOn (by simp)) _ ht').hasDerivWithinAt).scomp t
    (hasDerivAt_endInto b t).hasDerivWithinAt (s := Icc (0 : ℝ) 1 ∩ endInto b ⁻¹' Icc 0 ε)
    fun s hs ↦ hs.2
  have he : ∀ s, endInto b s ∈ Icc 0 ε → (Q.coords ∘ c) s =
      polarPlane (ρ (endInto b s)) (θ (endInto b s)) := fun s hs ↦ by
    have h2 := h.eq_polar _ hs
    rw [endInto_endInto] at h2
    rw [Function.comp_apply, h2, PunctureChart.polar, PunctureChart.coords_toFun]
  exact (h1.congr (fun s hs ↦ he s hs.2) (he t ht')).mono_of_mem_nhdsWithin
    (IsShearAt.window_mem_nhdsWithin ht)

/-- The curve is smooth in its window. -/
theorem contMDiffWithinAt (h : IsPolarEnd Q c b ε ρ θ) {t : ℝ} (ht : endInto b t ∈ Ico 0 ε)
    (ht1 : t ∈ Icc (0 : ℝ) 1) : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (Icc 0 1) t := by
  have hin : ContDiffOn ℝ ∞ (endInto b) (Icc (0 : ℝ) 1 ∩ endInto b ⁻¹' Icc 0 ε) :=
    (contDiff_endInto b).contDiffOn
  have h1 := Q.contMDiff.comp_contMDiffOn ((contDiff_polarPlane contDiff_fst
    contDiff_snd).comp_contDiffOn ((h.contDiffOn_radius.comp hin fun s hs ↦ hs.2).prodMk
      (h.contDiffOn_angle.comp hin fun s hs ↦ hs.2))).contMDiffOn
  refine ((h1.congr fun s hs ↦ ?_) t ⟨ht1, Ico_subset_Icc_self ht⟩).mono_of_mem_nhdsWithin
    (IsShearAt.window_mem_nhdsWithin ht)
  have h2 := h.eq_polar _ hs.2
  rwa [endInto_endInto] at h2

/-- A smooth curve with polar coordinates has a velocity in the window. -/
theorem velocity_ne (h : IsPolarEnd Q c b ε ρ θ)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain true)) {t : ℝ} (ht : endInto b t ∈ Ico 0 ε)
    (ht1 : t ∈ Icc (0 : ℝ) 1) : curveVelocityWithin M true c t ≠ 0 := by
  obtain ⟨q, hq⟩ := h.exists_hasDerivWithinAt ht
  have h2 := h.eq_polar _ (Ico_subset_Icc_self ht)
  rw [endInto_endInto] at h2
  exact PlaneCoords.velocity_ne_zero (κ := Q.coords) (a := true) hc ht1 (h2 ▸ mem_range_self _) hq
    (smul_ne_zero (by cases b <;> simp) (polarPlane_velocity_ne_zero
      (.inl (h.derivWithin_pos _ (Ico_subset_Icc_self ht)).ne')))

/-- The direction of the end in the coordinates of the plane. -/
theorem differential_endVelocity (h : IsPolarEnd Q c b ε ρ θ)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain true)) :
    Q.coords.differential (Q.toFun 0) (endVelocity M c b) =
      polarPlane (derivWithin ρ (Icc 0 ε) 0) (θ 0) := by
  have h0 : endInto b (endParam b) = 0 := by cases b <;> simp [endInto, endParam]
  have hend : c (endParam b) = Q.toFun 0 := by
    rw [← endInto_zero, h.eq_polar 0 (left_mem_Icc.2 h.window_mem.1.le), h.radius_zero,
      PunctureChart.polar_zero]
  obtain ⟨q, hq⟩ := h.exists_hasDerivWithinAt (t := endParam b)
    (by rw [h0]; exact left_mem_Ico.2 h.window_mem.1)
  have hv := PlaneCoords.differential_velocity_eq (κ := Q.coords) hc (endParam_mem_paramDomain b)
    (hend ▸ mem_range_self _) hq
  rw [hend, h0, h.radius_zero, zero_mul, polarPlane_zero, add_zero] at hv
  rw [endVelocity, map_smul, hv, smul_smul]
  cases b <;> simp

/-- Ends with different angles have different directions. -/
theorem endVelocity_ne (h : IsPolarEnd Q c b ε ρ θ)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain true)) {c' : ℝ → M.carrier} {b' : Bool}
    {ε' : ℝ} {ρ' θ' : ℝ → ℝ} (h' : IsPolarEnd Q c' b' ε' ρ' θ')
    (hc' : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c' (paramDomain true))
    (hθ : ∀ k : ℤ, θ' 0 ≠ θ 0 + k * (2 * π)) {r : ℝ} (hr : 0 < r) :
    endVelocity M c b ≠ r • endVelocity M c' b' := fun e ↦ by
  have h1 := congrArg (Q.coords.differential (Q.toFun 0)) e
  rw [map_smul, h.differential_endVelocity hc, h'.differential_endVelocity hc',
    smul_polarPlane] at h1
  obtain ⟨-, k, hk⟩ := (polarPlane_eq_iff
    (h.derivWithin_pos 0 (left_mem_Icc.2 h.window_mem.1.le))
    (mul_pos hr (h'.derivWithin_pos 0 (left_mem_Icc.2 h'.window_mem.1.le))).le).1 h1
  exact hθ k hk

end IsPolarEnd

end Published.Links.IntegerLamination
