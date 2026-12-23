import Canon.Manifold3.SteinFillable
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Potentials of strictly plurisubharmonic functions

Near a point where a smooth function on a complex surface is strictly plurisubharmonic, it is a
strictly convex function plus the real part of a holomorphic function, in a suitable complex chart.

* `FurtherProofs.ContactClass.exists_differentiable_re_eq`: the part of a real quadratic form on
  a complex space that changes its sign under multiplication by `i` is the real part of a
  holomorphic function.
* `FurtherProofs.ContactClass.exists_potentialChart`: the chart.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Manifold3

namespace FurtherProofs.ContactClass

/-- The part of a real quadratic form on a complex vector space that changes its sign under
multiplication by `i` is the real part of a holomorphic function. -/
theorem exists_differentiable_re_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (B : E →L[ℝ] E →L[ℝ] ℝ) :
    ∃ h : E → ℂ, Differentiable ℂ h ∧
      ∀ y, (h y).re = B y y - B (Complex.I • y) (Complex.I • y) := by
  have hsmul (c : ℂ) (v : E) : c • v = c.re • v + c.im • (Complex.I • v) := by
    conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul]
    rfl
  have hII (v : E) : Complex.I • Complex.I • v = -v := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  let Q : E →ₗ[ℂ] E →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ
    (fun v w => ⟨B v w - B (Complex.I • v) (Complex.I • w),
      -(B (Complex.I • v) w + B v (Complex.I • w))⟩)
    (fun v v' w => by apply Complex.ext <;> simp <;> ring)
    (fun c v w => by
      apply Complex.ext <;> simp [hsmul c, hII, smul_comm Complex.I] <;> ring)
    (fun v w w' => by apply Complex.ext <;> simp <;> ring)
    (fun c v w => by
      apply Complex.ext <;> simp [hsmul c, hII, smul_comm Complex.I] <;> ring)
  refine ⟨fun y => Q.toContinuousBilinearMap y y, by fun_prop, fun y => rfl⟩

/-- If the second derivative of a twice continuously differentiable function is positive definite
at a point, it is bounded below by a positive multiple of the square of the norm near the point. -/
theorem exists_le_fderiv_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {a : E} (hf : ContDiffAt ℝ 2 f a)
    (hpos : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) a v v) :
    ∃ l > 0, ∀ᶠ y in 𝓝 a, ∀ v, l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) y v v := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨l, hl, hle⟩ := (isCompact_sphere (0 : E) 1).exists_forall_le' (a := 0)
    (f := fun v => fderiv ℝ (fderiv ℝ f) a v v) (by fun_prop)
    fun v hv => hpos v (ne_zero_of_mem_unit_sphere ⟨v, hv⟩)
  have hcont := tendsto_iff_norm_sub_tendsto_zero.1
    ((hf.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuousAt
  refine ⟨l / 2, half_pos hl, ?_⟩
  filter_upwards [hcont.eventually_lt_const (half_pos hl)] with y hy v
  have h1 : l * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) a v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have h := hle (‖v‖⁻¹ • v) (by simp [norm_smul, hv])
    simp only [map_smul, smul_apply, smul_eq_mul] at h
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    calc l * ‖v‖ ^ 2 ≤ (‖v‖⁻¹ * (‖v‖⁻¹ * fderiv ℝ (fderiv ℝ f) a v v)) * ‖v‖ ^ 2 := by gcongr
      _ = fderiv ℝ (fderiv ℝ f) a v v := by field_simp
  have h2 := (fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) a).le_opNorm₂ v v
  have h3 : ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) a‖ * ‖v‖ * ‖v‖ ≤
      l / 2 * ‖v‖ * ‖v‖ := by gcongr
  have h4 := (abs_le.1 (h2.trans h3)).1
  simp only [sub_apply] at h4
  linarith [sq ‖v‖, mul_assoc (l / 2) ‖v‖ ‖v‖]

/-- The derivative of `y ↦ c • f (c • y)` is `c ^ 2` times that of `f`. -/
theorem fderiv_smul_comp_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (c : ℝ) (x : E) :
    fderiv ℝ (fun y => c • f (c • y)) x = c • c • fderiv ℝ f (c • x) := by
  change fderiv ℝ (c • fun y => f (c • y)) x = _
  rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul]

/-- **Potentials.**  Near a point where `ρ` is strictly plurisubharmonic there is a complex chart in
which `ρ` differs from a strictly convex function by the real part of a holomorphic function. -/
theorem exists_potentialChart {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] {ρ : V → ℝ} (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) {x : V}
    (hx : IsSteinFillable.IsStrictlyPlurisubharmonicAt ρ x) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ × ℂ) ω V, x ∈ φ.source ∧ φ x = 0 ∧
      closedBall (0 : ℂ × ℂ) 4 ⊆ φ.target ∧ ∃ h : ℂ × ℂ → ℂ, Differentiable ℂ h ∧ ∃ l > 0,
        ∀ b ∈ closedBall (0 : ℂ × ℂ) 4, ∀ v : ℂ × ℂ, l * ‖v‖ ^ 2 ≤
          fderiv ℝ (fderiv ℝ fun b => ρ (φ.symm b) - 2 * (h b).re) b v v := by
  set e := chartAt (ℂ × ℂ) x
  set a := e x
  have hxe : x ∈ e.source := mem_chart_source _ x
  obtain ⟨r, hr⟩ : ∃ r : ℂ × ℂ → ℝ, r = ρ ∘ e.symm := ⟨_, rfl⟩
  have hr2 : ContDiffAt ℝ 2 r a := by
    have h := (contMDiffAt_iff.1 (hρ x)).2
    simp only [mfld_simps] at h
    exact hr ▸ (contDiffWithinAt_univ.1 h).of_le ENat.LEInfty.out
  obtain ⟨B, hB⟩ : ∃ B, B = fderiv ℝ (fderiv ℝ r) a := ⟨_, rfl⟩
  have hBpos : ∀ v : ℂ × ℂ, v ≠ 0 → 0 < B v v + B (Complex.I • v) (Complex.I • v) := by
    rw [hB, hr]
    exact hx
  obtain ⟨k, hk, hkre⟩ := exists_differentiable_re_eq B
  -- the strictly convex function near the origin
  let J : ℂ × ℂ →L[ℝ] ℂ × ℂ := Complex.I • ContinuousLinearMap.id ℝ (ℂ × ℂ)
  obtain ⟨T, hT⟩ : ∃ T : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ, ∀ v, T v v = (k v).re / 4 := by
    refine ⟨(4⁻¹ : ℝ) • (B - B.bilinearComp J J), fun v => ?_⟩
    simp only [J, hkre, smul_apply, sub_apply, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  let G : ℂ × ℂ → ℝ := fun y => r (a + y) - T y y
  have hra : Tendsto (fun y => a + y) (𝓝 0) (𝓝 a) :=
    (continuous_const_add a).tendsto' 0 a (add_zero a)
  have hG2 : ContDiffAt ℝ 2 G 0 := by
    refine ContDiffAt.sub ?_ (by fun_prop)
    exact ContDiffAt.comp (g := r) (0 : ℂ × ℂ) (by rwa [add_zero]) (by fun_prop)
  have hG1 : fderiv ℝ G =ᶠ[𝓝 0] fun y => fderiv ℝ r (a + y) - (T + T.flip) y := by
    filter_upwards [hra.eventually (hr2.eventually (by simp))] with y hy
    have h1 : HasFDerivAt (fun y => r (a + y)) (fderiv ℝ r (a + y)) y :=
      (hasFDerivAt_comp_add_left a).2 (hy.differentiableAt two_ne_zero).hasFDerivAt
    refine (h1.sub (T.hasFDerivAt.clm_apply (hasFDerivAt_id y))).fderiv.trans ?_
    simp
  have hGpos : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ G) 0 v v := fun v hv => by
    have h1 : HasFDerivAt (fun y => fderiv ℝ r (a + y)) B 0 :=
      (hasFDerivAt_comp_add_left a).2 (by
        rw [add_zero, hB]
        exact ((hr2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt)
    have h2 : fderiv ℝ (fderiv ℝ G) 0 = B - (T + T.flip) :=
      hG1.fderiv_eq.trans (h1.sub (T + T.flip).hasFDerivAt).fderiv
    have := hBpos v hv
    simp only [h2, sub_apply, add_apply, ContinuousLinearMap.flip_apply, hT, hkre]
    linarith
  obtain ⟨l, hl, hev⟩ := exists_le_fderiv_fderiv hG2 hGpos
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hev.and (hra.eventually (e.open_target.mem_nhds (e.map_source hxe))))
  have hmem {b : ℂ × ℂ} (hb : b ∈ closedBall (0 : ℂ × ℂ) 4) :
      (ε / 8) • b ∈ ball (0 : ℂ × ℂ) ε := by
    rw [mem_closedBall_zero_iff] at hb
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    nlinarith
  have ht : ε / 8 ≠ 0 := by positivity
  let σ : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) :=
    (Homeomorph.addLeft (-a)).trans (Homeomorph.smulOfNeZero (ε / 8)⁻¹ (inv_ne_zero ht))
  have hσ (b : ℂ × ℂ) : σ.symm b = a + (ε / 8) • b := by simp [σ, Homeomorph.addLeft_symm]
  refine ⟨e.transHomeomorph σ, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, hxe,
    ?_, fun b hb => ?_, fun b => 8⁻¹ * k ((ε / 8) • b), ?_, (ε / 8) ^ 2 * l, by positivity,
    fun b hb v => ?_⟩
  · have h1 : ContDiff ℂ ω σ := (contDiff_const.add contDiff_id).const_smul ((ε / 8)⁻¹)
    exact h1.contMDiff.comp_contMDiffOn (contMDiffOn_chart (x := x))
  · have h1 : ContDiff ℂ ω σ.symm := by
      rw [funext hσ]
      exact contDiff_const.add (contDiff_id.const_smul _)
    exact (contMDiffOn_chart_symm (x := x)).comp h1.contMDiff.contMDiffOn fun b hb => hb
  · change σ a = 0
    simp [σ]
  · change σ.symm b ∈ e.target
    rw [hσ]
    exact (hball _ (hmem hb)).2
  · have h1 : Differentiable ℂ fun b => k ((ε / 8) • b) :=
      hk.comp (differentiable_id.const_smul (ε / 8))
    exact h1.const_mul _
  · have h1 : (fun b => ρ ((e.transHomeomorph σ).symm b) - 2 * (8⁻¹ * k ((ε / 8) • b)).re) =
        fun b => G ((ε / 8) • b) := by
      funext b
      simp only [G, hT, hr, ← hσ]
      have h2 : (8⁻¹ * k ((ε / 8) • b)).re = 8⁻¹ * (k ((ε / 8) • b)).re := by simp
      have h3 : (e.transHomeomorph σ).symm b = e.symm (σ.symm b) := rfl
      rw [h2, h3, Function.comp_apply]
      ring
    have h2 : fderiv ℝ (fun b => G ((ε / 8) • b)) =
        fun b => (ε / 8) • fderiv ℝ G ((ε / 8) • b) := funext fun b => fderiv_comp_smul _
    rw [h1, h2, fderiv_smul_comp_smul (fderiv ℝ G), mul_assoc, sq, mul_assoc]
    simp only [smul_apply, smul_eq_mul]
    gcongr
    exact (hball _ (hmem hb)).1 v

end FurtherProofs.ContactClass
