/-
A knot bounded by an embedded disc that meets the sphere transversally is slice.
-/
import Canon.Knot.SliceKnot
import Canon.Lemmas.Knot.AdaptedSliceChart
import Canon.Lemmas.Surface.DiscType
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Discs in the ball

A smooth embedded disc in the four-ball with boundary a knot of the sphere, inside the open ball
off its boundary and with its outward radial derivative pointing out of the ball, is a slice
surface of genus zero.

## Main results

* `isSurface_image_closedBall`: such a disc is a slice surface.
* `isSlice_of_image_sphere`, `isSlice_of_disc`: its boundary is a slice knot.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology InnerProductSpace

namespace Knot.SliceDisc

/-- An injective linear map of the plane into `ℝ⁴` is completed by a map of the plane. -/
theorem exists_complement {A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)} (hA : Injective A) :
    ∃ B : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4),
      ∀ (h : ℂ) (w : ℝ × ℝ), A h + B w = 0 → h = 0 ∧ w = 0 := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (A : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).range
  have hrank : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ q := by
    have h := Submodule.finrank_add_eq_of_isCompl hq
    rw [LinearMap.finrank_range_of_inj hA, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin] at h
    simp only [Module.finrank_prod, Module.finrank_self]
    omega
  let e : (ℝ × ℝ) ≃L[ℝ] q := ContinuousLinearEquiv.ofFinrankEq hrank
  refine ⟨q.subtypeL.comp (e : (ℝ × ℝ) →L[ℝ] q), fun h w hw => ?_⟩
  have hmem : A h ∈ (A : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).range ⊓ q := by
    refine ⟨⟨h, rfl⟩, ?_⟩
    have : A h = -((e w : q) : EuclideanSpace ℝ (Fin 4)) := eq_neg_of_add_eq_zero_left hw
    rw [this]
    exact q.neg_mem (e w).2
  rw [hq.inf_eq_bot, Submodule.mem_bot] at hmem
  refine ⟨hA (by rw [hmem, map_zero]), ?_⟩
  rw [hmem, zero_add] at hw
  exact e.injective (by rw [map_zero]; exact Subtype.ext hw)

/-- The point `z₀ (1 - y₀) e^{i y₁}` of the plane. -/
noncomputable def polar (z₀ : ℂ) (y : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  z₀ * ((1 - y 0 : ℝ) : ℂ) * Complex.exp ((y 1 : ℂ) * Complex.I)

/-- The polar parametrisation is smooth. -/
theorem contDiff_polar (z₀ : ℂ) : ContDiff ℝ ∞ (polar z₀) := by
  have h0 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => ((1 - y 0 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_piLp_apply 2))
  have h1 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => ((y 1 : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply 2)).mul contDiff_const
  exact (contDiff_const.mul h0).mul h1.cexp

/-- The modulus of the polar point is `‖z₀‖ |1 - y₀|`. -/
theorem norm_polar (z₀ : ℂ) (y : EuclideanSpace ℝ (Fin 4)) :
    ‖polar z₀ y‖ = ‖z₀‖ * |1 - y 0| := by
  rw [polar, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The derivative of the polar parametrisation at the origin. -/
theorem fderiv_polar_zero (z₀ : ℂ) (h : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (polar z₀) 0 h = z₀ * (-(h 0 : ℂ) + (h 1 : ℂ) * Complex.I) := by
  have hl : HasDerivAt (fun t : ℝ => t • h) h 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const h
  have h1 : HasDerivAt (fun t : ℝ => polar z₀ (t • h)) (fderiv ℝ (polar z₀) 0 h) 0 :=
    (((contDiff_polar z₀).differentiable (by simp)) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
      (by simp)
  have h2 : HasDerivAt (fun t : ℝ => z₀ * ((1 - t * h 0 : ℝ) : ℂ) *
      Complex.exp (((t * h 1 : ℝ) : ℂ) * Complex.I))
      (z₀ * (-(h 0 : ℂ) + (h 1 : ℂ) * Complex.I)) 0 := by
    have ha : HasDerivAt (fun t : ℝ => ((1 - t * h 0 : ℝ) : ℂ)) (-(h 0 : ℂ)) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const (h 0)).const_sub 1).ofReal_comp
      simpa using this
    have hb : HasDerivAt (fun t : ℝ => ((t * h 1 : ℝ) : ℂ) * Complex.I)
        ((h 1 : ℂ) * Complex.I) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const (h 1)).ofReal_comp).mul_const Complex.I
      simpa using this
    refine ((ha.const_mul z₀).mul hb.cexp).congr_deriv ?_
    simp
    ring
  refine h1.unique (h2.congr_of_eventuallyEq (.of_eq (funext fun t => ?_)))
  simp [polar]

/-- The points of a compact embedded disc near one of its points come from nearby parameters. -/
theorem exists_nhds_param {D : ℂ → EuclideanSpace ℝ (Fin 4)} (hc : ContinuousOn D (closedBall 0 1))
    (hinj : InjOn D (closedBall 0 1)) {z₀ : ℂ} (hz₀ : z₀ ∈ closedBall (0 : ℂ) 1) {U : Set ℂ}
    (hU : U ∈ 𝓝 z₀) :
    ∃ N ∈ 𝓝 (D z₀), ∀ x ∈ D '' closedBall 0 1 ∩ N, ∃ z ∈ U ∩ closedBall 0 1, D z = x := by
  refine ⟨(D '' (closedBall 0 1 \ interior U))ᶜ,
    (((isCompact_closedBall 0 1).diff isOpen_interior).image_of_continuousOn
      (hc.mono sdiff_subset)).isClosed.isOpen_compl.mem_nhds ?_, ?_⟩
  · rintro ⟨z, hz, e⟩
    exact hz.2 (hinj hz.1 hz₀ e ▸ mem_interior_iff_mem_nhds.2 hU)
  · rintro _ ⟨⟨z, hz, rfl⟩, hN⟩
    exact ⟨z, ⟨interior_subset (not_not.1 fun h => hN ⟨z, ⟨hz, h⟩, rfl⟩), hz⟩, rfl⟩

variable {D : ℂ → EuclideanSpace ℝ (Fin 4)} {U : Set ℂ}

/-- An adapted chart at a point inside the ball. -/
theorem exists_chart_inside (hU : IsOpen U) (hUD : closedBall (0 : ℂ) 1 ⊆ U)
    (hD : ContDiffOn ℝ ∞ D U) (hinj : InjOn D (closedBall 0 1))
    (hSB : D '' closedBall 0 1 ⊆ closedBall 0 1) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1)
    (hin : ‖D z₀‖ < 1) (hd : Injective (fderiv ℝ D z₀)) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      D z₀ ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ D '' closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  have hz₀U : z₀ ∈ U := hUD (mem_closedBall_zero_iff.2 hz₀.le)
  obtain ⟨B, hB⟩ := exists_complement hd
  let P : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 4)) +
      (EuclideanSpace.proj (1 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).smulRight Complex.I
  let Q : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (2 : Fin 4)).prod (EuclideanSpace.proj (3 : Fin 4))
  have hP : ∀ y, P y = (y 0 : ℂ) + (y 1 : ℝ) • Complex.I := fun y => rfl
  have hQ : ∀ y, Q y = (y 2, y 3) := fun y => rfl
  set y₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1 with hy₀
  let Γ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun y => D (z₀ + P (y - y₀)) + B (Q y)
  have hc : Continuous fun y : EuclideanSpace ℝ (Fin 4) => z₀ + P (y - y₀) := by fun_prop
  set V := (fun y : EuclideanSpace ℝ (Fin 4) => z₀ + P (y - y₀)) ⁻¹' (U ∩ ball 0 1) with hV
  have hVo : IsOpen V := (hU.inter isOpen_ball).preimage hc
  have hyV : y₀ ∈ V := by simp [V, hz₀U, hz₀]
  have hΓ : ContDiffOn ℝ ∞ Γ V :=
    (hD.comp (contDiff_const.add (P.contDiff.comp (contDiff_id.sub contDiff_const))).contDiffOn
      fun y hy => hy.1).add (B.contDiff.comp Q.contDiff).contDiffOn
  have hd' : HasFDerivAt Γ ((fderiv ℝ D z₀).comp P + B.comp Q) y₀ := by
    refine HasFDerivAt.add ?_ (B.comp Q).hasFDerivAt
    have h1 : HasFDerivAt D (fderiv ℝ D z₀) (z₀ + P (y₀ - y₀)) := by
      rw [sub_self, map_zero, add_zero]
      exact ((hD.contDiffAt (hU.mem_nhds hz₀U)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun y => z₀ + P (y - y₀)) P y₀ :=
      ((P.hasFDerivAt (x := y₀)).const_add (z₀ - P y₀)).congr_of_eventuallyEq
        (.of_eq (funext fun y => by rw [map_sub]; abel))
    exact HasFDerivAt.comp (f := fun y => z₀ + P (y - y₀)) y₀ h1 h2
  have hinjA : Injective ((fderiv ℝ D z₀).comp P + B.comp Q) := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    obtain ⟨hp, hq⟩ := hB _ _ hh
    replace hp : (h 0 : ℂ) + (h 1 : ℝ) • Complex.I = 0 := hp
    rw [Complex.ext_iff] at hp
    replace hq : ((h 2, h 3) : ℝ × ℝ) = 0 := hq
    rw [Prod.mk_eq_zero] at hq
    simp at hp
    ext i
    fin_cases i
    exacts [hp.1, hp.2, hq.1, hq.2]
  have hΓ0 : Γ y₀ = D z₀ := by
    have hQ0 : Q y₀ = 0 := by simp [hQ, y₀]
    simp [Γ, hQ0]
  have key := Capping.exists_chart_of_coords hVo hyV hΓ
    (A := ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hinjA)
      (LinearMap.range_eq_top.2 ((LinearMap.injective_iff_surjective).1 hinjA)))
    (hd'.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)) hSB ?_ ?_ ?_
  · rwa [hΓ0] at key
  · have e1 : ∀ᶠ y in 𝓝 y₀, ‖Γ y‖ < 1 :=
      (hΓ.continuousOn.continuousAt (hVo.mem_nhds hyV)).norm.eventually_lt continuousAt_const
        (by rwa [hΓ0])
    have e2 : ∀ᶠ y in 𝓝 y₀, 0 < y 0 :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _) |>.continuousAt.eventually
        (lt_mem_nhds (by simp [y₀]))
    filter_upwards [e1, e2] with y h1 h2
    exact ⟨fun _ => h2.le, fun _ => mem_closedBall_zero_iff.2 h1.le⟩
  · filter_upwards [hVo.mem_nhds hyV] with y hy _ h2 h3
    refine ⟨_, ball_subset_closedBall hy.2, ?_⟩
    have hQy : Q y = 0 := by simp [hQ, h2, h3]
    simp [Γ, hQy]
  · intro N hN
    let toY : ℂ → EuclideanSpace ℝ (Fin 4) := fun z => !₂[1 + (z - z₀).re, (z - z₀).im, 0, 0]
    have htc : Continuous toY := by fun_prop
    have hty : toY z₀ = y₀ := by
      ext i
      fin_cases i <;> simp [toY, y₀]
    obtain ⟨W, hW, hWS⟩ := exists_nhds_param (hD.continuousOn.mono hUD) hinj
      (mem_closedBall_zero_iff.2 hz₀.le) (htc.continuousAt.preimage_mem_nhds (hty ▸ hN))
    refine ⟨W, by rwa [hΓ0], fun x hx => ?_⟩
    obtain ⟨z, ⟨hzN, -⟩, rfl⟩ := hWS x hx
    refine ⟨toY z, hzN, by simp [toY], by simp [toY], ?_⟩
    have h1 : Q (toY z) = 0 := by simp [hQ, toY]
    have h2 : z₀ + P (toY z - y₀) = z := by
      rw [hP]
      apply Complex.ext <;> simp [toY, y₀]
    show D (z₀ + P (toY z - y₀)) + B (Q (toY z)) = D z
    rw [h1, h2, map_zero, add_zero]

/-- An adapted chart at a point of the boundary circle. -/
theorem exists_chart_boundary (hU : IsOpen U) (hUD : closedBall (0 : ℂ) 1 ⊆ U)
    (hD : ContDiffOn ℝ ∞ D U) (hinj : InjOn D (closedBall 0 1))
    (hSB : D '' closedBall 0 1 ⊆ closedBall 0 1) {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1)
    (hon : ‖D z₀‖ = 1) (hbd : ∀ z, ‖z‖ = 1 → ‖D z‖ = 1) (hd : Injective (fderiv ℝ D z₀))
    (hout : 0 < ⟪D z₀, fderiv ℝ D z₀ z₀⟫_ℝ) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      D z₀ ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ D '' closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  have hz₀U : z₀ ∈ U := hUD (mem_closedBall_zero_iff.2 hz₀.le)
  have hDat : ∀ z ∈ U, HasFDerivAt D (fderiv ℝ D z) z := fun z hz =>
    ((hD.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  set x₀ := D z₀ with hx₀
  set A := fderiv ℝ D z₀ with hA
  -- a complement tangent to the sphere
  obtain ⟨B₀, hB₀⟩ := exists_complement hd
  let c : ℝ × ℝ →L[ℝ] ℝ := (⟪x₀, A z₀⟫_ℝ)⁻¹ • (innerSL ℝ x₀).comp B₀
  let B : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) := B₀ - c.smulRight (A z₀)
  have hBperp : ∀ w, ⟪x₀, B w⟫_ℝ = 0 := fun w => by
    simp [B, c, inner_sub_right, real_inner_smul_right]
    field_simp
    ring
  have hB : ∀ (h : ℂ) (w : ℝ × ℝ), A h + B w = 0 → h = 0 ∧ w = 0 := by
    intro h w hw
    have e : A (h - c w • z₀) + B₀ w = 0 := by
      rw [map_sub, map_smul, ← hw]
      simp [B]
      abel
    obtain ⟨h1, h2⟩ := hB₀ _ _ e
    subst h2
    simpa using h1
  let Q : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (2 : Fin 4)).prod (EuclideanSpace.proj (3 : Fin 4))
  have hQ : ∀ y, Q y = (y 2, y 3) := fun y => rfl
  -- the coordinates
  let v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun y => D (polar z₀ y) + B (Q y)
  let s : EuclideanSpace ℝ (Fin 4) → ℝ := fun y => ‖D (polar z₀ y)‖ * ‖v y‖⁻¹
  let Γ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun y => s y • v y
  have hp0 : polar z₀ 0 = z₀ := by simp [polar]
  have hv0 : v 0 = x₀ := by simp [v, hp0, x₀]
  set V := (polar z₀ ⁻¹' U ∩ (fun y => D (polar z₀ y)) ⁻¹' {0}ᶜ) ∩ v ⁻¹' {0}ᶜ with hVdef
  have hpc : ContinuousOn (fun y => D (polar z₀ y)) (polar z₀ ⁻¹' U) :=
    hD.continuousOn.comp (contDiff_polar z₀).continuous.continuousOn fun y hy => hy
  have hVo' : IsOpen (polar z₀ ⁻¹' U ∩ (fun y => D (polar z₀ y)) ⁻¹' {0}ᶜ) :=
    hpc.isOpen_inter_preimage (hU.preimage (contDiff_polar z₀).continuous) isOpen_compl_singleton
  have hvc : ContinuousOn v (polar z₀ ⁻¹' U) :=
    hpc.add (B.comp Q).continuous.continuousOn
  have hVo : IsOpen V :=
    (hvc.mono inter_subset_left).isOpen_inter_preimage hVo' isOpen_compl_singleton
  have hx₀ne : x₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hon
    exact zero_ne_one hon
  have h0V : (0 : EuclideanSpace ℝ (Fin 4)) ∈ V := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [hp0] using hz₀U
    · simpa [hp0] using hx₀ne
    · simpa [hv0] using hx₀ne
  have hDp : ContDiffOn ℝ ∞ (fun y => D (polar z₀ y)) V :=
    hD.comp (contDiff_polar z₀).contDiffOn fun y hy => hy.1.1
  have hvs : ContDiffOn ℝ ∞ v V := hDp.add (B.comp Q).contDiff.contDiffOn
  have hss : ContDiffOn ℝ ∞ s V :=
    (hDp.norm ℝ fun y hy => hy.1.2).mul ((hvs.norm ℝ fun y hy => hy.2).inv
      fun y hy => norm_ne_zero_iff.2 hy.2)
  have hΓ : ContDiffOn ℝ ∞ Γ V := hss.smul hvs
  have hs0 : s 0 = 1 := by simp [s, hp0, hv0, ← hx₀, hon]
  have hΓ0 : Γ 0 = x₀ := by simp [Γ, hs0, hv0]
  have hnorm : ∀ y ∈ V, ‖Γ y‖ = ‖D (polar z₀ y)‖ := fun y hy => by
    have := norm_ne_zero_iff.2 hy.2
    simp only [Γ, s, norm_smul, norm_mul, norm_inv, norm_norm]
    field_simp
  -- the differential
  have hat : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {g : EuclideanSpace ℝ (Fin 4) → F}, ContDiffOn ℝ ∞ g V → HasFDerivAt g (fderiv ℝ g 0) 0 :=
    fun hg => ((hg.contDiffAt (hVo.mem_nhds h0V)).differentiableAt (by simp)).hasFDerivAt
  have hDp' : HasFDerivAt (fun y => D (polar z₀ y)) (A.comp (fderiv ℝ (polar z₀) 0)) 0 :=
    HasFDerivAt.comp 0 (by rw [hp0]; exact hDat z₀ hz₀U)
      ((contDiff_polar z₀).differentiable (by simp) 0).hasFDerivAt
  have hv' : HasFDerivAt v (A.comp (fderiv ℝ (polar z₀) 0) + B.comp Q) 0 :=
    hDp'.add (B.comp Q).hasFDerivAt
  have hΓ' : HasFDerivAt Γ ((s 0) • (A.comp (fderiv ℝ (polar z₀) 0) + B.comp Q) +
      (fderiv ℝ s 0).smulRight (v 0)) 0 := (hat hss).smul hv'
  have hΓe : fderiv ℝ Γ 0 = _ := hΓ'.fderiv
  have hinner : ∀ h, ⟪x₀, fderiv ℝ Γ 0 h⟫_ℝ = ⟪x₀, A (fderiv ℝ (polar z₀) 0 h)⟫_ℝ := by
    intro h
    have h1 := (hat hΓ).norm_sq
    have h2 := hDp'.norm_sq
    have heq : (fun y => ‖Γ y‖ ^ 2) =ᶠ[𝓝 0] fun y => ‖D (polar z₀ y)‖ ^ 2 := by
      filter_upwards [hVo.mem_nhds h0V] with y hy
      rw [hnorm y hy]
    have := congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ => L h)
      (h1.unique (h2.congr_of_eventuallyEq heq))
    simpa [hΓ0, hp0, ← hx₀] using this
  have hinjA : Injective (fderiv ℝ Γ 0) := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    have h1 := hinner h
    rw [hh, inner_zero_right] at h1
    rw [hΓe, hs0, hv0, one_smul] at hh
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply] at hh
    have h2 := congrArg (fun w => ⟪x₀, w⟫_ℝ) hh
    simp only [inner_add_right, real_inner_smul_right, ← h1, hBperp, zero_add,
      real_inner_self_eq_norm_sq, hon, one_pow, mul_one, inner_zero_right] at h2
    rw [h2, zero_smul, add_zero] at hh
    obtain ⟨hp, hq⟩ := hB _ _ hh
    rw [fderiv_polar_zero, mul_eq_zero, or_iff_right (by
      intro h
      rw [h, norm_zero] at hz₀
      exact zero_ne_one hz₀), Complex.ext_iff] at hp
    replace hq : ((h 2, h 3) : ℝ × ℝ) = 0 := hq
    rw [Prod.mk_eq_zero] at hq
    simp at hp
    ext i
    fin_cases i
    exacts [hp.1, hp.2, hq.1, hq.2]
  have key := Capping.exists_chart_of_coords hVo h0V hΓ
    (A := ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hinjA)
      (LinearMap.range_eq_top.2 ((LinearMap.injective_iff_surjective).1 hinjA)))
    ((hat hΓ).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)) hSB ?_ ?_ ?_
  · rwa [hΓ0] at key
  · -- the radial function increases
    have hcpos : ContinuousAt (fun z => ⟪D z, fderiv ℝ D z z₀⟫_ℝ) z₀ :=
      (hD.continuousOn.continuousAt (hU.mem_nhds hz₀U)).inner
        (((hD.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
          (hU.mem_nhds hz₀U)).clm_apply continuousAt_const)
    have hcpos' : ∀ᶠ p : ℂ × ℂ in 𝓝 (z₀, z₀), 0 < ⟪D p.1, fderiv ℝ D p.1 p.2⟫_ℝ := by
      have h1 : ContinuousAt (fun p : ℂ × ℂ => ⟪D p.1, fderiv ℝ D p.1 p.2⟫_ℝ) (z₀, z₀) :=
        ((hD.continuousOn.continuousAt (hU.mem_nhds hz₀U)).comp' continuousAt_fst).inner
          (((((hD.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
            (hU.mem_nhds hz₀U))).comp' continuousAt_fst).clm_apply continuousAt_snd)
      exact h1.eventually (eventually_gt_nhds hout)
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hcpos'
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := hcpos'
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (Filter.inter_mem hpa hpb)
      (hU.mem_nhds hz₀U))
    have e1 : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)), polar z₀ y ∈ ball z₀ r ∧
        z₀ * Complex.exp ((y 1 : ℂ) * Complex.I) ∈ ball z₀ r ∧ y 0 < 1 := by
      refine Filter.Eventually.and ((contDiff_polar z₀).continuous.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (by rw [hp0]; exact mem_ball_self hr))) (Filter.Eventually.and ?_ ?_)
      · have hc : Continuous fun y : EuclideanSpace ℝ (Fin 4) =>
            z₀ * Complex.exp ((y 1 : ℂ) * Complex.I) := by fun_prop
        exact hc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by simp [hr]))
      · exact ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).continuousAt.eventually
          (gt_mem_nhds (by simp))
    filter_upwards [hVo.mem_nhds h0V, e1] with y hyV ⟨hy1, hy2, hy3⟩
    rw [mem_closedBall_zero_iff, hnorm y hyV]
    set u := z₀ * Complex.exp ((y 1 : ℂ) * Complex.I) with hu
    have hu1 : ‖u‖ = 1 := by rw [norm_mul, hz₀, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hyu : polar z₀ y = (1 - y 0) • u := by
      rw [Complex.real_smul, polar, hu]
      ring
    let I : Set ℝ := {t | t • u ∈ ball z₀ r}
    have hI : Convex ℝ I := (convex_ball z₀ r).linear_preimage (LinearMap.toSpanSingleton ℝ ℂ u)
    have hder : ∀ t ∈ I, HasDerivAt (fun t : ℝ => ‖D (t • u)‖ ^ 2)
        (2 * ⟪D (t • u), fderiv ℝ D (t • u) u⟫_ℝ) t := fun t ht => by
      have hl : HasDerivAt (fun t : ℝ => t • u) u t := by
        simpa using (hasDerivAt_id t).smul_const u
      exact ((hDat _ (hrsub ht).2).comp_hasDerivAt t hl).norm_sq
    have hmono : StrictMonoOn (fun t : ℝ => ‖D (t • u)‖ ^ 2) I :=
      strictMonoOn_of_deriv_pos hI (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
        fun t ht => by
          have htI : t ∈ I := interior_subset ht
          rw [(hder t htI).deriv]
          exact mul_pos two_pos (hab (hrsub htI).1.1 (hrsub hy2).1.2)
    have h1I : (1 : ℝ) ∈ I := by simpa [I] using hy2
    have hsI : 1 - y 0 ∈ I := by
      show (1 - y 0) • u ∈ ball z₀ r
      rwa [← hyu]
    have hone : ‖D ((1 : ℝ) • u)‖ ^ 2 = 1 := by rw [one_smul, hbd u hu1, one_pow]
    rw [hyu, ← abs_norm, ← sq_le_one_iff_abs_le_one]
    conv_lhs => rhs; rw [← hone]
    rw [hmono.le_iff_le hsI h1I]
    constructor <;> intro <;> linarith
  · have e2 : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)), y 0 < 1 :=
      ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).continuousAt.eventually
        (gt_mem_nhds (by simp))
    filter_upwards [hVo.mem_nhds h0V, e2] with y hy hy1 h0 h2 h3
    refine ⟨polar z₀ y, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_polar, hz₀, one_mul, abs_of_pos (by linarith)]
      linarith
    · have hq : Q y = 0 := by simp [hQ, h2, h3]
      have hvy : v y = D (polar z₀ y) := by simp [v, hq]
      simp only [Γ, s, hvy]
      rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 hy.1.2), one_smul]
  · intro N hN
    let toY : ℂ → EuclideanSpace ℝ (Fin 4) := fun z =>
      !₂[1 - ‖z‖, Complex.arg (z * z₀⁻¹), 0, 0]
    have hz₀ne : z₀ ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz₀
      exact zero_ne_one hz₀
    have htc : ContinuousAt toY z₀ := by
      have h1 : ContinuousAt (fun z : ℂ => Complex.arg (z * z₀⁻¹)) z₀ := by
        refine (Complex.continuousAt_arg ?_).comp (by fun_prop)
        rw [mul_inv_cancel₀ hz₀ne]
        simp
      refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
      fin_cases i
      exacts [(continuous_const.sub continuous_norm).continuousAt, h1, continuousAt_const,
        continuousAt_const]
    have hty : toY z₀ = 0 := by
      ext i
      fin_cases i <;> simp [toY, hz₀, hz₀ne]
    obtain ⟨W, hW, hWS⟩ := exists_nhds_param (hD.continuousOn.mono hUD) hinj
      (mem_closedBall_zero_iff.2 hz₀.le)
      (Filter.inter_mem (htc.preimage_mem_nhds (hty ▸ Filter.inter_mem hN (hVo.mem_nhds h0V)))
        (isOpen_compl_singleton.mem_nhds hz₀ne))
    refine ⟨W, by rwa [hΓ0], fun x hx => ?_⟩
    obtain ⟨z, ⟨⟨hzN, hz0⟩, -⟩, rfl⟩ := hWS x hx
    refine ⟨toY z, hzN.1, by simp [toY], by simp [toY], ?_⟩
    have hpz : polar z₀ (toY z) = z := by
      have h3 : Complex.exp ((Complex.arg (z * z₀⁻¹) : ℂ) * Complex.I) =
          z * z₀⁻¹ / (‖z * z₀⁻¹‖ : ℂ) := by
        rw [eq_div_iff (by simpa [hz₀ne] using hz0), mul_comm,
          Complex.norm_mul_exp_arg_mul_I]
      have hn : (‖z‖ : ℂ) ≠ 0 := by simpa using hz0
      show z₀ * ((1 - (1 - ‖z‖) : ℝ) : ℂ) * _ = z
      rw [sub_sub_cancel]
      show z₀ * (‖z‖ : ℂ) * Complex.exp ((Complex.arg (z * z₀⁻¹) : ℂ) * Complex.I) = z
      rw [h3, norm_mul, norm_inv, hz₀, inv_one, mul_one]
      field_simp
    have hq : Q (toY z) = 0 := by simp [hQ, toY]
    have hvy : v (toY z) = D z := by simp [v, hq, hpz]
    simp only [Γ, s, hvy, hpz]
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 (by simpa [hpz] using hzN.2.1.2)), one_smul]

/-- At the boundary of a disc in the ball the radial derivative does not point into the ball. -/
theorem inner_fderiv_self_nonneg {D : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hD : DifferentiableAt ℝ D z) (hB : ∀ w ∈ closedBall (0 : ℂ) 1, ‖D w‖ ≤ 1) (hz : ‖z‖ = 1)
    (hDz : ‖D z‖ = 1) : 0 ≤ ⟪D z, fderiv ℝ D z z⟫_ℝ := by
  have hmax : IsMaxOn (fun w => ‖D w‖ ^ 2) (closedBall 0 1) z := fun w hw => by
    show ‖D w‖ ^ 2 ≤ ‖D z‖ ^ 2
    rw [hDz]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB w hw) 2
  have h := hmax.localize.hasFDerivWithinAt_nonpos hD.hasFDerivAt.norm_sq.hasFDerivWithinAt
    (y := -z) (mem_posTangentConeAt_of_segment_subset ((convex_closedBall (0 : ℂ) 1).segment_subset
      (mem_closedBall_zero_iff.2 hz.le) (by simp)))
  have h' : 2 * ⟪D z, fderiv ℝ D z (-z)⟫_ℝ ≤ 0 := by simpa [two_mul] using h
  rw [map_neg, inner_neg_right] at h'
  linarith

end SliceDisc

/-- **Discs in the ball.**  Let `D` be smooth near the closed unit disc, injective and of injective
differential on it, with values in the open ball inside, in the sphere on the circle, and outward
radial derivative there.  Then the image of the disc is a slice surface of genus zero of every knot
that is the image of the circle. -/
theorem isSurface_image_closedBall
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {D : ℂ → EuclideanSpace ℝ (Fin 4)} {U : Set ℂ} (hU : IsOpen U)
    (hUD : closedBall (0 : ℂ) 1 ⊆ U) (hD : ContDiffOn ℝ ∞ D U)
    (hinj : InjOn D (closedBall 0 1)) (hd : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ D z))
    (hin : ∀ z, ‖z‖ < 1 → ‖D z‖ < 1) (hK : D '' sphere 0 1 = Subtype.val '' K.carrier)
    (hout : ∀ z, ‖z‖ = 1 → 0 < ⟪D z, fderiv ℝ D z z⟫_ℝ) :
    IsSlice.IsSurface K (D '' closedBall 0 1) 0 := by
  have hbd : ∀ z : ℂ, ‖z‖ = 1 → ‖D z‖ = 1 := fun z hz => by
    obtain ⟨y, -, hy⟩ := hK ▸ mem_image_of_mem D (mem_sphere_zero_iff_norm.2 hz)
    exact hy ▸ mem_sphere_zero_iff_norm.1 y.2
  have hle : ∀ z ∈ closedBall (0 : ℂ) 1, ‖D z‖ ≤ 1 := fun z hz => by
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    exacts [(hin z h).le, (hbd z h).le]
  have hSB : D '' closedBall 0 1 ⊆ closedBall 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_closedBall_zero_iff.2 (hle z hz)
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact SliceDisc.exists_chart_inside hU hUD hD hinj hSB h (hin z h) (hd z hz)
    · exact SliceDisc.exists_chart_boundary hU hUD hD hinj hSB h (hbd z h) hbd (hd z hz) (hout z h)
  · rw [← hK]
    refine Subset.antisymm ?_ fun x hx => ⟨image_mono sphere_subset_closedBall hx, ?_⟩
    · rintro _ ⟨⟨z, hz, rfl⟩, hx⟩
      rw [mem_sphere_zero_iff_norm] at hx
      rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
      · exact absurd hx (hin z h).ne
      · exact mem_image_of_mem D (mem_sphere_zero_iff_norm.2 h)
    · obtain ⟨z, hz, rfl⟩ := hx
      exact mem_sphere_zero_iff_norm.2 (hbd z (mem_sphere_zero_iff_norm.1 hz))
  · have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    have he : Continuous fun z : closedBall (0 : ℂ) 1 =>
        (⟨D z, z, z.2, rfl⟩ : ↥(D '' closedBall (0 : ℂ) 1)) :=
      (hD.continuousOn.mono hUD).domRestrict.subtype_mk _
    exact Surface.isOfType_closedBall_complex.of_homeomorph
      (he.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn D _ hinj))

/-- **A knot bounded by a disc in the ball is slice.**  The disc is as in
`isSurface_image_closedBall`. -/
theorem isSlice_of_image_sphere {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {D : ℂ → EuclideanSpace ℝ (Fin 4)} {U : Set ℂ} (hU : IsOpen U)
    (hUD : closedBall (0 : ℂ) 1 ⊆ U) (hD : ContDiffOn ℝ ∞ D U)
    (hinj : InjOn D (closedBall 0 1)) (hd : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ D z))
    (hin : ∀ z, ‖z‖ < 1 → ‖D z‖ < 1) (hK : D '' sphere 0 1 = Subtype.val '' K.carrier)
    (hout : ∀ z, ‖z‖ = 1 → 0 < ⟪D z, fderiv ℝ D z z⟫_ℝ) : IsSlice K :=
  Nat.le_zero.1 (Nat.sInf_le ⟨_, isSurface_image_closedBall hU hUD hD hinj hd hin hK hout⟩)

/-- The knot may be given with its parametrisation by the circle. -/
theorem isSlice_of_disc {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {D : ℂ → EuclideanSpace ℝ (Fin 4)} {U : Set ℂ} (hU : IsOpen U)
    (hUD : closedBall (0 : ℂ) 1 ⊆ U) (hD : ContDiffOn ℝ ∞ D U)
    (hinj : InjOn D (closedBall 0 1)) (hd : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ D z))
    (hin : ∀ z, ‖z‖ < 1 → ‖D z‖ < 1)
    (hK : ∀ θ : ℝ, D (Complex.exp (θ * Complex.I)) = K 0 θ)
    (hout : ∀ z, ‖z‖ = 1 → 0 < ⟪D z, fderiv ℝ D z z⟫_ℝ) : IsSlice K := by
  refine isSlice_of_image_sphere hU hUD hD hinj hd hin (Subset.antisymm ?_ ?_) hout
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨θ, rfl⟩ := Complex.norm_eq_one_iff z |>.1 (mem_sphere_zero_iff_norm.1 hz)
    exact ⟨K 0 θ, mem_iUnion.2 ⟨0, θ, rfl⟩, (hK θ).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hy
    obtain rfl := Subsingleton.elim i 0
    exact ⟨_, mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I θ), hK θ⟩

end Knot
