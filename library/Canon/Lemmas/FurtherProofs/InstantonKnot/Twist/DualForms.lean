/-
Dual one-forms of a solid torus in a closed three-manifold.
-/
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.FurtherProofs.InstantonKnot.Cobordism.Attach
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Slices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial

/-!
# Dual forms of a solid torus

The core of a solid torus in a closed Riemannian three-manifold has a dual: a one-form without
divergence which lives near the core.  Its product with the form of the angle, cut off outside a
larger solid torus, is positive.

## Main definitions

* `FurtherProofs.InstantonKnot.planeArea T Z`: the area of the plane along the map `Z`.
* `FurtherProofs.InstantonKnot.planeAngle T Z`: the differential of its angle.

## Main results

* `FurtherProofs.InstantonKnot.divergence_curl`: the divergence of a curl is zero.
* `FurtherProofs.InstantonKnot.IsTube.exists_dualForms`: the dual forms.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Manifold MeasureTheory Metric Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle (curl_apply deriv_sub deriv_trivial extDeriv_gradient_trivial gradient_apply
  integral_inner_divergence isSmooth_curl isSmooth_gradient isSmooth_trivial trivial)

section Plane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {Z : N → ℂ}

private theorem contMDiff_re (hZ : ContMDiff I 𝓘(ℝ, ℂ) ∞ Z) :
    ContMDiff I 𝓘(ℝ) ∞ fun y => (Z y).re := Complex.reCLM.contDiff.contMDiff.comp hZ

private theorem contMDiff_im (hZ : ContMDiff I 𝓘(ℝ, ℂ) ∞ Z) :
    ContMDiff I 𝓘(ℝ) ∞ fun y => (Z y).im := Complex.imCLM.contDiff.contMDiff.comp hZ

variable [IsManifold I ∞ N]

section Definitions

variable [CompleteSpace E] (T : MetricFrame I N 3) (Z : N → ℂ)

/-- The pullback of the area of the plane by the map `Z`, as a one-form. -/
def planeArea : N → PiLp 2 fun _ : Fin 3 => ℝ :=
  (trivial T ℝ).curl fun y => (Z y).re • (trivial T ℝ).gradient (fun y => (Z y).im) y

/-- The differential of the angle of the map `Z` to the plane, multiplied by the square of its
norm. -/
def planeAngle (y : N) : PiLp 2 fun _ : Fin 3 => ℝ :=
  (Z y).re • (trivial T ℝ).gradient (fun y => (Z y).im) y -
    (Z y).im • (trivial T ℝ).gradient (fun y => (Z y).re) y

omit [CompleteSpace E] in
theorem planeAngle_apply (y : N) (i : Fin 3) : planeAngle T Z y i =
    (Z y).re * frameDeriv T.frame i (fun y => (Z y).im) y -
      (Z y).im * frameDeriv T.frame i (fun y => (Z y).re) y := by
  simp [planeAngle, deriv_trivial]

end Definitions

variable [FiniteDimensional ℝ E] [I.Boundaryless] {T : MetricFrame I N 3} {f g : N → ℝ} {x : N}

/-- The curl of a multiple of a gradient is the product of two gradients. -/
theorem curl_smul_gradient (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g) (x : N)
    (i : Fin 3) : (trivial T ℝ).curl (fun y => f y • (trivial T ℝ).gradient g y) x i =
      frameDeriv T.frame (i + 1) f x * frameDeriv T.frame (i + 2) g x -
        frameDeriv T.frame (i + 2) f x * frameDeriv T.frame (i + 1) g x := by
  have hf' := isSmooth_trivial (T := T).2 hf
  have hg' := isSmooth_trivial (T := T).2 hg
  have h := (trivial T ℝ).isParallelPairing_smul.extDeriv (i := i + 1) (j := i + 2)
    (hf'.isDiffAt x) ((isSmooth_gradient hg').isDiffAt x)
  rw [extDeriv_gradient_trivial (hg x), map_zero, add_zero] at h
  simp only [gradient_apply, deriv_trivial] at h
  exact h

section

variable (hZ : ContMDiff I 𝓘(ℝ, ℂ) ∞ Z)
include hZ

theorem planeArea_apply (x : N) (i : Fin 3) : planeArea T Z x i =
    frameDeriv T.frame (i + 1) (fun y => (Z y).re) x *
        frameDeriv T.frame (i + 2) (fun y => (Z y).im) x -
      frameDeriv T.frame (i + 2) (fun y => (Z y).re) x *
        frameDeriv T.frame (i + 1) (fun y => (Z y).im) x :=
  curl_smul_gradient (contMDiff_re hZ) (contMDiff_im hZ) x i

omit [I.Boundaryless] in
theorem isSmooth_planeArea : (trivial T ℝ).forms.IsSmooth (planeArea T Z) :=
  isSmooth_curl ((isSmooth_gradient (isSmooth_trivial.2 (contMDiff_im hZ))).smul
    (contMDiff_re hZ))

omit [I.Boundaryless] in
theorem isSmooth_planeAngle : (trivial T ℝ).forms.IsSmooth (planeAngle T Z) :=
  ((isSmooth_gradient (isSmooth_trivial.2 (contMDiff_im hZ))).smul (contMDiff_re hZ)).sub
    ((isSmooth_gradient (isSmooth_trivial.2 (contMDiff_re hZ))).smul (contMDiff_im hZ))

/-- The differential of the angle has no curl where the map has norm one. -/
theorem curl_planeAngle_eq_zero (h1 : ∀ᶠ y in 𝓝 x, ‖Z y‖ = 1) :
    (trivial T ℝ).curl (planeAngle T Z) x = 0 := by
  have hf := contMDiff_re hZ
  have hg := contMDiff_im hZ
  set f := fun y => (Z y).re
  set g := fun y => (Z y).im
  have h1 : (fun y => f y * f y + g y * g y) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [h1] with y hy
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hy, one_pow]
  have hfd := hf.mdifferentiableAt (x := x) (by simp)
  have hgd := hg.mdifferentiableAt (x := x) (by simp)
  have h2 (i : Fin 3) : f x * frameDeriv T.frame i f x + g x * frameDeriv T.frame i g x = 0 := by
    have h3 : frameDeriv T.frame i (fun y => f y * f y + g y * g y) x = 0 := by
      rw [frameDeriv, h1.mfderiv_eq, mfderiv_const]
      rfl
    have h4 := frameDeriv_fun_add T.frame i (f := fun y => f y * f y) (g := fun y => g y * g y)
      (hfd.mul hfd) (hgd.mul hgd)
    rw [frameDeriv_fun_mul _ _ hfd hfd, frameDeriv_fun_mul _ _ hgd hgd, h3] at h4
    linarith
  have h4 := ((isSmooth_gradient (isSmooth_trivial (T := T).2 hg)).smul hf).isDiffAt x
  have h5 := ((isSmooth_gradient (isSmooth_trivial (T := T).2 hf)).smul hg).isDiffAt x
  ext i
  have h3 : (trivial T ℝ).curl (planeAngle T Z) x i =
      (trivial T ℝ).curl (fun y => f y • (trivial T ℝ).gradient g y) x i -
        (trivial T ℝ).curl (fun y => g y • (trivial T ℝ).gradient f y) x i := by
    have h6 : planeAngle T Z = fun y => f y • (trivial T ℝ).gradient g y -
      g y • (trivial T ℝ).gradient f y := rfl
    simp only [h6, curl_apply, MetricBundle.extDeriv, deriv_sub h4 h5, PiLp.sub_apply]
    ring
  rw [h3, curl_smul_gradient hf hg, curl_smul_gradient hg hf, PiLp.zero_apply]
  set f₁ := frameDeriv T.frame (i + 1) f x
  set f₂ := frameDeriv T.frame (i + 2) f x
  set g₁ := frameDeriv T.frame (i + 1) g x
  set g₂ := frameDeriv T.frame (i + 2) g x
  linear_combination 2 * (f x * g₂ - g x * f₂) * h2 (i + 1) +
    2 * (g x * f₁ - f x * g₁) * h2 (i + 2) - 2 * (f₁ * g₂ - f₂ * g₁) * h1.self_of_nhds

end

variable [MeasurableSpace E] [BorelSpace E] [CompactSpace N] [T2Space N] [MeasurableSpace N]
  [BorelSpace N]

/-- **The divergence of a curl is zero.** -/
theorem divergence_curl {a : N → PiLp 2 fun _ : Fin 3 => ℝ}
    (ha : (trivial T ℝ).forms.IsSmooth a) :
    (trivial T ℝ).divergence ((trivial T ℝ).curl a) = 0 := by
  have h1 := isSmooth_curl ha
  have h2 : (trivial T ℝ).IsSmooth ((trivial T ℝ).divergence ((trivial T ℝ).curl a)) :=
    (trivial T ℝ).isParallel_traceForm.isSmooth (isSmooth_gradient h1)
  set f := (trivial T ℝ).divergence ((trivial T ℝ).curl a)
  have h3 := integral_inner_divergence (trivial T ℝ) h2 h1
    (.inl (HasCompactSupport.of_compactSpace _))
  have h4 := integral_inner_curl (isSmooth_gradient h2) ha
  simp only [curl_gradient (isSmooth_trivial.1 h2), Pi.zero_apply, inner_zero_left,
    integral_zero] at h4
  have h5 : Continuous fun x => ⟪f x, f x⟫ := (h2.contMDiff_inner h2).continuous
  rw [← h4, neg_zero] at h3
  have h6 := (integral_eq_zero_iff_of_nonneg (fun x => real_inner_self_nonneg (x := f x))
    (h5.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 h3
  have h7 := (h5.ae_eq_iff_eq _ continuous_const).1 h6
  exact funext fun x => inner_self_eq_zero.1 (congrFun h7 x)

/-- The area, multiplied by a function on the plane, has no divergence. -/
theorem divergence_smul_planeArea_eq_zero (hZ : ContMDiff I 𝓘(ℝ, ℂ) ∞ Z) {F : ℂ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (h : f =ᶠ[𝓝 x] F ∘ Z) :
    (trivial T ℝ).divergence (fun y => f y • planeArea T Z y) x = 0 := by
  have hw := (isSmooth_gradient (isSmooth_trivial (T := T).2 (contMDiff_im hZ))).smul
    (contMDiff_re hZ)
  have hZd := hZ.mdifferentiableAt (x := x) (by simp)
  have h3 (i : Fin 3) : frameDeriv T.frame i f x =
      frameDeriv T.frame i (fun y => (Z y).re) x * fderiv ℝ F (Z x) 1 +
        frameDeriv T.frame i (fun y => (Z y).im) x * fderiv ℝ F (Z x) Complex.I := by
    have h4 := ((hasMFDerivAt_iff_hasFDerivAt.2 (hF.differentiable (by simp)
      (Z x)).hasFDerivAt).comp x hZd.hasMFDerivAt).mfderiv
    have h5 : frameDeriv T.frame i f x = fderiv ℝ F (Z x) (frameDeriv T.frame i Z x) := by
      rw [frameDeriv, h.mfderiv_eq, h4]
      rfl
    have h6 : frameDeriv T.frame i (fun y => (Z y).re) x = (frameDeriv T.frame i Z x).re :=
      frameDeriv_clm_apply T.frame i Complex.reCLM hZd
    have h7 : frameDeriv T.frame i (fun y => (Z y).im) x = (frameDeriv T.frame i Z x).im :=
      frameDeriv_clm_apply T.frame i Complex.imCLM hZd
    rw [h5, h6, h7, ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    congr 1
    exact Complex.ext (by simp) (by simp)
  rw [(trivial T ℝ).divergence_smul (hf.mdifferentiableAt (by simp))
    ((isSmooth_planeArea hZ).isDiffAt x), planeArea, divergence_curl hw, Pi.zero_apply, smul_zero,
    zero_add, ← planeArea]
  simp only [h3, planeArea_apply hZ, Fin.sum_univ_three, smul_eq_mul,
    show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  ring

end Plane

section Tube

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {τ : Circle × ℂ → N} {R R' : ℝ}

/-- A closed solid torus is compact. -/
private theorem isCompact_torus (R : ℝ) : IsCompact {p : Circle × ℂ | ‖p.2‖ ≤ R} := by
  have h : {p : Circle × ℂ | ‖p.2‖ ≤ R} = univ ×ˢ closedBall 0 R := by
    ext
    simp
  exact h ▸ isCompact_univ.prod (isCompact_closedBall 0 R)

/-- Functions on a solid torus, extended by zero. -/
private theorem extend_eq_zero {V : Type*} [Zero V] (hτ : IsTube τ) {f : Circle × ℂ → V}
    (hf : ∀ p, R < ‖p.2‖ → f p = 0) {y : N} (hy : y ∉ τ '' {p | ‖p.2‖ ≤ R}) :
    Function.extend τ f 0 y = 0 := by
  by_cases h : ∃ p, τ p = y
  · obtain ⟨p, rfl⟩ := h
    rw [hτ.injective.extend_apply]
    exact hf p (not_le.1 fun hp => hy ⟨p, hp, rfl⟩)
  · exact Function.extend_apply' _ _ _ h

/-- The coordinates of a solid torus, cut off. -/
theorem IsTube.exists_coordinates [T2Space N] (hτ : IsTube τ) (hR : 0 < R) (hR' : R < R') :
    ∃ Z Θ : N → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ Z ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ Θ ∧
      (∀ p, ‖p.2‖ ≤ R → Z (τ p) = p.2 ∧ Θ (τ p) = p.1) ∧
        ∀ y ∉ τ '' {p | ‖p.2‖ ≤ R'}, Θ y = 0 := by
  let β : ContDiffBump (0 : ℂ) := ⟨R, R', hR, hR'⟩
  have hβ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞ fun p : Circle × ℂ => β p.2 :=
    β.contDiff.contMDiff.comp contMDiff_snd
  have hβ0 (p : Circle × ℂ) (hp : R' < ‖p.2‖) : β p.2 = 0 :=
    β.zero_of_le_dist (by simpa using hp.le)
  have hβ1 {p : Circle × ℂ} (hp : ‖p.2‖ ≤ R) : β p.2 = 1 :=
    β.one_of_mem_closedBall (by simpa using hp)
  refine ⟨Function.extend τ (fun p => β p.2 • p.2) 0,
    Function.extend τ (fun p => β p.2 • (p.1 : ℂ)) 0,
    contMDiff_extend_zero hτ.isLocalDiffeomorph hτ.injective (hβ.smul contMDiff_snd)
      (isCompact_torus R') fun p hp => by rw [hβ0 p (not_le.1 hp), zero_smul],
    contMDiff_extend_zero hτ.isLocalDiffeomorph hτ.injective
      (hβ.smul (contMDiff_circle_coe.comp contMDiff_fst)) (isCompact_torus R')
      fun p hp => by rw [hβ0 p (not_le.1 hp), zero_smul],
    fun p hp => ⟨?_, ?_⟩, fun y => extend_eq_zero hτ fun p hp => by rw [hβ0 p hp, zero_smul]⟩
  · rw [hτ.injective.extend_apply, hβ1 hp, one_smul]
  · rw [hτ.injective.extend_apply, hβ1 hp, one_smul]

/-- Functions without zeros on a solid torus have a sign. -/
private theorem exists_sign (hτ : IsTube τ) {D : N → ℝ} (hD : Continuous D)
    (h0 : ∀ p, ‖p.2‖ < R → D (τ p) ≠ 0) : ∃ s : ℝ, ∀ p, ‖p.2‖ < R → 0 < s * D (τ p) := by
  have hτc : Continuous τ := hτ.isLocalDiffeomorph.isLocalHomeomorph.continuous
  have hU : Convex ℝ {q : ℝ × ℂ | ‖q.2‖ < R} := by
    have h1 : {q : ℝ × ℂ | ‖q.2‖ < R} = univ ×ˢ ball 0 R := by
      ext
      simp
    exact h1 ▸ convex_univ.prod (convex_ball 0 R)
  have hg : Continuous fun q : ℝ × ℂ => D (τ (Circle.exp q.1, q.2)) :=
    hD.comp (hτc.comp (by fun_prop))
  rcases le_or_gt R 0 with hR | hR
  · exact ⟨0, fun p hp => absurd (norm_nonneg p.2) (not_le.2 (hp.trans_le hR))⟩
  have h1 : (0 : ℝ × ℂ) ∈ {q : ℝ × ℂ | ‖q.2‖ < R} := by simpa
  have hU' := (hU.isPreconnected.image _ hg.continuousOn).ordConnected
  refine ⟨D (τ (1, 0)), fun p hp => ?_⟩
  have h2 := hU'.uIcc_subset (x := D (τ (1, 0))) (y := D (τ p)) ⟨0, h1, by simp⟩
    ⟨(Complex.arg p.1, p.2), hp, by simp⟩
  have h3 := h0 p hp
  have h4 := h0 (1, 0) (by simpa)
  by_contra! h5
  obtain ⟨q, hq, h6⟩ := h2 (show (0 : ℝ) ∈ uIcc (D (τ (1, 0))) (D (τ p)) by
    rw [mem_uIcc]
    rcases h4.lt_or_gt with h6 | h6
    · exact .inl ⟨h6.le, by nlinarith⟩
    · exact .inr ⟨by nlinarith, h6.le⟩)
  exact h0 (Circle.exp q.1, q.2) hq h6

/-- The universal cover of a solid torus is a local diffeomorphism. -/
theorem IsTube.isLocalDiffeomorph_cover (hτ : IsTube τ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun q : ℝ × ℂ => τ (Circle.exp q.1, q.2) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact fun q => ((isLocalDiffeomorph_circleExp.prodMap
    (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph) q).comp _ _ (hτ.isLocalDiffeomorph _)

variable [IsManifold (𝓡 3) ∞ N] {T : MetricFrame (𝓡 3) N 3} {Z Θ : N → ℂ}

/-- The area and the angle of coordinates are nowhere orthogonal. -/
theorem inner_planeArea_planeAngle_ne_zero {c : ℝ × ℂ → N} {q : ℝ × ℂ}
    (hc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ c q) (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ Z)
    (hΘ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ Θ) (hZc : Z ∘ c =ᶠ[𝓝 q] Prod.snd)
    (hΘc : Θ ∘ c =ᶠ[𝓝 q] fun p => Circle.exp p.1) :
    ⟪planeArea T Z (c q), planeAngle T Θ (c q)⟫ ≠ 0 := by
  intro h0
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) c q := hc.mdifferentiableAt (by simp)
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![planeAngle T Θ (c q),
    fun i => frameDeriv T.frame i (fun y => (Z y).re) (c q),
    fun i => frameDeriv T.frame i (fun y => (Z y).im) (c q)]
  have hdet : M.det = 0 := by
    rw [Matrix.det_fin_three, ← h0, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [planeArea_apply hZ, M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, RCLike.inner_apply,
      conj_trivial]
    ring
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  -- the tangent vector with these components
  obtain ⟨u, hu⟩ : ∃ u, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) c q u = ∑ i, v i • T.frame i (c q) :=
    (hc.mfderivToContinuousLinearEquiv (by simp)).surjective _
  have hf {f : N → ℂ} {g : ℝ × ℂ → ℂ} {g' : ℝ × ℂ →L[ℝ] ℂ} (L : ℂ →L[ℝ] ℝ)
      (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f) (hfg : f ∘ c =ᶠ[𝓝 q] g) (hg : HasFDerivAt g g' q) :
      ∑ i, frameDeriv T.frame i (fun y => L (f y)) (c q) * v i = L (g' u) := by
    have hfd := hf.mdifferentiableAt (x := c q) (by simp)
    have h1 := mfderiv_comp q hfd hcd
    rw [hfg.mfderiv_eq, mfderiv_eq_fderiv, hg.fderiv] at h1
    have h2 : g' u = ∑ i, v i • frameDeriv T.frame i f (c q) :=
      (congrArg (fun A => A u) h1).trans ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (c q)) hu).trans
        ((map_sum (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (c q)) _ _).trans (Finset.sum_congr rfl fun i _ =>
          (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (c q)).map_smul (v i) (T.frame i (c q)))))
    rw [h2, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frameDeriv_clm_apply T.frame i L hfd, map_smul, smul_eq_mul, mul_comm]
  have hθ : HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ)) (Circle.exp q.1 * Complex.I) q.1 := by
    simp only [Circle.coe_exp]
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := q.1)).mul_const Complex.I).cexp
  have hX : ∑ i, frameDeriv T.frame i (fun y => (Z y).re) (c q) * v i = u.2.re :=
    hf Complex.reCLM hZ hZc hasFDerivAt_snd
  have hY : ∑ i, frameDeriv T.frame i (fun y => (Z y).im) (c q) * v i = u.2.im :=
    hf Complex.imCLM hZ hZc hasFDerivAt_snd
  have hC : ∑ i, frameDeriv T.frame i (fun y => (Θ y).re) (c q) * v i =
      (u.1 • (Circle.exp q.1 * Complex.I : ℂ)).re :=
    hf Complex.reCLM hΘ hΘc (hθ.hasFDerivAt.comp q hasFDerivAt_fst)
  have hS : ∑ i, frameDeriv T.frame i (fun y => (Θ y).im) (c q) * v i =
      (u.1 • (Circle.exp q.1 * Complex.I : ℂ)).im :=
    hf Complex.imCLM hΘ hΘc (hθ.hasFDerivAt.comp q hasFDerivAt_fst)
  have hM0 : ∑ i, planeAngle T Θ (c q) i * v i = 0 := congrFun hMv 0
  have hu2 : u.2 = 0 := Complex.ext (hX.symm.trans (congrFun hMv 1))
    (hY.symm.trans (congrFun hMv 2))
  have hu1 : u.1 = 0 := by
    have h1 : Θ (c q) = Circle.exp q.1 := hΘc.eq_of_nhds
    simp only [planeAngle_apply, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, hC,
      hS, h1] at hM0
    have h2 := Complex.normSq_apply (Circle.exp q.1 : ℂ)
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow] at h2
    simp only [Complex.smul_re, Complex.smul_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, smul_eq_mul] at hM0
    linear_combination hM0 + u.1 * h2
  have hV : ∑ i, v i • T.frame i (c q) = 0 := by
    rw [← hu, show u = 0 from Prod.ext hu1 hu2, map_zero]
  refine hv (congrFun (T.eq_of_sum_smul_frame_eq (x := c q) (A := fun _ => v) (B := 0)
    fun i => ?_) 0)
  simpa using hV

variable [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]

variable (T) in
/-- **Dual forms of a solid torus**: a form near the core without divergence and a form without curl
near the core have a positive product. -/
theorem IsTube.exists_dualForms (hτ : IsTube τ) {r r' r'' : ℝ} (hr : 0 < r) (hr' : r ≤ r')
    (hr'' : r' < r'') :
    ∃ j k : N → PiLp 2 fun _ : Fin 3 => ℝ, (trivial T ℝ).forms.IsSmooth j ∧
      (trivial T ℝ).forms.IsSmooth k ∧ (∀ y ∉ τ '' {p | ‖p.2‖ ≤ r}, j y = 0) ∧
      (∀ y ∉ τ '' {p | ‖p.2‖ ≤ r''}, k y = 0) ∧ (trivial T ℝ).divergence j = 0 ∧
      (∀ p, ‖p.2‖ ≤ r' → (trivial T ℝ).curl k (τ p) = 0) ∧ 0 < ∫ y, ⟪j y, k y⟫ ∂T.volume := by
  obtain ⟨R, hR, hR'⟩ := exists_between hr''
  have hR0 : 0 < R := hr.trans_le (hr'.trans hR.le)
  obtain ⟨Z, Θ, hZ, hΘ, hZΘ, hΘ0⟩ := hτ.exists_coordinates hR0 hR'
  have hτc : Continuous τ := hτ.isLocalDiffeomorph.isLocalHomeomorph.continuous
  have hnear (p : Circle × ℂ) (hp : ‖p.2‖ < R) : ∀ᶠ y in 𝓝 (τ p), ∃ p, ‖p.2‖ < R ∧ τ p = y :=
    (hτ.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _ (isOpen_lt
      (by fun_prop : Continuous fun p : Circle × ℂ => ‖p.2‖) continuous_const)).mem_nhds
        (mem_image_of_mem τ hp)
  -- the sign of the product
  have hw := isSmooth_planeArea (T := T) hZ
  have hk := isSmooth_planeAngle (T := T) hΘ
  have hD : Continuous fun y => ⟪planeArea T Z y, planeAngle T Θ y⟫ :=
    (hw.contMDiff_inner hk).continuous
  obtain ⟨s, hs⟩ : ∃ s : ℝ, ∀ p, ‖p.2‖ < R →
      0 < s * ⟪planeArea T Z (τ p), planeAngle T Θ (τ p)⟫ := by
    refine exists_sign hτ hD fun p hp => ?_
    obtain ⟨q, rfl⟩ : ∃ q : ℝ × ℂ, (Circle.exp q.1, q.2) = p := ⟨(Complex.arg p.1, p.2), by simp⟩
    have h1 : ∀ᶠ p in 𝓝 q, ‖p.2‖ < R := (isOpen_lt (by fun_prop) continuous_const).mem_nhds hp
    have h2 := inner_planeArea_planeAngle_ne_zero (T := T) (hτ.isLocalDiffeomorph_cover q) hZ hΘ
      (h1.mono fun p hp => (hZΘ (Circle.exp p.1, p.2) hp.le).1)
      (h1.mono fun p hp => (hZΘ (Circle.exp p.1, p.2) hp.le).2)
    exact h2
  -- the cut-off function
  let χ : ContDiffBump (0 : ℂ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hχ0 (p : Circle × ℂ) (hp : r < ‖p.2‖) : s * χ p.2 = 0 := by
    rw [χ.zero_of_le_dist (by simpa using hp.le), mul_zero]
  obtain ⟨f, hf⟩ : ∃ f : N → ℝ, f = Function.extend τ (fun p => s * χ p.2) 0 := ⟨_, rfl⟩
  have hfτ (p : Circle × ℂ) : f (τ p) = s * χ p.2 := by rw [hf, hτ.injective.extend_apply]
  have hfs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f :=
    hf ▸ contMDiff_extend_zero hτ.isLocalDiffeomorph hτ.injective
      (contMDiff_const.mul (χ.contDiff.contMDiff.comp contMDiff_snd)) (isCompact_torus r)
      fun p hp => hχ0 p (not_le.1 hp)
  have hf0 (y : N) (hy : y ∉ τ '' {p | ‖p.2‖ ≤ r}) : f y = 0 := hf ▸ extend_eq_zero hτ hχ0 hy
  have hj : (trivial T ℝ).forms.IsSmooth fun y => f y • planeArea T Z y := hw.smul hfs
  refine ⟨fun y => f y • planeArea T Z y, planeAngle T Θ, hj, hk, fun y hy => ?_, fun y hy => ?_,
    funext fun y => ?_, fun p hp => ?_, ?_⟩
  · simp only [hf0 y hy, zero_smul]
  · simp [planeAngle, hΘ0 y hy]
  · by_cases hy : ∃ p, ‖p.2‖ < R ∧ τ p = y
    · obtain ⟨p, hp, rfl⟩ := hy
      refine divergence_smul_planeArea_eq_zero hZ (contDiff_const.mul χ.contDiff) hfs
        (F := fun z => s * χ z) ?_
      filter_upwards [hnear p hp]
      rintro _ ⟨p, hp, rfl⟩
      rw [Function.comp_apply, (hZΘ p hp.le).1, hfτ]
    · refine divergence_smul_planeArea_eq_zero hZ contDiff_const hfs (F := fun z => 0) ?_
      filter_upwards [((isCompact_torus r).image hτc).isClosed.isOpen_compl.mem_nhds
        fun ⟨p, hp, hpy⟩ => hy ⟨p, hp.trans_lt (hr'.trans_lt hR), hpy⟩] with z hz using hf0 z hz
  · refine curl_planeAngle_eq_zero hΘ ?_
    filter_upwards [hnear p (hp.trans_lt hR)]
    rintro _ ⟨p, hp, rfl⟩
    rw [(hZΘ p hp.le).2, Circle.norm_coe]
  · have h1 (p : Circle × ℂ) : ⟪f (τ p) • planeArea T Z (τ p), planeAngle T Θ (τ p)⟫ =
        χ p.2 * (s * ⟪planeArea T Z (τ p), planeAngle T Θ (τ p)⟫) := by
      rw [real_inner_smul_left, hfτ]
      ring
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hj.contMDiff_inner hk).continuous (HasCompactSupport.of_compactSpace _) (fun y => ?_)
      (x := τ (1, 0)) ?_
    · by_cases hy : y ∈ τ '' {p | ‖p.2‖ ≤ r}
      · obtain ⟨p, hp, rfl⟩ := hy
        exact (mul_nonneg χ.nonneg (hs p (hp.trans_lt (hr'.trans_lt hR))).le).trans_eq (h1 p).symm
      · simp [hf0 y hy]
    · simp only [h1]
      exact (mul_pos (χ.pos_of_mem_ball (mem_ball_self hr)) (hs _ (by simpa))).ne'

end Tube

end FurtherProofs.InstantonKnot

end
