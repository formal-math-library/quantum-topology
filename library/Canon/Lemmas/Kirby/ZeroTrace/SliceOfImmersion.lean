/-
A knot whose 0-trace immerses injectively in four-space is slice.
-/
import Canon.Lemmas.Analysis.Seeley.DiscExtension
import Canon.Lemmas.Kirby.ZeroTrace.HandleGerm
import Canon.Lemmas.Knot.SliceDiscSurface
import Canon.Lemmas.Manifold.BallNormalise
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# An embedded trace gives a slice disc

An injective immersion of a 0-trace in `ℝ⁴` may be changed by a diffeomorphism of `ℝ⁴` so as to be
the identity on the ball.  Then the core of the handle is a disc outside the ball with boundary
the knot, transverse to the sphere, and the inversion in the sphere carries it into the ball.

## Main result

* `Kirby.TraceGluing.isSlice_of_immersion`: such a knot is slice.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology InnerProductSpace

namespace Kirby.TraceGluing

/-- The inversion in the unit sphere. -/
noncomputable def sphereInversion (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (‖x‖ ^ 2)⁻¹ • x

/-- The inversion in the unit sphere inverts the norm. -/
theorem norm_sphereInversion (x : EuclideanSpace ℝ (Fin 4)) :
    ‖sphereInversion x‖ = ‖x‖⁻¹ := by
  rw [sphereInversion, norm_smul, norm_inv, norm_pow, norm_norm, sq, mul_inv, mul_assoc]
  rcases eq_or_ne ‖x‖ 0 with h | h
  · simp [h]
  · rw [inv_mul_cancel₀ h, mul_one]

/-- The inversion in the unit sphere is smooth away from the origin. -/
theorem contDiffOn_sphereInversion :
    ContDiffOn ℝ ∞ sphereInversion {(0 : EuclideanSpace ℝ (Fin 4))}ᶜ :=
  (((contDiff_norm_sq ℝ).contDiffOn).inv fun _ hx =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 hx)).smul contDiffOn_id

/-- The inversion in the unit sphere is an involution away from the origin. -/
theorem sphereInversion_sphereInversion {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) :
    sphereInversion (sphereInversion x) = x := by
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [sphereInversion, norm_sphereInversion, sphereInversion, smul_smul]
  rw [show ((‖x‖⁻¹) ^ 2)⁻¹ * (‖x‖ ^ 2)⁻¹ = 1 by field_simp, one_smul]

/-- The differential of the inversion in the sphere is bijective away from the origin. -/
theorem bijective_fderiv_sphereInversion {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) :
    Bijective (fderiv ℝ sphereInversion x) := by
  have hat : ∀ y : EuclideanSpace ℝ (Fin 4), y ≠ 0 → DifferentiableAt ℝ sphereInversion y :=
    fun y hy => (contDiffOn_sphereInversion.contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
  have hx' : sphereInversion x ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_sphereInversion]
    exact inv_ne_zero (norm_ne_zero_iff.2 hx)
  have h1 := fderiv_comp x (hat _ hx') (hat _ hx)
  have h2 : sphereInversion ∘ sphereInversion =ᶠ[𝓝 x] id := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact sphereInversion_sphereInversion hy
  rw [h2.fderiv_eq, fderiv_id] at h1
  have hi : Injective (fderiv ℝ sphereInversion x) := LeftInverse.injective fun w =>
    (congrArg (fun M : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) => M w) h1).symm
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] (G : TraceGluing T W)

include G

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- Read on the open ball, an immersion has bijective differential. -/
theorem bijective_fderiv_comp_ball {f : W → EuclideanSpace ℝ (Fin 4)}
    (hf : ContMDiff (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ f)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) f x))
    {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ < 1) :
    ContDiffAt ℝ ∞ (f ∘ G.ball) p ∧ Bijective (fderiv ℝ (f ∘ G.ball) p) := by
  have hp' : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 \
      Subtype.val '' T.boundaryTorus 0 := by
    refine ⟨mem_closedBall_zero_iff.2 hp.le, ?_⟩
    rintro ⟨y, -, rfl⟩
    exact hp.ne (mem_sphere_zero_iff_norm.1 y.2)
  have hn : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∈ 𝓝 p :=
    mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hp)) ball_subset_closedBall
  obtain ⟨hc, A, hA, hAb⟩ := G.ball_diffeo p hp'
  refine ⟨contMDiffAt_iff_contDiffAt.1 (hf.contMDiffAt.comp p (hc.contMDiffAt hn)), ?_⟩
  obtain ⟨M, hM, hMw⟩ : ∃ M : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4),
      HasFDerivAt (f ∘ G.ball) M p ∧
        ∀ w, M w = mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) f (G.ball p) (A w) :=
    ⟨(mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) f (G.ball p)).comp A,
      hasMFDerivAt_iff_hasFDerivAt.1
        ((hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp p (hA.hasMFDerivAt hn)), fun _ => rfl⟩
  rw [hM.fderiv]
  have hi : Injective M := fun v w e => by
    rw [hMw, hMw] at e
    exact hAb.1 (hd _ e)
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

/-- **An injective immersion of the trace in `ℝ⁴` gives a slice disc.** -/
theorem isSlice_of_immersion {f : W → EuclideanSpace ℝ (Fin 4)}
    (hf : ContMDiff (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ f) (hfi : Injective f)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) f x)) :
    Knot.IsSlice K := by
  -- we may assume that `f` keeps the orientation at the centre
  suffices key : ∀ f : W → EuclideanSpace ℝ (Fin 4),
      ContMDiff (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ f → Injective f →
      (∀ x, Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) f x)) →
      0 < (fderiv ℝ (f ∘ G.ball) 0).det → Knot.IsSlice K by
    obtain ⟨hc, hb⟩ := G.bijective_fderiv_comp_ball hf hd (p := 0) (by simp)
    have hne : (fderiv ℝ (f ∘ G.ball) 0).det ≠ 0 :=
      (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective
        (fderiv ℝ (f ∘ G.ball) 0 : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
        hb)).ne_zero
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · set R := ((ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)))ᗮ).reflection
      have hR : LinearMap.det R.toLinearMap = -1 := by
        rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
          finrank_span_singleton (by simp), pow_one]
      refine key (fun x => R.toContinuousLinearEquiv (f x))
        (R.toContinuousLinearEquiv.contDiff.contMDiff.comp hf)
        (R.toContinuousLinearEquiv.injective.comp hfi) (fun x => ?_) ?_
      · have := ((R.toContinuousLinearEquiv.hasFDerivAt (x := f x)).hasMFDerivAt.comp x
          (hf.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
        rw [show mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (fun x => R.toContinuousLinearEquiv (f x)) x = _ from this]
        exact R.toContinuousLinearEquiv.injective.comp (hd x)
      · rw [show (fun x => R.toContinuousLinearEquiv (f x)) ∘ G.ball =
          R.toContinuousLinearEquiv ∘ (f ∘ G.ball) from rfl,
          ContinuousLinearEquiv.comp_fderiv]
        show 0 < LinearMap.det (R.toLinearMap ∘ₗ (fderiv ℝ (f ∘ G.ball) 0 :
          EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)))
        rw [LinearMap.det_comp, hR]
        have : LinearMap.det (fderiv ℝ (f ∘ G.ball) 0 :
          EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) < 0 := hneg
        linarith
    · exact key f hf hfi hd hpos
  clear hd hfi hf f
  intro f hf hfi hd hdet
  classical
  have := G.t2Space
  have := G.compactSpace
  have : Nonempty W := ⟨G.ball 0⟩
  obtain ⟨L, O, hL, hO, -, hLi, hLd, hseam, hLg, hout⟩ := G.exists_seamInverse zero_lt_one
  obtain ⟨Λ, U, hU, hΛ, hUseam, hΛeq, hΛtube, hΛd⟩ :=
    G.exists_handleGerm zero_lt_one hL hO hLd hseam hLg hout
  -- the map on a neighbourhood of the ball
  set V : Set (EuclideanSpace ℝ (Fin 4)) := L '' O with hVdef
  have hinv : ∀ y ∈ O, invFunOn L O (L y) = y := fun y hy => hLi.leftInvOn_invFunOn hy
  have hVo : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨Φ, hyΦ, hΦ⟩ := hLd y hy
    have ho : IsOpen (Φ '' (Φ.source ∩ O)) :=
      Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (Φ.open_source.inter hO)
        inter_subset_left
    refine mem_of_superset (ho.mem_nhds ⟨y, ⟨hyΦ, hy⟩, (hΦ hyΦ).symm⟩) ?_
    rintro _ ⟨z, ⟨hzΦ, hzO⟩, rfl⟩
    exact ⟨z, hzO, hΦ hzΦ⟩
  set ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun x => if x ∈ V then f (invFunOn L O x) else f (G.ball x) with hψdef
  have hψball : ∀ x, ‖x‖ ≤ 1 → ψ x = f (G.ball x) := fun x hx => by
    simp only [ψ]
    split_ifs with h
    · obtain ⟨y, hy, rfl⟩ := h
      rw [hinv y hy, hout y hy hx]
    · rfl
  have hψV : ∀ x ∈ V, ψ x = f (invFunOn L O x) := fun x hx => by simp [ψ, hx]
  set B := Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1 ∪ V with hB
  have hψd : ∀ x ∈ B, ContDiffAt ℝ ∞ ψ x ∧ Bijective (fderiv ℝ ψ x) := by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · obtain ⟨h1, h2⟩ := G.bijective_fderiv_comp_ball hf hd (mem_ball_zero_iff.1 hx)
      have he : ψ =ᶠ[𝓝 x] f ∘ G.ball := by
        filter_upwards [isOpen_ball.mem_nhds hx] with z hz
        exact hψball z (mem_ball_zero_iff.1 hz).le
      exact ⟨h1.congr_of_eventuallyEq he, he.fderiv_eq (𝕜 := ℝ) ▸ h2⟩
    · have hld := Manifold.isLocalDiffeomorphAt_invFunOn hO hLi hy (hLd y hy)
      have he : ψ =ᶠ[𝓝 (L y)] f ∘ invFunOn L O := by
        filter_upwards [hVo.mem_nhds ⟨y, hy, rfl⟩] with z hz using hψV z hz
      refine ⟨(contMDiffAt_iff_contDiffAt.1
        (hf.contMDiffAt.comp (L y) hld.contMDiffAt)).congr_of_eventuallyEq he, ?_⟩
      rw [he.fderiv_eq, ← mfderiv_eq_fderiv, mfderiv_comp (L y) (hf.mdifferentiableAt (by simp))
        (hld.mdifferentiableAt (by simp))]
      have hb := (hld.mfderivToContinuousLinearEquiv (by simp)).bijective
      refine ⟨(hd _).comp hb.1, ?_⟩
      exact LinearMap.injective_iff_surjective (V := EuclideanSpace ℝ (Fin 4))
        (f := ((show EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
          (mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) f (invFunOn L O (L y))).comp
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) (invFunOn L O) (L y))) :
          EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))) |>.1 ((hd _).comp hb.1)
  have hψi : InjOn ψ B := by
    have hmixed : ∀ a b, ‖a‖ < 1 → b ∈ V → ψ a = ψ b → a = b := by
      rintro a _ ha ⟨y, hy, rfl⟩ e
      rw [hψball a ha.le, hψV _ ⟨y, hy, rfl⟩, hinv y hy] at e
      have e' := hfi e
      rw [← e', hLg a (mem_closedBall_zero_iff.2 ha.le) (by rw [e']; exact hy)]
    rintro a (ha | ha) b (hb | hb) e
    · rw [hψball a (mem_ball_zero_iff.1 ha).le, hψball b (mem_ball_zero_iff.1 hb).le] at e
      exact G.injOn_ball (ball_subset_closedBall ha) (ball_subset_closedBall hb) (hfi e)
    · exact hmixed a b (mem_ball_zero_iff.1 ha) hb e
    · exact (hmixed b a (mem_ball_zero_iff.1 hb) ha e.symm).symm
    · obtain ⟨y, hy, rfl⟩ := ha
      obtain ⟨z, hz, rfl⟩ := hb
      rw [hψV _ ⟨y, hy, rfl⟩, hψV _ ⟨z, hz, rfl⟩, hinv y hy, hinv z hz] at e
      rw [hfi e]
  -- pull the ball inwards away from the knot
  have hsV : seamSet T 0 ⊆ V := fun p hp => ⟨G.ball p, hseam p hp, hLg p (by
    obtain ⟨q, -, rfl⟩ := hp
    exact mem_closedBall_zero_iff.2 (norm_tubePoint T q).le) (hseam p hp)⟩
  obtain ⟨χ, hχ, hχI, hχ1, C, -, hCV, hχ0⟩ :=
    Manifold.exists_contDiff_eq_one_near (isCompact_seamSet T 0) hVo hsV
  set g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun x => (1 - χ x) • x with hgdef
  have hg : ContDiff ℝ ∞ g := (contDiff_const.sub hχ).smul contDiff_id
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4))
      2).exists_bound_of_continuousOn
    (hg.continuous_fderiv (by simp)).continuousOn
  set ε : ℝ := 1 / (|M| + 2) with hεdef
  have hε : 0 < ε := by positivity
  have hεM : ε * |M| < 1 := by
    rw [hεdef, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith [abs_nonneg M]
  have hε1 : ε < 1 := by
    rw [hεdef, div_lt_one (by positivity)]
    linarith [abs_nonneg M]
  set S : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun x => x - ε • g x with hSdef
  have hS : ContDiff ℝ ∞ S := contDiff_id.sub (hg.const_smul ε)
  have hSc : ∀ x, S x = (1 - ε * (1 - χ x)) • x := fun x => by
    simp only [S, g]
    rw [smul_smul, sub_smul (1 : ℝ), one_smul]
  have hSle : ∀ x, ‖S x‖ ≤ ‖x‖ := fun x => by
    rw [hSc, norm_smul, Real.norm_eq_abs]
    refine mul_le_of_le_one_left (norm_nonneg x) (abs_le.2 ⟨?_, ?_⟩) <;>
      nlinarith [(hχI x).1, (hχI x).2]
  have hSfix : ∀ x, χ x = 1 → S x = x := fun x h => by rw [hSc, h]; simp
  have hSd : ∀ x, HasFDerivAt S (ContinuousLinearMap.id ℝ _ - ε • fderiv ℝ g x) x := fun x =>
    (hasFDerivAt_id x).sub ((hg.differentiable (by simp) x).hasFDerivAt.const_smul ε)
  have hgb : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 2, ‖fderiv ℝ g x‖ ≤ |M| := fun x hx =>
    (hM x (ball_subset_closedBall hx)).trans (le_abs_self M)
  have hSi : InjOn S (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 2) := by
    intro x hx y hy e
    have h1 : ‖g x - g y‖ ≤ |M| * ‖x - y‖ :=
      (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hg.differentiable (by simp) z) hgb hy hx
    have h2 : x - y = ε • (g x - g y) := by
      rw [smul_sub]
      exact sub_eq_sub_iff_sub_eq_sub.1 e
    have h3 : ‖x - y‖ ≤ ε * |M| * ‖x - y‖ := by
      calc ‖x - y‖ = ε * ‖g x - g y‖ := by rw [h2, norm_smul, Real.norm_of_nonneg hε.le]
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hε.le
    have h4 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h4)
  have hSb : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 2, Bijective (fderiv ℝ S x) := by
    intro x hx
    rw [(hSd x).fderiv]
    have hi : Injective (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) -
        ε • fderiv ℝ g x : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h2 : v = ε • fderiv ℝ g x v := sub_eq_zero.1 hv
      have h3 : ‖v‖ ≤ ε * |M| * ‖v‖ := by
        calc ‖v‖ = ε * ‖fderiv ℝ g x v‖ := by
              conv_lhs => rw [h2, norm_smul, Real.norm_of_nonneg hε.le]
          _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (((fderiv ℝ g x).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (hgb x hx) (norm_nonneg v))) hε.le
      have h4 : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
      exact norm_eq_zero.1 h4
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  have hψc : ContDiffOn ℝ ∞ ψ B := fun x hx => (hψd x hx).1.contDiffWithinAt
  set W₁ := Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 2 ∩ S ⁻¹' B with hW₁
  have hW₁o : IsOpen W₁ := isOpen_ball.inter ((isOpen_ball.union hVo).preimage hS.continuous)
  have hcl : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊆ W₁ := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    refine ⟨mem_ball_zero_iff.2 (by linarith), ?_⟩
    rcases (hχI x).2.lt_or_eq with hlt | heq
    · refine Or.inl (mem_ball_zero_iff.2 ?_)
      rw [hSc, norm_smul, Real.norm_eq_abs, abs_of_pos (by nlinarith [(hχI x).1])]
      rcases eq_or_ne ‖x‖ 0 with h0 | h0
      · rw [h0, mul_zero]
        exact one_pos
      · have : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm h0)
        have : 0 < ε * (1 - χ x) := mul_pos hε (by linarith)
        nlinarith
    · refine Or.inr ?_
      rw [hSfix x heq]
      refine hCV (by_contra fun h => ?_)
      rw [hχ0 x h] at heq
      exact zero_ne_one heq
  have hS0 : S 0 = 0 := by simp [hSc]
  obtain ⟨Θ₀, hΘ₀, hΘ₀eq⟩ := Manifold.exists_supportedFamily_eqOn_ball (ψ := ψ ∘ S) hW₁o hcl
    (hψc.comp hS.contDiffOn fun x hx => hx.2)
    (fun x hx y hy e => hSi hx.1 hy.1 (hψi hx.2 hy.2 e))
    (fun x hx => by
      rw [fderiv_comp x ((hψd _ hx.2).1.differentiableAt (by simp)) (hS.differentiable (by simp) x)]
      exact (hψd _ hx.2).2.comp (hSb x hx.1))
    (by
      have h0B : S 0 ∈ B := by rw [hS0]; exact Or.inl (mem_ball_self one_pos)
      rw [fderiv_comp (0 : EuclideanSpace ℝ (Fin 4)) ((hψd _ h0B).1.differentiableAt (by simp))
        (hS.differentiable (by simp) _), hS0]
      have he : ψ =ᶠ[𝓝 0] f ∘ G.ball := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
        exact hψball z (mem_ball_zero_iff.1 hz).le
      rw [he.fderiv_eq]
      show 0 < LinearMap.det ((fderiv ℝ (f ∘ G.ball) 0 :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ
          (fderiv ℝ S 0 : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)))
      rw [LinearMap.det_comp]
      refine mul_pos hdet ?_
      have hg0 : fderiv ℝ g 0 = (1 - χ 0) • ContinuousLinearMap.id ℝ _ := by
        have h := ((hasFDerivAt_const (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 4))).sub
          (hχ.differentiable (by simp) 0).hasFDerivAt).smul
          (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 4)))
        refine h.fderiv.trans ?_
        ext v
        simp
      rw [(hSd 0).fderiv, hg0, smul_smul]
      rw [show ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) -
        (ε * (1 - χ 0)) • ContinuousLinearMap.id ℝ _ :
          EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :
          EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
          (1 - ε * (1 - χ 0)) • LinearMap.id from LinearMap.ext fun v => by simp [sub_smul],
        LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos (by nlinarith [(hχI 0).1, (hχI 0).2]) _)
  obtain ⟨Θi, hΘi, hΘinv⟩ := hΘ₀.exists_inverse
  set Θ := Θi 1 with hΘdef
  have hkey : ∀ᶠ x in 𝓝ˢ (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1), Θ (ψ (S x)) = x :=
    hΘ₀eq.mono fun x hx => by
      rw [show ψ (S x) = Θ₀ 1 x from hx.symm]
      exact (hΘinv 1 x).1
  -- the disc outside the ball
  set F : W → EuclideanSpace ℝ (Fin 4) := fun x => Θ (f x) with hFdef
  have hF : ContMDiff (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ F :=
    (hΘi.contDiff 1).contMDiff.comp hf
  have hFd : ∀ x, Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) F x) := fun x => by
    have := ((((hΘi.contDiff 1).differentiable (by simp) (f x))).hasFDerivAt.hasMFDerivAt.comp x
      (hf.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [show mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) F x = _ from this]
    exact (hΘi.bijective_fderiv 1 (f x)).1.comp (hd x)
  set d : ℂ → EuclideanSpace ℝ (Fin 4) := fun z => F (G.handle (z, 0)) with hddef
  set D := closedBall (0 : ℂ) 1 with hDdef
  have hoff : ∀ z : ℂ, ((z, 0) : ℂ × ℂ) ∉ sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1 := fun z h => by
    simpa using h.2
  have hzD : ∀ {z : ℂ}, z ∈ D → ((z, 0) : ℂ × ℂ) ∈
      (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) \ (sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1) :=
    fun hz => ⟨⟨hz, mem_closedBall_self zero_le_one⟩, hoff _⟩
  have hι : ∀ z : ℂ, HasFDerivAt (fun z : ℂ => ((z, 0) : ℂ × ℂ))
      ((ContinuousLinearMap.id ℝ ℂ).prod 0) z := fun z =>
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const 0 z)
  have hdsmooth : ContDiffOn ℝ ∞ d D := fun z hz =>
    ContDiffWithinAt.comp (g := F ∘ G.handle) (f := fun y : ℂ => ((y, 0) : ℂ × ℂ))
      (t := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) z
      (contMDiffWithinAt_iff_contDiffWithinAt.1
        (hF.contMDiffAt.comp_contMDiffWithinAt _ (G.handle_diffeo _ (hzD hz)).1))
      (contDiff_id.prodMk contDiff_const).contDiffWithinAt
      fun y hy => ⟨hy, mem_closedBall_self zero_le_one⟩
  have hdinj : InjOn d D := fun z hz y hy e => by
    have := G.injOn_handle (hzD hz).1 (hzD hy).1 (hfi ((hΘi.bijective 1).1 e))
    exact congrArg Prod.fst this
  have hdout : ∀ z : ℂ, ‖z‖ < 1 → 1 < ‖d z‖ := by
    intro z hz
    by_contra hle
    rw [not_lt] at hle
    have h1 : Θ (ψ (S (d z))) = d z :=
      hkey.self_of_nhdsSet _ (mem_closedBall_zero_iff.2 hle)
    have h2 := (hΘi.bijective 1).1 h1
    have hS1 : ‖S (d z)‖ ≤ 1 := (hSle _).trans hle
    rw [hψball _ hS1] at h2
    exact G.ball_ne_handle hS1 (by simpa using hz) (by simp) (hfi h2)
  have hdK : ∀ θ : ℝ, d (Complex.exp (θ * Complex.I)) = K 0 θ := by
    intro θ
    have hp : tubePoint T (Circle.exp θ, 0) = K 0 θ := by
      rw [tubePoint_exp, T.core]
    have hpmem : tubePoint T (Circle.exp θ, 0) ∈ seamSet T 0 :=
      ⟨_, ⟨mem_univ _, mem_closedBall_self le_rfl⟩, rfl⟩
    have hn := (norm_tubePoint T (Circle.exp θ, 0)).le
    have h1 : Θ (ψ (S (tubePoint T (Circle.exp θ, 0)))) = tubePoint T (Circle.exp θ, 0) :=
      hkey.self_of_nhdsSet _ (mem_closedBall_zero_iff.2 hn)
    rw [hSfix _ (hχ1.self_of_nhdsSet _ hpmem), hψball _ hn, G.ball_tubePoint (by simp), hp] at h1
    exact h1
  -- an extension across the circle
  obtain ⟨e, he', heq⟩ := hdsmooth.exists_contDiff_eqOn_closedBall
  have hude : UniqueDiffOn ℝ D :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by simp [D, interior_closedBall])
  have hder : ∀ z ∈ D, ∀ {φ : ℂ → EuclideanSpace ℝ (Fin 4)} {M : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)},
      HasFDerivWithinAt φ M D z → φ =ᶠ[𝓝[D] z] d → φ z = d z → fderiv ℝ e z = M := by
    intro z hz φ M hφ hev hzz
    refine (hude z hz).eq ((he'.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
      (hφ.congr_of_eventuallyEq ?_ (by rw [hzz, heq hz]))
    filter_upwards [hev, self_mem_nhdsWithin] with y hy hyD
    rw [hy, heq hyD]
  have heinj : ∀ z ∈ D, Injective (fderiv ℝ e z) := by
    intro z hz
    obtain ⟨-, A, hA, hAb⟩ := G.handle_diffeo _ (hzD hz)
    obtain ⟨M, hM, hMw⟩ : ∃ M : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4),
        HasFDerivWithinAt (F ∘ G.handle) M (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) (z, 0) ∧
          ∀ w, M w = mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) F (G.handle (z, 0)) (A w) :=
      ⟨(mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) F (G.handle (z, 0))).comp A,
        hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
          ((hF.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt _ hA),
        fun _ => rfl⟩
    rw [hder z hz (HasFDerivWithinAt.comp (g := F ∘ G.handle)
      (f := fun y : ℂ => ((y, 0) : ℂ × ℂ)) (t := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) z hM
      (hι z).hasFDerivWithinAt fun y hy => ⟨hy, mem_closedBall_self zero_le_one⟩)
      EventuallyEq.rfl rfl]
    intro v w hvw
    simp only [ContinuousLinearMap.comp_apply, hMw] at hvw
    exact congrArg Prod.fst (hAb.1 (hFd _ hvw))
  have hsign : ∀ z : ℂ, ‖z‖ = 1 → ‖e z‖ = 1 ∧ ⟪e z, fderiv ℝ e z z⟫_ℝ < 0 := by
    intro z hz
    obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff z).1 hz
    set z := Complex.exp (θ * Complex.I)
    have hzmem : z ∈ D := mem_closedBall_zero_iff.2 hz.le
    set a : Circle := Circle.exp θ
    have hza : (a : ℂ) = z := rfl
    have hUq : ((z, 0) : ℂ × ℂ) ∈ U := hza ▸ hUseam a 0 (by simp)
    have hp : Λ (z, 0) = K 0 θ := by
      rw [← hza, hΛtube a 0 (hUseam a 0 (by simp)) (by simp), tubePoint_exp, T.core]
    have hnear : (fun y : ℂ => Λ (y, 0)) =ᶠ[𝓝[D] z] d := by
      have hc : ContinuousAt (fun y : ℂ => Λ (y, 0)) z :=
        (hΛ.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
      have hpS : Λ (z, 0) ∈ seamSet T 0 := by
        rw [hp, ← T.core 0 θ, ← tubePoint_exp]
        exact ⟨_, ⟨mem_univ _, mem_closedBall_self le_rfl⟩, rfl⟩
      have hcl1 : ∀ᶠ x in 𝓝 (Λ (z, 0)), Θ (ψ (S x)) = x :=
        (eventually_nhdsSet_iff_forall.1 hkey) _ (by
          rw [hp]
          exact sphere_subset_closedBall (K 0 θ).2)
      have hcl2 : ∀ᶠ x in 𝓝 (Λ (z, 0)), χ x = 1 := (eventually_nhdsSet_iff_forall.1 hχ1) _ hpS
      filter_upwards [nhdsWithin_le_nhds (hc.eventually (hcl1.and hcl2)),
        nhdsWithin_le_nhds ((hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds hUq),
        self_mem_nhdsWithin] with y ⟨hy1, hy2⟩ hyU hyD
      have hyU' : ((y, 0) : ℂ × ℂ) ∈ U := hyU
      obtain ⟨hO', hΛy⟩ := hΛeq _ hyU' (mem_closedBall_zero_iff.1 hyD) (by simp)
      show Λ (y, 0) = Θ (f (G.handle (y, 0)))
      rw [hSfix _ hy2] at hy1
      rw [← hy1, hΛy, hψV _ ⟨_, hO', rfl⟩, hinv _ hO']
    have hzz : Λ (z, 0) = d z := by rw [hp, hdK θ]
    refine ⟨?_, ?_⟩
    · rw [heq hzmem, ← hzz, hp]
      exact mem_sphere_zero_iff_norm.1 (K 0 θ).2
    · rw [heq hzmem, ← hzz, hder z hzmem (φ := fun y => Λ (y, 0))
        (((hΛ.differentiable (by simp) _).hasFDerivAt.comp z (hι z)).hasFDerivWithinAt) hnear hzz]
      simpa [hza] using (hΛd a 0 (by simp)).2
  -- invert it into the ball
  have hege : ∀ z ∈ D, 1 ≤ ‖e z‖ := fun z hz => by
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · rw [heq hz]; exact (hdout z h).le
    · exact (hsign z h).1.ge
  have hene : ∀ z ∈ D, e z ≠ 0 := fun z hz h => by
    have := hege z hz
    rw [h, norm_zero] at this
    exact absurd this (by norm_num)
  set U' : Set ℂ := e ⁻¹' {0}ᶜ
  have hU' : IsOpen U' := isOpen_compl_singleton.preimage he'.continuous
  have hJat : ∀ x : EuclideanSpace ℝ (Fin 4), x ≠ 0 → DifferentiableAt ℝ sphereInversion x :=
    fun x hx => (contDiffOn_sphereInversion.contDiffAt
      (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
  refine Knot.isSlice_of_disc (D := fun z => sphereInversion (e z)) hU' hene
    (contDiffOn_sphereInversion.comp he'.contDiffOn fun z hz => hz) ?_ ?_ ?_ ?_ ?_
  · intro z hz y hy h
    simp only at h
    apply hdinj hz hy
    rw [← heq hz, ← heq hy, ← sphereInversion_sphereInversion (hene z hz),
      ← sphereInversion_sphereInversion (hene y hy), h]
  · intro z hz
    have hne := hene z hz
    rw [show (fun z => sphereInversion (e z)) = sphereInversion ∘ e from rfl,
      fderiv_comp z (hJat _ hne) (he'.differentiable (by simp) z)]
    exact (bijective_fderiv_sphereInversion hne).1.comp (heinj z hz)
  · intro z hz
    show ‖sphereInversion (e z)‖ < 1
    rw [norm_sphereInversion, heq (mem_closedBall_zero_iff.2 hz.le)]
    exact inv_lt_one_of_one_lt₀ (hdout z hz)
  · intro θ
    show sphereInversion (e (Complex.exp (θ * Complex.I))) = _
    rw [heq (mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I θ).le), hdK θ,
      sphereInversion, mem_sphere_zero_iff_norm.1 (K 0 θ).2]
    simp
  · intro z hz
    obtain ⟨h1, h2⟩ := hsign z hz
    have hne := hene z (mem_closedBall_zero_iff.2 hz.le)
    have hl : HasDerivAt (fun t : ℝ => t • z) z 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
    have hde := ((he'.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 1 hl
      (one_smul ℝ z).symm).norm_sq
    have hJd := ((((hJat _ hne).comp z (he'.differentiable (by simp)
        z)).hasFDerivAt).comp_hasDerivAt_of_eq
      1 hl (one_smul ℝ z).symm).norm_sq
    have hinvd := hde.inv (by simp [h1])
    have heq' : (fun t : ℝ => ‖(sphereInversion ∘ e) (t • z)‖ ^ 2) =
        fun t : ℝ => (‖e (t • z)‖ ^ 2)⁻¹ := funext fun t => by
      rw [comp_apply, norm_sphereInversion, inv_pow]
    simp only [comp_def] at hJd hinvd hde heq'
    rw [heq'] at hJd
    have := hJd.unique hinvd
    simp only [one_smul, h1, one_pow, div_one] at this
    show 0 < ⟪sphereInversion (e z), fderiv ℝ (fun z => sphereInversion (e z)) z z⟫_ℝ
    linarith

end Kirby.TraceGluing
