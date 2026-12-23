import Canon.Lemmas.Links.Proofs.Skein.AnnulusCollar
import Canon.Lemmas.Links.Proofs.Skein.SmoothDisc
import Canon.Lemmas.Surface.SmoothPrimitiveTopology
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.AnnulusMotion
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Transplant
import Canon.Other.Proofs.Lemmas.Topology.Plane.BandStraightening

/-!
# Smooth curves that cobound an annulus cobound a smooth annulus

Two smooth simple closed curves in the interior of a surface, orientable or not, that are the
boundary circles of a topologically embedded closed annulus are the boundary circles of a smoothly
embedded one. The annulus lies in the domain of a smooth chart with values in a ring of the plane,
where a diffeomorphism makes both curves round.

## Main results

* `Published.Links.SmoothAnnulus.exists_partialDiffeomorph`: smoothing a chart.
* `Published.Links.SmoothAnnulus.exists_diffeomorph_ring`: the statement in the plane.
* `Published.Links.SmoothAnnulus.coboundSmoothAnnulus_iff_coboundAnnulus`: the theorem.
-/

noncomputable section

open Set Metric Function TopologicalSpace Topology
open scoped Manifold ContDiff

namespace Published.Links.SmoothAnnulus

/-- A local diffeomorphism of the plane is smooth with bijective differential. -/
theorem isRegularAt_of_isLocalDiffeomorphAt {f : ℂ → ℂ} {z : ℂ}
    (h : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z) : Canon.IsRegularAt f z := by
  refine ⟨h.contMDiffAt.contDiffAt, ?_⟩
  rw [← mfderiv_eq_fderiv, ← h.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (h.mfderivToContinuousLinearEquiv (by simp)).bijective

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **Smoothing a chart.** A compact set of interior points in the domain of a topological chart of
a surface, with values in the plane, lies in the domain of a smooth one. -/
theorem exists_partialDiffeomorph (φ : OpenPartialHomeomorph F ℂ) {K : Set F} (hK : IsCompact K)
    (hKφ : K ⊆ φ.source) (hint : ∀ x ∈ K, (𝓡∂ 2).IsInteriorPoint x) (hne : K.Nonempty) :
    ∃ Φ : PartialDiffeomorph (𝓡∂ 2) 𝓘(ℝ, ℂ) F ℂ ∞, K ⊆ Φ.source := by
  have : LocallyCompactSpace F := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  have : Nonempty F := hne.to_type
  let 𝒜 : Set (OpenPartialHomeomorph F ℂ) :=
    range fun Φ : PartialDiffeomorph (𝓡∂ 2) 𝓘(ℝ, ℂ) F ℂ ∞ => Φ.toOpenPartialHomeomorph
  have h𝒜 : Canon.IsSmoothFamily 𝒜 := by
    rintro _ ⟨Φ, rfl⟩ x hx _ ⟨Ψ, rfl⟩ hx'
    have hd' : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ Ψ.symm (Ψ x) :=
      ⟨Ψ.symm, Ψ.map_source hx', fun _ _ => rfl⟩
    have hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Φ ∘ Ψ.symm) (Ψ x) := by
      refine hd'.comp (K := 𝓘(ℝ, ℂ)) (P := ℂ) ⟨Φ, ?_, fun _ _ => rfl⟩
      rwa [show Ψ.symm (Ψ x) = x from Ψ.left_inv hx']
    exact isRegularAt_of_isLocalDiffeomorphAt hd
  obtain ⟨f, hfc, hfi, O, hO, hOφ, hKO, hreg⟩ := Canon.exists_isAdjustedNear h𝒜 φ hK hKφ
    fun x hx => by
      obtain ⟨Φ, hΦ⟩ := Canon.exists_planeDiffeomorph (hint x hx)
      exact ⟨_, ⟨Φ, rfl⟩, hΦ⟩
  have hf : IsLocalDiffeomorphOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f (O ∩ (𝓡∂ 2).interior F) := by
    rintro ⟨x, hx⟩
    obtain ⟨Φ, hΦ⟩ := Canon.exists_planeDiffeomorph (I := 𝓡∂ 2) hx.2
    have hl := Canon.isLocalDiffeomorphAt_of_isRegularAt (f := f ∘ Φ.symm)
      (Φ.toOpenPartialHomeomorph.isOpen_inter_preimage_symm hO) (fun u hu => by
        have h := hreg _ hu.2 _ ⟨Φ, rfl⟩ (Φ.map_target hu.1)
        have hu' : Φ (Φ.symm u) = u := Φ.right_inv hu.1
        exact hu' ▸ h) (z := Φ x) ⟨Φ.map_source hΦ, by
          show Φ.symm (Φ x) ∈ O
          rw [show Φ.symm (Φ x) = x from Φ.left_inv hΦ]
          exact hx.1⟩
    refine IsLocalDiffeomorphAt.congr_of_eventuallyEq (f := (f ∘ Φ.symm) ∘ Φ)
      (IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ, ℂ)) (P := ℂ) ⟨Φ, hΦ, fun _ _ => rfl⟩ hl) ?_
    filter_upwards [Φ.open_source.mem_nhds hΦ] with y hy
    exact congrArg f (Φ.left_inv hy).symm
  exact ⟨hf.toPartialDiffeomorphOfInjOn (hfi.mono (inter_subset_left.trans hOφ))
    (hO.inter ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp))), fun x hx => ⟨hKO hx, hint x hx⟩⟩

/-- A smooth chart defined near a round ring of the plane makes a smooth annulus of it. -/
theorem coboundSmoothAnnulus_image_sphere (Θ : PartialDiffeomorph 𝓘(ℝ, ℂ) (𝓡∂ 2) ℂ F ∞) {r : ℝ}
    (h0 : 0 < r) (h1 : r < 1) (hΘ : closedBall 0 1 \ ball 0 r ⊆ Θ.source) :
    Surface.CoboundSmoothAnnulus (Θ '' sphere 0 r) (Θ '' sphere 0 1) := by
  obtain ⟨δ, hδ, hδΘ⟩ := ((isCompact_closedBall (0 : ℂ) 1).diff isOpen_ball
    ).exists_thickening_subset_open Θ.open_source hΘ
  -- the punctured plane, squeezed into a neighbourhood of the ring
  set ε := min δ r
  have hε : 0 < ε := lt_min hδ h0
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεr : ε ≤ r := min_le_right _ _
  obtain ⟨ρ, hρ, hρm, hρid, -⟩ := Canon.PlaneCurves.exists_radialSqueeze (a := r - ε / 2)
    (a' := r - ε / 3) (b' := 1 + ε / 3) (b := 1 + ε / 2) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hρΘ : ∀ z, z ≠ 0 → ρ z ∈ Θ.source := fun z hz => by
    refine hδΘ (mem_thickening_iff.2 ?_)
    have h := hρm z hz
    set w := ρ z
    have hw : 0 < ‖w‖ := by linarith [h.1]
    set m := max r (min ‖w‖ 1)
    have hm0 : r ≤ m := le_max_left _ _
    have hm1 : m ≤ 1 := max_le h1.le (min_le_right _ _)
    have hn : ‖((m / ‖w‖ : ℝ) : ℂ) * w‖ = m := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hw.ne']
    refine ⟨((m / ‖w‖ : ℝ) : ℂ) * w, ⟨mem_closedBall_zero_iff.2 (hn.trans_le hm1),
      fun hb => (mem_ball_zero_iff.1 hb).not_ge (hn.symm ▸ hm0)⟩, ?_⟩
    have hd : dist w (((m / ‖w‖ : ℝ) : ℂ) * w) = |‖w‖ - m| := by
      rw [dist_eq_norm, ← one_sub_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      nth_rw 2 [← abs_of_pos hw]
      rw [← abs_mul, sub_mul, one_mul, div_mul_cancel₀ _ hw.ne']
    rw [hd, abs_lt]
    constructor
    · rcases max_choice r (min ‖w‖ 1) with hm | hm
      · linarith [h.1, show m = r from hm]
      · linarith [show m = _ from hm, min_le_left ‖w‖ 1]
    · rcases min_choice ‖w‖ 1 with hm | hm
      · linarith [le_max_right r (min ‖w‖ 1)]
      · linarith [le_max_right r (min ‖w‖ 1), h.2]
  -- polar coordinates on the ring
  have hlog : Real.log r < 0 := Real.log_neg h0 h1
  let L : ℝ × ℝ →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (2 * Real.pi * Complex.I : ℂ) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Real.log r : ℂ)
  have hLre : ∀ p, (L p).re = -(p.2 * Real.log r) := fun p => by simp [L]
  have hLim : ∀ p, (L p).im = p.1 * (2 * Real.pi) := fun p => by simp [L]
  let P : ℝ × ℝ → ℂ := fun p => Complex.exp (L p + Real.log r)
  have hPn : ∀ p, ‖P p‖ = Real.exp ((1 - p.2) * Real.log r) := fun p => by
    rw [Complex.norm_exp, Complex.add_re, hLre, Complex.ofReal_re]
    ring_nf
  have hP0 : ∀ p, P p ≠ 0 := fun p => Complex.exp_ne_zero _
  have hPr : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ‖P (s, t)‖ ∈ Icc r 1 := fun s t ht => by
    rw [hPn]
    refine ⟨?_, Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) hlog.le)⟩
    conv_lhs => rw [← Real.exp_log h0]
    exact Real.exp_le_exp.2 (by nlinarith [ht.1])
  have hρP : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ρ (P (s, t)) = P (s, t) := fun s t ht =>
    hρid _ ⟨by linarith [(hPr s t ht).1], by linarith [(hPr s t ht).2]⟩
  have hPΘ : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, P (s, t) ∈ Θ.source := fun s t ht =>
    hρP s t ht ▸ hρΘ _ (hP0 _)
  have hPs : ContDiff ℝ ∞ P := (L.contDiff.add contDiff_const).cexp
  have hsurj : ∀ z ≠ 0, ∀ t, ‖z‖ = Real.exp ((1 - t) * Real.log r) → ∃ s, P (s, t) = z := by
    intro z hz t ht
    refine ⟨z.arg / (2 * Real.pi), ?_⟩
    conv_rhs => rw [← Complex.exp_log hz]
    refine congrArg Complex.exp (Complex.ext ?_ ?_)
    · rw [Complex.add_re, hLre, Complex.ofReal_re, Complex.log_re, ht, Real.log_exp]
      ring
    · rw [Complex.add_im, hLim, Complex.ofReal_im, Complex.log_im, add_zero,
        div_mul_cancel₀ _ (by positivity)]
  have hcirc : ∀ t ∈ Icc (0 : ℝ) 1, (range fun s => (Θ ∘ ρ ∘ P) (s, t)) =
      Θ '' sphere 0 (Real.exp ((1 - t) * Real.log r)) := fun t ht => by
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨P (s, t), mem_sphere_zero_iff_norm.2 (hPn _), congrArg Θ (hρP s t ht).symm⟩
    · rintro ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      obtain ⟨s, rfl⟩ := hsurj z (norm_pos_iff.1 (hz ▸ Real.exp_pos _)) t hz
      exact ⟨s, congrArg Θ (hρP s t ht)⟩
  refine ⟨Θ ∘ ρ ∘ P, ?_, fun s t => ?_, fun s t ht => ?_, fun s s' t ht t' ht' h => ?_, ?_, ?_⟩
  · exact Θ.contMDiffOn_toFun.comp_contMDiff (hρ.comp_contDiff hPs hP0).contMDiff
      fun p => hρΘ _ (hP0 p)
  · refine congrArg (Θ ∘ ρ) (Complex.exp_eq_exp_iff_exists_int.2 ⟨1, Complex.ext ?_ ?_⟩)
    · simp [hLre]
    · simp [hLim]
      ring
  · have hP : P =ᶠ[𝓝 (s, t)] ρ ∘ P := by
      filter_upwards [hPs.continuous.norm.continuousAt.eventually_mem (Icc_mem_nhds
        (by linarith [(hPr s t ht).1] : r - ε / 3 < ‖P (s, t)‖)
        (by linarith [(hPr s t ht).2] : ‖P (s, t)‖ < 1 + ε / 3))] with p hp
      exact (hρid _ hp).symm
    have hΘl : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ Θ (P (s, t)) :=
      ⟨Θ, hPΘ s t ht, fun _ _ => rfl⟩
    have hPd : HasFDerivAt P (P (s, t) • L) (s, t) := (L.hasFDerivAt.add_const _).cexp
    have hmf : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (Θ ∘ ρ ∘ P) (s, t) =
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) Θ (P (s, t))).comp (P (s, t) • L) := by
      rw [(hP.fun_comp Θ).symm.mfderiv_eq]
      exact ((hΘl.mdifferentiableAt (by simp)).hasMFDerivAt.comp (s, t) hPd.hasMFDerivAt).mfderiv
    rw [hmf]
    refine Injective.comp (g := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) Θ (P (s, t))) ?_ (f := P (s, t) • L) ?_
    · rw [← hΘl.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (hΘl.mfderivToContinuousLinearEquiv (by simp)).injective
    · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hv0 : L v = 0 := (smul_eq_zero.1 hv).resolve_left (hP0 _)
      refine Prod.ext ?_ ?_
      · simpa [hv0] using hLim v
      · simpa [hv0, hlog.ne] using hLre v
  · have hPP : P (s, t) = P (s', t') := by
      refine Θ.injOn (hPΘ s t ht) (hPΘ s' t' ht') ?_
      rw [← hρP s t ht, ← hρP s' t' ht']
      exact h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hPP
    have hre := congrArg Complex.re hn
    have him := congrArg Complex.im hn
    simp [hLre, hLim] at hre him
    refine ⟨hre.resolve_right (by rintro (h | h | h) <;> linarith), -n,
      mul_right_cancel₀ Real.two_pi_pos.ne' ?_⟩
    push_cast
    linarith
  · simpa [Real.exp_log h0] using hcirc 0 ⟨le_rfl, zero_le_one⟩
  · simpa using hcirc 1 ⟨zero_le_one, le_rfl⟩

open scoped Pointwise in
/-- **The smooth annulus theorem in the plane.** Two smooth simple closed curves that are the images
of two concentric circles under an embedding of a closed disc are also the images of two concentric
circles under a diffeomorphism of the plane, which carries the ring between these to the image of
the ring between those. -/
theorem exists_diffeomorph_ring {c c' : ℝ → ℂ} (hc : Canon.PlaneCurves.IsLoop c)
    (hc' : Canon.PlaneCurves.IsLoop c') {G : ℂ → ℂ} (hG : ContinuousOn G (closedBall 0 2))
    (hGi : InjOn G (closedBall 0 2)) (h1 : G '' sphere 0 1 = range c)
    (h2 : G '' sphere 0 2 = range c') :
    ∃ (Ψ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (r : ℝ), 0 < r ∧ r < 1 ∧ Ψ '' sphere 0 r = range c ∧
      Ψ '' sphere 0 1 = range c' ∧ Ψ '' (closedBall 0 1 \ ball 0 r) = G '' Canon.closedRing := by
  -- circles with the same image bound discs with the same image
  have hball : ∀ (Ψ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) {r R : ℝ}, 0 < r → 0 < R → R ≤ 2 →
      Ψ '' sphere 0 r = G '' sphere 0 R → Ψ '' ball 0 r = G '' ball 0 R := by
    intro Ψ r R hr hR hR2 h
    have hs : closedBall (0 : ℂ) R ⊆ closedBall 0 2 := closedBall_subset_closedBall hR2
    have hrR : r / R ≠ 0 := (div_pos hr hR).ne'
    have himg : ∀ s : Set ℂ, (fun z => Ψ ((r / R) • z)) '' s = Ψ '' ((r / R) • s) := fun s => by
      rw [← image_smul, image_image]
    have := Canon.image_ball_eq_of_image_sphere (F := fun z => Ψ ((r / R) • z)) (G := G) (R := R)
      (Ψ.continuous.comp (continuous_const_smul _)).continuousOn
      (Ψ.injective.comp (smul_right_injective ℂ hrR)).injOn (hG.mono hs) (hGi.mono hs) (by
        rw [himg, smul_sphere' hrR, smul_zero, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hR.ne', h])
    rw [← this, himg, _root_.smul_ball hrR, smul_zero, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hR.ne']
  -- the outer curve is straightened first
  obtain ⟨T, -, hT⟩ := hc'.exists_motion_image_sphere
  let Φ₁ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
    ⟨⟨T.toFun 1, T.invFun 1, T.left_inv 1, T.right_inv 1⟩, T.contMDiff_toFun_apply 1,
      T.contMDiff_invFun_apply 1⟩
  have hΦ₁ : Φ₁ '' ball 0 1 = G '' ball 0 2 :=
    hball Φ₁ one_pos two_pos le_rfl ((show Φ₁ '' sphere 0 1 = range c' from hT).trans h2.symm)
  -- the inner curve is straightened inside
  let e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univUnitBall
  have het : e.target = ball 0 1 := rfl
  have hes : ∀ z, z ∈ e.source := fun z => mem_univ z
  let P : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
      contMDiffOn_invFun := OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn }
  have hl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Φ₁ ∘ e) := fun z =>
    IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ, ℂ)) (P := ℂ) ⟨P, hes z, fun _ _ => rfl⟩
      (Φ₁.isLocalDiffeomorph _)
  obtain ⟨d, hd, hdc⟩ := SmoothDisc.exists_isLoop_comp_eq hl
    (Φ₁.injective.comp (fun z w h => e.injOn (hes z) (hes w) h)) hc.contDiff.contMDiff hc.periodic
    (fun t => (injective_iff_map_eq_zero _).2 fun v hv => by
      rw [mfderiv_eq_fderiv] at hv
      exact (smul_eq_zero.1 (fderiv_eq_smul_deriv (f := c) (x := t) v ▸ hv)).resolve_right
        (hc.deriv_ne t)) hc.inj (by
      rw [← h1, range_comp, ← image_univ, show e '' univ = ball 0 1 from e.image_source_eq_target,
        hΦ₁]
      exact image_mono (sphere_subset_ball one_lt_two))
  obtain ⟨S, ⟨K, hK, hKS⟩, hS⟩ := hd.exists_motion_image_sphere
  obtain ⟨Φ₂, hΦ₂, hΦ₂'⟩ := Canon.exists_diffeomorph_transplant (e := e) (I := 𝓘(ℝ, ℂ))
    P.contMDiffOn_toFun P.contMDiffOn_invFun
    ⟨⟨S.toFun 1, S.invFun 1, S.left_inv 1, S.right_inv 1⟩, S.contMDiff_toFun_apply 1,
      S.contMDiff_invFun_apply 1⟩ hK (fun z _ => hes z) (hKS 1)
  have hr : e '' sphere 0 1 = sphere 0 (√2)⁻¹ := by
    have h := smul_sphere' (inv_ne_zero (Real.sqrt_ne_zero'.2 two_pos)) (0 : ℂ) 1
    rw [smul_zero, mul_one, Real.norm_of_nonneg (by positivity), ← image_smul] at h
    rw [← h]
    refine image_congr fun z hz => ?_
    show (√(1 + ‖z‖ ^ 2))⁻¹ • z = _
    rw [mem_sphere_zero_iff_norm.1 hz]
    norm_num
  have hr0 : 0 < (√2)⁻¹ := by positivity
  have h3 : (Φ₂.trans Φ₁) '' sphere 0 (√2)⁻¹ = range c := by
    have h : Φ₂ '' (e '' sphere 0 1) = e '' range d := by
      rw [← hS, image_image, image_image]
      exact image_congr fun z _ => hΦ₂ z (hes z)
    rw [Diffeomorph.coe_trans, image_comp, ← hr, h, ← image_comp, ← range_comp]
    exact congrArg range (funext hdc)
  have h4 : (Φ₂.trans Φ₁) '' sphere 0 1 = range c' := by
    rw [Diffeomorph.coe_trans, image_comp, image_congr (g := id) fun z hz => hΦ₂' z fun h => ?_,
      image_id]
    · exact hT
    · obtain ⟨w, -, rfl⟩ := h
      exact (mem_ball_zero_iff.1 (e.map_source (hes w))).ne (mem_sphere_zero_iff_norm.1 hz)
  refine ⟨Φ₂.trans Φ₁, (√2)⁻¹, hr0, inv_lt_one_of_one_lt₀ (Real.lt_sqrt_of_sq_lt (by norm_num)),
    h3, h4, ?_⟩
  have hring : Canon.closedRing = closedBall 0 2 \ ball 0 1 := by
    ext z
    simp [Canon.closedRing]
  have hi : Injective (Φ₂.trans Φ₁ : ℂ → ℂ) := (Φ₂.trans Φ₁).injective
  rw [hring, image_sdiff hi, hGi.image_sdiff_subset
    ((ball_subset_ball one_le_two).trans ball_subset_closedBall), ← ball_union_sphere,
    ← ball_union_sphere, image_union, image_union, h4, h2,
    hball _ one_pos two_pos le_rfl (h4.trans h2.symm),
    hball _ hr0 one_pos one_le_two (h3.trans h1.symm)]

/-- A smooth chart with values in the plane takes a smooth simple closed curve in its domain to a
smooth simple closed curve of the plane. -/
theorem exists_isLoop_range_eq (Φ : PartialDiffeomorph (𝓡∂ 2) 𝓘(ℝ, ℂ) F ℂ ∞) {S : Set F}
    (hS : Surface.IsSmoothSimpleClosedCurve S) (hΦ : S ⊆ Φ.source) :
    ∃ c : ℝ → ℂ, Canon.PlaneCurves.IsLoop c ∧ range c = Φ '' S := by
  obtain ⟨γ, hγ, hper, himm, hinj, -, rfl⟩ := hS
  have hm : ∀ t, γ t ∈ Φ.source := fun t => hΦ (mem_range_self t)
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (Φ ∘ γ) := Φ.contMDiffOn_toFun.comp_contMDiff hγ hm
  refine ⟨Φ ∘ γ, ⟨hc.contDiff, fun t => congrArg Φ (hper t), fun s t h => ?_, fun t h => ?_⟩,
    range_comp Φ γ⟩
  · exact hinj s t (Φ.injOn (hm s) (hm t) h)
  · have hl : IsLocalDiffeomorphAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ Φ (γ t) := ⟨Φ, hm t, fun _ _ => rfl⟩
    have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (Φ ∘ γ) t =
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) Φ (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t) :=
      mfderiv_comp t (hl.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
    have hi : Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) Φ (γ t)) := by
      rw [← hl.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (hl.mfderivToContinuousLinearEquiv (by simp)).injective
    have hi' : Injective (fderiv ℝ (Φ ∘ γ) t) := by
      rw [← mfderiv_eq_fderiv, hd]
      exact hi.comp (himm t)
    exact one_ne_zero (hi' ((fderiv_apply_one_eq_deriv.trans h).trans (map_zero _).symm))

/-- If a smooth chart takes two smooth simple closed curves to the images of two concentric circles
under an embedding of a closed disc of the plane, and its values contain the image of the ring
between the circles, then the curves cobound a smooth annulus. -/
theorem coboundSmoothAnnulus_of_disc (Φ : PartialDiffeomorph (𝓡∂ 2) 𝓘(ℝ, ℂ) F ℂ ∞) {S S' : Set F}
    (hS : Surface.IsSmoothSimpleClosedCurve S) (hS' : Surface.IsSmoothSimpleClosedCurve S')
    (hSΦ : S ⊆ Φ.source) (hSΦ' : S' ⊆ Φ.source) {G : ℂ → ℂ}
    (hG : ContinuousOn G (closedBall 0 2)) (hGi : InjOn G (closedBall 0 2))
    (h1 : G '' sphere 0 1 = Φ '' S) (h2 : G '' sphere 0 2 = Φ '' S')
    (hGΦ : G '' Canon.closedRing ⊆ Φ.target) : Surface.CoboundSmoothAnnulus S S' := by
  obtain ⟨c, hc, hcS⟩ := exists_isLoop_range_eq Φ hS hSΦ
  obtain ⟨c', hc', hcS'⟩ := exists_isLoop_range_eq Φ hS' hSΦ'
  obtain ⟨Ψ, r, h0, hr, h3, h4, h5⟩ := exists_diffeomorph_ring hc hc' hG hGi (h1.trans hcS.symm)
    (h2.trans hcS'.symm)
  have h := coboundSmoothAnnulus_image_sphere (Ψ.toPartialDiffeomorph.trans Φ.symm) h0 hr
    fun z hz => ⟨mem_univ _, hGΦ (h5.subset (mem_image_of_mem Ψ hz))⟩
  have himg : ∀ s : Set ℂ, (Ψ.toPartialDiffeomorph.trans Φ.symm) '' s = Φ.symm '' (Ψ '' s) :=
    fun s => image_comp Φ.symm Ψ s
  have hback : ∀ T ⊆ Φ.source, Φ.symm '' (Φ '' T) = T := fun T hT =>
    Φ.toPartialEquiv.symm_image_image_of_subset_source hT
  rwa [himg, himg, h3, h4, hcS, hcS', hback S hSΦ, hback S' hSΦ'] at h

/-- An embedded closed annulus, parametrised by the ring between the circles of radius one and
two. -/
theorem exists_ring_param {X : Type*} [TopologicalSpace X] {f : Circle × unitInterval → X}
    (hf : IsEmbedding f) :
    ∃ g : ℂ → X, ContinuousOn g Canon.closedRing ∧ InjOn g Canon.closedRing ∧
      g '' Canon.closedRing = range f ∧ g '' sphere 0 1 = f '' {p | p.2 = 0} ∧
      g '' sphere 0 2 = f '' {p | p.2 = 1} := by
  let q : Circle × unitInterval → ℂ := fun p => (1 + p.2 : ℝ) • (p.1 : ℂ)
  have hqc : Continuous q := by fun_prop
  have hqn : ∀ p, ‖q p‖ = 1 + p.2 := fun p => by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith [p.2.2.1])]
  have hqi : Injective q := fun p p' h => by
    have h2 : p.2 = p'.2 := Subtype.ext (by
      have := congrArg norm h
      rw [hqn, hqn] at this
      linarith)
    have h0 : (1 + p'.2 : ℝ) ≠ 0 := by linarith [p'.2.2.1]
    refine Prod.ext (Subtype.ext (smul_right_injective ℂ h0 ?_)) h2
    simpa only [q, h2] using h
  have hqs : ∀ z ∈ Canon.closedRing, ∃ p, q p = z := fun z hz => by
    have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 (Canon.ne_zero_of_mem_closedRing hz)
    refine ⟨(⟨(‖z‖)⁻¹ • z, mem_sphere_zero_iff_norm.2 (by simp [hz0])⟩,
      ⟨‖z‖ - 1, sub_nonneg.2 hz.2, by linarith [mem_closedBall_zero_iff.1 hz.1]⟩), ?_⟩
    simp [q, hz0]
  have hqr : range q = Canon.closedRing := by
    refine Subset.antisymm ?_ hqs
    rintro _ ⟨p, rfl⟩
    exact ⟨mem_closedBall_zero_iff.2 (by rw [hqn]; linarith [p.2.2.2]),
      show 1 ≤ ‖q p‖ by rw [hqn]; linarith [p.2.2.1]⟩
  have hg : ∀ p, f (invFun q (q p)) = f p := fun p => congrArg f (leftInverse_invFun hqi p)
  have himg : ∀ s, (f ∘ invFun q) '' (q '' s) = f '' s := fun s => by
    rw [image_image]
    exact image_congr fun p _ => hg p
  have hcirc : ∀ t : unitInterval, q '' {p | p.2 = t} = sphere 0 (1 + t : ℝ) := fun t => by
    ext z
    constructor
    · rintro ⟨p, rfl, rfl⟩
      exact mem_sphere_zero_iff_norm.2 (hqn p)
    · intro hz
      rw [mem_sphere_zero_iff_norm] at hz
      obtain ⟨p, rfl⟩ := hqs z ⟨mem_closedBall_zero_iff.2 (by linarith [t.2.2]),
        show 1 ≤ ‖z‖ by linarith [t.2.1]⟩
      exact ⟨p, Subtype.ext (by linarith [hqn p]), rfl⟩
  refine ⟨f ∘ invFun q, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hqr, continuousOn_iff_continuous_domRestrict]
    let h := (hqc.isClosedEmbedding hqi).isEmbedding.toHomeomorph
    refine (hf.continuous.comp h.symm.continuous).congr ?_
    rintro ⟨_, p, rfl⟩
    exact (congrArg f (h.symm_apply_apply p)).trans (hg p).symm
  · rw [← hqr]
    rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩ h
    exact congrArg q (hf.injective ((hg p).symm.trans (h.trans (hg p'))))
  · rw [← hqr, ← image_univ, himg, image_univ]
  · rw [← himg, hcirc]
    simp
  · rw [← himg, hcirc]
    norm_num

/-- **Smooth curves that cobound an annulus cobound a smooth annulus.** Two smooth simple closed
curves in the interior of a surface are the boundary circles of an embedded closed annulus,
`Surface.CoboundAnnulus`, exactly when they are those of a smoothly embedded one,
`Surface.CoboundSmoothAnnulus`. The surface need not be orientable. -/
theorem coboundSmoothAnnulus_iff_coboundAnnulus {S S' : Set F}
    (hS : Surface.IsSmoothSimpleClosedCurve S) (hS' : Surface.IsSmoothSimpleClosedCurve S') :
    Surface.CoboundSmoothAnnulus S S' ↔ Surface.CoboundAnnulus S S' := by
  refine ⟨fun h => h.coboundAnnulus, ?_⟩
  rintro ⟨f, hf, hf0, hf1⟩
  obtain ⟨g, hgc, hgi, hgf, hg0, hg1⟩ := exists_ring_param hf
  -- the annulus has no boundary points of the surface
  have hint : ∀ x ∈ range f, (𝓡∂ 2).IsInteriorPoint x := by
    rw [← hgf]
    rintro _ ⟨z, hz, rfl⟩
    rcases (show 1 ≤ ‖z‖ from hz.2).eq_or_lt with h | h
    · obtain ⟨γ, -, -, -, -, hγ, rfl⟩ := hS
      obtain ⟨t, ht⟩ := (hg0.trans hf0).subset
        (mem_image_of_mem g (mem_sphere_zero_iff_norm.2 h.symm))
      exact ht ▸ hγ t
    rcases (mem_closedBall_zero_iff.1 hz.1).eq_or_lt with h' | h'
    · obtain ⟨γ, -, -, -, -, hγ, rfl⟩ := hS'
      obtain ⟨t, ht⟩ := (hg1.trans hf1).subset (mem_image_of_mem g (mem_sphere_zero_iff_norm.2 h'))
      exact ht ▸ hγ t
    have hsub : {z : ℂ | 1 < ‖z‖} ∩ ball 0 2 ⊆ Canon.closedRing := fun w hw =>
      ⟨ball_subset_closedBall hw.2, (show 1 < ‖w‖ from hw.1).le⟩
    exact (Canon.isOpen_image_and_interior_of_injOn (I := 𝓡∂ 2)
      (by simp [Complex.finrank_real_complex])
      ((isOpen_lt continuous_const continuous_norm).inter isOpen_ball) (hgc.mono hsub)
      (hgi.mono hsub)).2 z ⟨h, mem_ball_zero_iff.2 h'⟩
  -- an open annulus about it
  let U : Opens F := ⟨(𝓡∂ 2).interior F, (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)⟩
  have hU : Canon.HasPlaneCharts U := fun x => by
    obtain ⟨Φ, hΦ⟩ := Canon.exists_planeDiffeomorph (I := 𝓡∂ 2) x.2
    exact ⟨Φ.toOpenPartialHomeomorph.subtypeRestr ⟨x⟩, by
      simpa [OpenPartialHomeomorph.subtypeRestr_source] using hΦ⟩
  obtain ⟨J, hJ, hJf⟩ := AnnulusCollar.exists_isOpenEmbedding_extension hU
    (hf.codRestrict U fun p => hint _ (mem_range_self p))
  have hJ' : IsOpenEmbedding (Subtype.val ∘ J) := U.isOpen.isOpenEmbedding_subtypeVal.comp hJ
  let φ : OpenPartialHomeomorph F ℂ := (hJ'.toOpenPartialHomeomorph _).symm.trans
    (Canon.isOpenEmbedding_expPolarPoint.toOpenPartialHomeomorph _)
  obtain ⟨Φ, hΦ⟩ := exists_partialDiffeomorph φ (isCompact_range hf.continuous) (by
    rintro _ ⟨p, rfl⟩
    refine ⟨?_, mem_univ _⟩
    show f p ∈ (hJ'.toOpenPartialHomeomorph _).target
    rw [hJ'.toOpenPartialHomeomorph_target]
    exact ⟨(p.1, p.2), congrArg Subtype.val (hJf p.1 p.2)⟩) hint (range_nonempty f)
  -- a smooth chart takes it to a ring of the plane, which bounds a disc on one side
  have hgΦ : MapsTo g Canon.closedRing Φ.source := fun z hz =>
    hΦ (hgf.subset (mem_image_of_mem g hz))
  have hs : ∀ {r : ℝ}, 1 ≤ r → r ≤ 2 → sphere (0 : ℂ) r ⊆ Canon.closedRing := fun h1 h2 z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨mem_closedBall_zero_iff.2 (hz.trans_le h2), show 1 ≤ ‖z‖ from hz ▸ h1⟩
  have hSΦ : S ⊆ Φ.source := hf0 ▸ (image_subset_range _ _).trans hΦ
  have hSΦ' : S' ⊆ Φ.source := hf1 ▸ (image_subset_range _ _).trans hΦ
  have h1 : (Φ ∘ g) '' sphere 0 1 = Φ '' S := by rw [image_comp, hg0, hf0]
  have h2 : (Φ ∘ g) '' sphere 0 2 = Φ '' S' := by rw [image_comp, hg1, hf1]
  obtain ⟨G, hG, hGi, hGβ | hGβ⟩ := Canon.exists_disc_of_ring
    (Φ.contMDiffOn_toFun.continuousOn.comp hgc hgΦ) (Φ.injOn.comp hgi hgΦ)
  · refine coboundSmoothAnnulus_of_disc Φ hS hS' hSΦ hSΦ' hG hGi
      ((image_congr fun z hz => hGβ (hs le_rfl one_le_two hz)).trans h1)
      ((image_congr fun z hz => hGβ (hs one_le_two le_rfl hz)).trans h2) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hGβ hz ▸ Φ.map_source (hgΦ hz)
  · have hflip : ∀ {r : ℝ}, 0 < r →
        Canon.ringFlip '' sphere 0 r = sphere 0 (2 / r) := fun {r} hr => by
      have hz0 : ∀ {r : ℝ}, 0 < r → ∀ z ∈ sphere (0 : ℂ) r, z ≠ 0 := fun hr z hz =>
        norm_pos_iff.1 (hr.trans_eq (mem_sphere_zero_iff_norm.1 hz).symm)
      refine Subset.antisymm ?_ fun z hz => ⟨Canon.ringFlip z, ?_,
        Canon.ringFlip_ringFlip (hz0 (by positivity) z hz)⟩
      · rintro _ ⟨z, hz, rfl⟩
        rw [mem_sphere_zero_iff_norm, Canon.norm_ringFlip (hz0 hr z hz),
          mem_sphere_zero_iff_norm.1 hz]
      · rw [mem_sphere_zero_iff_norm, Canon.norm_ringFlip (hz0 (by positivity) z hz),
          mem_sphere_zero_iff_norm.1 hz, div_div_cancel₀ two_ne_zero]
    refine (coboundSmoothAnnulus_of_disc Φ hS' hS hSΦ' hSΦ hG hGi ?_ ?_ ?_).symm
    · rw [image_congr fun z hz => hGβ (hs le_rfl one_le_two hz), image_comp, hflip one_pos, div_one,
        h2]
    · rw [image_congr fun z hz => hGβ (hs one_le_two le_rfl hz), image_comp, hflip two_pos,
        div_self two_ne_zero, h1]
    · rintro _ ⟨z, hz, rfl⟩
      exact hGβ hz ▸ Φ.map_source (hgΦ (Canon.mapsTo_ringFlip hz))

end Published.Links.SmoothAnnulus
