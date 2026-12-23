/-
A smooth circle inside a round disc of the plane is isotopic to the rim of the disc.
-/
import Canon.Lemmas.FloerAnalysis.MOV.RadialIsotopy
import Canon.Lemmas.Jordan.Mesh
import Canon.Lemmas.Jordan.SmoothDisc
import Canon.Lemmas.Manifold.BallNormalise

/-!
# Smooth circles in a round disc

A smoothly embedded circle of an open round disc is isotopic to the rim of the disc, through
smooth circles of the closed disc that do not enter the inside of the first one.  The open disc is
read as the plane.  There the circle is the image of the unit circle under a diffeomorphism with
compact support, the images of the larger round circles lead away from it, and they are round in
the end; the last ones are enlarged to the rim.

## Main results

* `FurtherProofs.BorderedSlides.isCurveAt_range`: smooth circles are smooth curves of the plane.
* `FurtherProofs.BorderedSlides.exists_isotopy_sphere`: the isotopy.
* `FurtherProofs.BorderedSlides.isSmoothCircleIsotopy_rim`: the isotopy on a surface.
-/

open Set Function Filter Topology Metric
open FloerAnalysis (isSmoothEmbedding_roundCircle)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.BorderedSlides

/-- The image of a smoothly embedded circle is a smooth curve of the plane. -/
theorem isCurveAt_range {γ : Circle → ℂ} (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    {p : ℂ} (hp : p ∈ range γ) : PlaneCurve.IsCurveAt (range γ) p := by
  obtain ⟨u, rfl⟩ := hp
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨hg', -, hne, -⟩ := hγ.comp_circleExp (by simp)
  set g : ℝ → ℂ := γ ∘ Circle.exp with hgdef
  have hg : ContDiff ℝ ∞ g := hg'.contDiff
  have hgd : HasDerivAt g (deriv g θ) θ := (hg.differentiable (by simp) θ).hasDerivAt
  set v : ℂ := deriv g θ with hv
  have hv0 : v ≠ 0 := fun h => hne θ (by
    ext
    rw [mfderiv_eq_fderiv]
    show fderiv ℝ g θ 1 = 0
    rw [fderiv_apply_one_eq_deriv, ← hv, h])
  -- the curve and its normal at the point
  set G : ℝ × ℝ → ℂ := fun q => g q.1 + q.2 • (Complex.I * v) with hGdef
  have hG : ContDiff ℝ ∞ G :=
    (hg.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)
  set L : ℝ × ℝ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Complex.I * v) with hL
  have hGL : HasFDerivAt G L (θ, 0) := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => g q.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v) (θ, 0) := by
      refine (HasFDerivAt.comp (f := Prod.fst) ((θ, 0) : ℝ × ℝ) hgd.hasFDerivAt
        hasFDerivAt_fst).congr_fderiv ?_
      ext <;> simp
    exact h1.add (hasFDerivAt_snd.smul_const (Complex.I * v))
  have hLi : Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h
    have h1 : ((a : ℂ) + b * Complex.I) * v = 0 := by
      have : L (a, b) = a • v + b • (Complex.I * v) := rfl
      rw [this] at h
      rw [← h]
      simp only [Complex.real_smul]
      ring
    have h2 := (mul_eq_zero.1 h1).resolve_right hv0
    have hr := congrArg Complex.re h2
    have hi := congrArg Complex.im h2
    simp at hr hi
    simp [hr, hi]
  have hfin : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
    simp [Complex.finrank_real_complex]
  set Le : (ℝ × ℝ) ≃L[ℝ] ℂ :=
    (LinearEquiv.ofInjectiveOfFinrankEq (L : ℝ × ℝ →ₗ[ℝ] ℂ) hLi hfin).toContinuousLinearEquiv
    with hLe
  have hLeL : (Le : ℝ × ℝ →L[ℝ] ℂ) = L := by ext <;> rfl
  have hGLe : HasFDerivAt G (Le : ℝ × ℝ →L[ℝ] ℂ) (θ, 0) := hLeL ▸ hGL
  set Φ : OpenPartialHomeomorph (ℝ × ℝ) ℂ :=
    hG.contDiffAt.toOpenPartialHomeomorph G hGLe (by simp) with hΦ
  have hmem : ((θ, 0) : ℝ × ℝ) ∈ Φ.source :=
    hG.contDiffAt.mem_toOpenPartialHomeomorph_source hGLe (by simp)
  have hΦG : ∀ q, Φ q = G q := fun q => rfl
  have hG0 : ∀ t, G (t, 0) = γ (Circle.exp t) := fun t => by simp [G, g]
  -- the differential is bijective near the point
  obtain ⟨N, hN, hNL⟩ : ∃ N ∈ 𝓝 ((θ, 0) : ℝ × ℝ), ∀ q ∈ N, ∃ M : (ℝ × ℝ) ≃L[ℝ] ℂ,
      HasFDerivAt G (M : ℝ × ℝ →L[ℝ] ℂ) q := by
    have hc : ContinuousAt (fderiv ℝ G) (θ, 0) := (hG.continuous_fderiv (by simp)).continuousAt
    have hopen := ContinuousLinearEquiv.nhds (𝕜 := ℝ) Le
    rw [← hGLe.fderiv] at hopen
    refine ⟨_, hc hopen, fun q hq => ?_⟩
    obtain ⟨M, hM⟩ := hq
    exact ⟨M, hM ▸ (hG.differentiable (by simp) q).hasFDerivAt⟩
  obtain ⟨N', hN'N, hN', hN'm⟩ := _root_.mem_nhds_iff.1 hN
  -- the curve near the point
  set I : Set ℝ := {t | ((t, 0) : ℝ × ℝ) ∈ Φ.source}
  have hI : IsOpen I := Φ.open_source.preimage (by fun_prop)
  obtain ⟨V, hV, hVI⟩ :=
    hγ.isEmbedding.isInducing.isOpen_iff.1 (isLocalHomeomorph_circleExp.isOpenMap I hI)
  set U : Set ℂ := (Φ.target ∩ Φ.symm ⁻¹' N') ∩ V
  have hU : IsOpen U := (Φ.isOpen_inter_preimage_symm hN').inter hV
  have hp : Φ (θ, 0) = γ (Circle.exp θ) := hG0 θ
  have hpU : γ (Circle.exp θ) ∈ U := by
    refine ⟨⟨hp ▸ Φ.map_source hmem, ?_⟩, ?_⟩
    · rw [mem_preimage, ← hp, Φ.left_inv hmem]
      exact hN'm
    · exact hVI.ge ⟨θ, hmem, rfl⟩
  have hsymm : ∀ z ∈ U, ContDiffAt ℝ ∞ (fun z => (Φ.symm z).2) z := fun z hz => by
    obtain ⟨M, hM⟩ := hNL _ (hN'N hz.1.2)
    exact (Φ.contDiffAt_symm hz.1.1 hM hG.contDiffAt).snd
  refine ⟨U, fun z => (Φ.symm z).2, hU, hpU, fun z hz => (hsymm z hz).contDiffWithinAt,
    fun h0 => ?_, ?_⟩
  · have h1 : HasFDerivAt (fun z => (Φ.symm z).2) (0 : ℂ →L[ℝ] ℝ) (G (θ, 0)) := by
      rw [hG0, ← h0]
      exact ((hsymm _ hpU).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun q => (Φ.symm (G q)).2) (0 : ℝ × ℝ →L[ℝ] ℝ) (θ, 0) :=
      (h1.comp _ hGL).congr_fderiv (by simp)
    have h3 : HasFDerivAt (fun q => (Φ.symm (G q)).2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (θ, 0) :=
      hasFDerivAt_snd.congr_of_eventuallyEq (by
        filter_upwards [Φ.open_source.mem_nhds hmem] with q hq
        exact congrArg Prod.snd (Φ.left_inv hq))
    have h4 := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A (0, 1)) (h2.unique h3)
    simp at h4
  · ext z
    simp only [mem_inter_iff, mem_ofPred_eq, and_congr_left_iff]
    intro hz
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨t, ht, rfl⟩ := hVI.le hz.2
      rw [← hG0, ← hΦG, Φ.left_inv ht]
    · intro h
      refine ⟨Circle.exp (Φ.symm z).1, ?_⟩
      rw [← hG0, show (((Φ.symm z).1, 0) : ℝ × ℝ) = Φ.symm z from Prod.ext rfl h.symm]
      exact Φ.right_inv hz.1.1

/-- A smooth disc of the plane is the image of the unit disc under the last stage of a supported
family. -/
theorem exists_supportedFamily_disc {ψ : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W)
    (hDW : closedBall 0 1 ⊆ W) (hψ : ContDiffOn ℝ ∞ ψ W) (hi : InjOn ψ W)
    (hd : ∀ z ∈ W, Injective (fderiv ℝ ψ z)) :
    ∃ Θ : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily univ Θ ∧ Θ 1 '' ball 0 1 = ψ '' ball 0 1 ∧
      Θ 1 '' sphere 0 1 = ψ '' sphere 0 1 := by
  have h0 : (0 : ℂ) ∈ W := hDW (mem_closedBall_self zero_le_one)
  have hbij : ∀ z ∈ W, Bijective (fderiv ℝ ψ z) := fun z hz =>
    ⟨hd z hz, LinearMap.surjective_of_injective (f := (fderiv ℝ ψ z).toLinearMap) (hd z hz)⟩
  have hne : (fderiv ℝ ψ 0).det ≠ 0 :=
    (LinearMap.isUnit_iff_isUnit_det _).1 ((Module.End.isUnit_iff _).2 (hbij 0 h0)) |>.ne_zero
  rcases hne.lt_or_gt with hneg | hpos
  · set C : ℂ ≃L[ℝ] ℂ := Complex.conjCLE
    have hC : ∀ z : ℂ, ‖C z‖ = ‖z‖ := fun z => Complex.norm_conj z
    have hCC : ∀ z, C (C z) = z := fun z => Complex.conj_conj z
    have hfd : ∀ z, fderiv ℝ (ψ ∘ C) z = (fderiv ℝ ψ (C z)).comp (C : ℂ →L[ℝ] ℂ) := fun z =>
      C.comp_right_fderiv
    have hsub : closedBall 0 1 ⊆ C ⁻¹' W := fun z hz => hDW (by simpa [hC] using hz)
    obtain ⟨Θ, hΘ, hag⟩ := Manifold.exists_supportedFamily_eqOn_ball (ψ := ψ ∘ C)
      (hW.preimage C.continuous) hsub (hψ.comp C.contDiff.contDiffOn fun z hz => hz)
      (fun z hz w hw e => C.injective (hi hz hw e))
      (fun z hz => by
        rw [hfd]
        exact (hbij _ hz).comp C.bijective)
      (by
        rw [hfd, map_zero]
        have e : ((fderiv ℝ ψ 0).comp (C : ℂ →L[ℝ] ℂ)).det =
            (fderiv ℝ ψ 0).det * (C : ℂ →L[ℝ] ℂ).det := LinearMap.det_comp _ _
        have hd : (C : ℂ →L[ℝ] ℂ).det = -1 := by
          show LinearMap.det (Complex.conjAe.toLinearMap) = -1
          exact Complex.det_conjAe
        rw [e, hd]
        linarith)
    have himg : ∀ K : Set ℂ, K ⊆ closedBall 0 1 → (∀ z, C z ∈ K ↔ z ∈ K) →
        Θ 1 '' K = ψ '' K := fun K hK hKC => by
      rw [image_congr fun z hz => hag.self_of_nhdsSet z (hK hz), image_comp]
      congr 1
      ext z
      exact ⟨fun ⟨w, hw, e⟩ => e ▸ (hKC w).2 hw, fun hz => ⟨C z, (hKC z).2 hz, hCC z⟩⟩
    exact ⟨Θ, hΘ, himg _ ball_subset_closedBall fun z => by simp [hC],
      himg _ sphere_subset_closedBall fun z => by simp [hC]⟩
  · obtain ⟨Θ, hΘ, hag⟩ := Manifold.exists_supportedFamily_eqOn_ball hW hDW hψ hi hbij hpos
    exact ⟨Θ, hΘ, image_congr fun z hz => hag.self_of_nhdsSet z (ball_subset_closedBall hz),
      image_congr fun z hz => hag.self_of_nhdsSet z (sphere_subset_closedBall hz)⟩

/-- The standard parametrisation of an open disc by the plane. -/
private theorem univBall_apply {c : ℂ} {R : ℝ} (hR : 0 < R) (z : ℂ) :
    OpenPartialHomeomorph.univBall c R z - c = (R * (√(1 + ‖z‖ ^ 2))⁻¹) • z := by
  rw [OpenPartialHomeomorph.univBall, dif_pos hR]
  show OpenPartialHomeomorph.unitBallBall c R hR (OpenPartialHomeomorph.univUnitBall z) - c = _
  rw [OpenPartialHomeomorph.unitBallBall_apply, vadd_eq_add, add_sub_cancel_right,
    OpenPartialHomeomorph.univUnitBall_apply, smul_smul]

/-- The distance from the centre in the standard parametrisation of an open disc. -/
private theorem norm_univBall {c : ℂ} {R : ℝ} (hR : 0 < R) (z : ℂ) :
    ‖OpenPartialHomeomorph.univBall c R z - c‖ = R * √(1 - (1 + ‖z‖ ^ 2)⁻¹) := by
  have h : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [univBall_apply hR, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
  congr 1
  rw [show 1 - (1 + ‖z‖ ^ 2)⁻¹ = (1 + ‖z‖ ^ 2)⁻¹ * ‖z‖ ^ 2 by field_simp; ring,
    Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq (norm_nonneg z)]

/-- A smooth circle of an open disc, read in the plane, is the image of the unit circle under a
diffeomorphism that is the identity far out. -/
private theorem exists_diffeomorph_disc {γ : Circle → ℂ}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) {c : ℂ} {R : ℝ}
    (hin : range γ ⊆ ball c R) :
    ∃ (Ψ Ψ' : ℂ → ℂ) (ρ : ℝ), ContDiff ℝ ∞ Ψ ∧ ContDiff ℝ ∞ Ψ' ∧ (∀ z, Ψ' (Ψ z) = z) ∧
      1 ≤ ρ ∧ (∀ z : ℂ, ρ ≤ ‖z‖ → Ψ z = z) ∧
      range γ = (fun z => OpenPartialHomeomorph.univBall c R (Ψ z)) '' sphere 0 1 ∧
      Jordan.inside (range γ) =
        (fun z => OpenPartialHomeomorph.univBall c R (Ψ z)) '' ball 0 1 := by
  have hγc : Continuous γ := hγ.contMDiff.continuous
  have hR : 0 < R := pos_of_mem_ball (hin (mem_range_self 1))
  -- the disc of the circle
  obtain ⟨β, O, hβ, hO, hDO, hβi, hβd, hβs, hβb, hβc⟩ :=
    PlaneCurve.exists_smoothDisc hγc hγ.isEmbedding.injective fun p hp => isCurveAt_range hγ hp
  have hins : Jordan.inside (range γ) ⊆ ball c R := by
    obtain ⟨u, -, hu⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      (hγc.dist (continuous_const (y := c))).continuousOn
    refine (Jordan.inside_subset_closedBall (R := dist (γ u) c) ?_).trans
      (closedBall_subset_ball (hin (mem_range_self u)))
    rintro _ ⟨v, rfl⟩
    exact hu (mem_univ v)
  set q := OpenPartialHomeomorph.univBall (E := ℂ) c R
  have hqt : q.target = ball c R := OpenPartialHomeomorph.univBall_target c hR
  have hqd : ContDiff ℝ ∞ q := OpenPartialHomeomorph.contDiff_univBall
  have hqsd : ContDiffOn ℝ ∞ q.symm (ball c R) := OpenPartialHomeomorph.contDiffOn_univBall_symm
  have hβball : ∀ z ∈ closedBall (0 : ℂ) 1, β z ∈ ball c R := fun z hz => by
    rcases hβc.le (mem_image_of_mem β hz) with h | h
    exacts [hins h, hin h]
  -- the disc in the plane
  set W : Set ℂ := O ∩ β ⁻¹' ball c R
  have hW : IsOpen W := hO.inter (isOpen_ball.preimage hβ.continuous)
  have hWd : ∀ z ∈ W, Injective (fderiv ℝ (q.symm ∘ β) z) := fun z hz => by
    have h1 : HasFDerivAt q.symm (fderiv ℝ q.symm (β z)) (β z) :=
      ((hqsd.contDiffAt (isOpen_ball.mem_nhds hz.2)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt β (fderiv ℝ β z) z := (hβ.differentiable (by simp) z).hasFDerivAt
    have h3 : HasFDerivAt q (fderiv ℝ q (q.symm (β z))) (q.symm (β z)) :=
      (hqd.differentiable (by simp) _).hasFDerivAt
    have h4 : HasFDerivAt β ((fderiv ℝ q (q.symm (β z))).comp (fderiv ℝ (q.symm ∘ β) z)) z := by
      rw [(h1.comp z h2).fderiv]
      refine (h3.comp z (h1.comp z h2)).congr_of_eventuallyEq ?_
      filter_upwards [hW.mem_nhds hz] with y hy
      exact (q.right_inv (hqt ▸ hy.2)).symm
    intro a b hab
    refine hβd z hz.1 ?_
    rw [h2.unique h4]
    exact congrArg (fderiv ℝ q (q.symm (β z))) hab
  obtain ⟨Θ, ⟨Θc, -, ⟨Θ', hΘ', hinv⟩, C, hC, -, hCid⟩, hΘb, hΘs⟩ :=
    exists_supportedFamily_disc (ψ := q.symm ∘ β) hW (fun z hz => ⟨hDO hz, hβball z hz⟩)
      (hqsd.comp hβ.contDiffOn fun z hz => hz.2)
      (fun z hz w hw e => hβi hz.1 hw.1 (q.symm.injOn (hqt.ge hz.2) (hqt.ge hw.2) e)) hWd
  -- the circle and its inside as images
  have himg : ∀ K ⊆ closedBall (0 : ℂ) 1, Θ 1 '' K = (q.symm ∘ β) '' K →
      β '' K = (fun z => q (Θ 1 z)) '' K := fun K hK h => by
    rw [← image_image q, h, image_comp, ← image_comp q q.symm]
    refine (EqOn.image_eq_self fun x hx => ?_).symm
    obtain ⟨z, hz, rfl⟩ := hx
    exact q.right_inv (hqt ▸ hβball z (hK hz))
  obtain ⟨ρ, hρ⟩ := hC.isBounded.subset_ball 0
  exact ⟨Θ 1, Θ' 1, max ρ 1, Θc.comp (contDiff_const.prodMk contDiff_id),
    hΘ'.comp (contDiff_const.prodMk contDiff_id), fun z => (hinv 1 z).1, le_max_right _ _,
    fun z hz => hCid 1 z fun h => (mem_ball_zero_iff.1 (hρ h)).not_ge ((le_max_left _ _).trans hz),
    hβs ▸ himg _ sphere_subset_closedBall hΘs, hβb ▸ himg _ ball_subset_closedBall hΘb⟩

/-- A map with a differentiable left inverse has an injective differential. -/
private theorem injective_fderiv_of_leftInverse {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g (f z)) (h : LeftInverse g f) :
    Injective (fderiv ℝ f z) := by
  have h1 := hg.hasFDerivAt.comp z hf.hasFDerivAt
  rw [show g ∘ f = id from funext h] at h1
  have h2 : ∀ v, fderiv ℝ g (f z) (fderiv ℝ f z v) = v := fun v =>
    congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h1.unique (hasFDerivAt_id z))
  exact fun a b hab => by rw [← h2 a, hab, h2 b]

/-- A round circle, moved by a diffeomorphism of the plane, read in a disc and enlarged from the
centre, is smoothly embedded. -/
private theorem isSmoothEmbedding_stage {Ψ Ψ' : ℂ → ℂ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨ' : ContDiff ℝ ∞ Ψ') (hinv : LeftInverse Ψ' Ψ) {c : ℂ} {R r s : ℝ} (hR : 0 < R)
    (hr : 0 < r) (hs : s ≠ 0) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun u : Circle =>
      c + s • (OpenPartialHomeomorph.univBall c R (Ψ ((r : ℂ) * u)) - c) := by
  set q := OpenPartialHomeomorph.univBall (E := ℂ) c R
  have hqt : q.target = ball c R := OpenPartialHomeomorph.univBall_target c hR
  have hqs : q.source = univ := OpenPartialHomeomorph.univBall_source c R
  have hqq : ∀ z, q.symm (q z) = z := fun z => q.left_inv (hqs ▸ mem_univ z)
  have hqb : ∀ z, q z ∈ ball c R := fun z => hqt ▸ q.map_source (hqs ▸ mem_univ z)
  have hqd : ContDiff ℝ ∞ q := OpenPartialHomeomorph.contDiff_univBall
  have hqsd : ContDiffOn ℝ ∞ q.symm (ball c R) := OpenPartialHomeomorph.contDiffOn_univBall_symm
  set K : ℂ → ℂ := fun z => c + s • (q (Ψ z) - c) with hK
  set A : ℂ → ℂ := fun w => c + s⁻¹ • (w - c) with hAdef
  have hKd : ContDiff ℝ ∞ K :=
    contDiff_const.add (((hqd.comp hΨ).sub contDiff_const).const_smul s)
  have hAd : Differentiable ℝ A := by fun_prop
  have hA : ∀ z, A (K z) = q (Ψ z) := fun z => by simp [A, K, hs]
  have hKl : LeftInverse (Ψ' ∘ q.symm ∘ A) K := fun z => by
    simp only [comp_apply, hA, hqq, hinv z]
  have hKf : ∀ z, Injective (fderiv ℝ K z) := fun z => by
    refine injective_fderiv_of_leftInverse (hKd.differentiable (by simp) z) ?_ hKl
    have h1 : DifferentiableAt ℝ q.symm (A (K z)) := by
      rw [hA]
      exact (hqsd.contDiffAt (isOpen_ball.mem_nhds (hqb _))).differentiableAt (by simp)
    exact (hΨ'.differentiable (by simp) _).comp _ (h1.comp _ (hAd _))
  exact isSmoothEmbedding_roundCircle isOpen_univ hr (subset_univ _) hKd.contMDiff.contMDiffOn
    (fun z _ => by rw [mfderiv_eq_fderiv]; exact hKf z) hKl.injective.injOn

/-- **A smooth circle in a round disc is isotopic to the rim**, through smooth circles of the
closed disc that do not enter the inside of the first one. -/
theorem exists_isotopy_sphere {γ : Circle → ℂ}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) {c : ℂ} {R : ℝ}
    (hin : range γ ⊆ ball c R) :
    ∃ F : ℝ × Circle → ℂ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ F ∧
      (range fun u => F (0, u)) = range γ ∧ (range fun u => F (1, u)) = sphere c R ∧
      ∀ t, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun u => F (t, u)) ∧
        ∀ u, F (t, u) ∈ closedBall c R \ Jordan.inside (range γ) := by
  have hR : 0 < R := pos_of_mem_ball (hin (mem_range_self 1))
  obtain ⟨Ψ, Ψ', ρ, hΨ, hΨ', hinv, hρ1, hfix, hrange, hinside⟩ := exists_diffeomorph_disc hγ hin
  rw [hinside, hrange]
  clear hinside hrange hin hγ
  set q := OpenPartialHomeomorph.univBall (E := ℂ) c R with hqdef
  have hqt : q.target = ball c R := OpenPartialHomeomorph.univBall_target c hR
  have hqs : q.source = univ := OpenPartialHomeomorph.univBall_source c R
  have hqq : ∀ z, q.symm (q z) = z := fun z => q.left_inv (hqs ▸ mem_univ z)
  have hqb : ∀ z, q z ∈ ball c R := fun z => hqt ▸ q.map_source (hqs ▸ mem_univ z)
  have hqd : ContDiff ℝ ∞ q := OpenPartialHomeomorph.contDiff_univBall
  have hqsd : ContDiffOn ℝ ∞ q.symm (ball c R) := OpenPartialHomeomorph.contDiffOn_univBall_symm
  have hΨi : Injective Ψ := LeftInverse.injective hinv
  have hqi : Injective q := LeftInverse.injective hqq
  -- the last round circle
  set κ : ℝ := √(1 - (1 + ρ ^ 2)⁻¹) with hκ
  have hκ0 : 0 < κ := by
    refine Real.sqrt_pos.2 (sub_pos.2 (inv_lt_one_of_one_lt₀ ?_))
    nlinarith
  have hκ1 : κ ≤ 1 := Real.sqrt_le_one.2 (by
    have : 0 ≤ (1 + ρ ^ 2)⁻¹ := by positivity
    linarith)
  have hlast : ∀ z : ℂ, ‖z‖ = ρ → ‖q z - c‖ = R * κ := fun z hz => by
    rw [hqdef, norm_univBall hR, hz]
  have hsmall : ∀ b ∈ ball (0 : ℂ) 1, ‖q (Ψ b) - c‖ < R * κ := fun b hb => by
    have hb' : ‖Ψ b‖ < ρ := by
      by_contra! h
      have := hΨi (hfix _ h)
      rw [this] at h
      linarith [mem_ball_zero_iff.1 hb]
    rw [hqdef, norm_univBall hR, hκ]
    have h1 : 0 < 1 + ‖Ψ b‖ ^ 2 := by positivity
    have h2 : 1 + ‖Ψ b‖ ^ 2 < 1 + ρ ^ 2 := by
      have := norm_nonneg (Ψ b)
      nlinarith
    refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ?_ ?_) hR
    · exact sub_nonneg.2 (inv_le_one_of_one_le₀ (by nlinarith [norm_nonneg (Ψ b)]))
    · exact sub_lt_sub_left (inv_strictAnti₀ h1 h2) 1
  -- the isotopy
  set τ : ℝ → ℝ := Real.smoothTransition with hτ
  have hτd : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff
  set r : ℝ → ℝ := fun t => 1 + (ρ - 1) * τ (2 * t) with hr
  set s : ℝ → ℝ := fun t => 1 + (κ⁻¹ - 1) * τ (2 * t - 1) with hs
  have hκ' : 1 ≤ κ⁻¹ := one_le_inv₀ hκ0 |>.2 hκ1
  have hr1 : ∀ t, 1 ≤ r t := fun t => by
    have := mul_nonneg (sub_nonneg.2 hρ1) (Real.smoothTransition.nonneg (2 * t))
    show 1 ≤ 1 + (ρ - 1) * τ (2 * t)
    linarith
  have hs1 : ∀ t, 1 ≤ s t ∧ s t ≤ κ⁻¹ := fun t => by
    have h0 := Real.smoothTransition.nonneg (2 * t - 1)
    have h1 := Real.smoothTransition.le_one (2 * t - 1)
    constructor
    · show 1 ≤ 1 + (κ⁻¹ - 1) * τ (2 * t - 1)
      linarith [mul_nonneg (sub_nonneg.2 hκ') h0]
    · show 1 + (κ⁻¹ - 1) * τ (2 * t - 1) ≤ κ⁻¹
      linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hκ')]
  have hrd : ContDiff ℝ ∞ r :=
    contDiff_const.add (contDiff_const.mul (hτd.comp (contDiff_const.mul contDiff_id)))
  have hsd : ContDiff ℝ ∞ s := contDiff_const.add
    (contDiff_const.mul (hτd.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have hs0 : ∀ t, s t ≠ 0 := fun t => (zero_lt_one.trans_le (hs1 t).1).ne'
  set K : ℝ → ℂ → ℂ := fun t z => c + s t • (q (Ψ z) - c) with hK
  have hKd : ContDiff ℝ ∞ (uncurry K) := contDiff_const.add ((hsd.comp contDiff_fst).smul
    ((hqd.comp (hΨ.comp contDiff_snd)).sub contDiff_const))
  have hnorm : ∀ t (u : Circle), ‖(r t : ℂ) * u‖ = r t := fun t u => by
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (zero_le_one.trans (hr1 t))]
  refine ⟨fun p => K p.1 ((r p.1 : ℂ) * p.2), ?_, ?_, ?_, fun t => ⟨?_, fun u => ?_⟩⟩
  · have h : ContDiff ℝ ∞ fun p : ℝ × ℂ => K p.1 ((r p.1 : ℂ) * p.2) :=
      hKd.comp (contDiff_fst.prodMk
        ((Complex.ofRealCLM.contDiff.comp (hrd.comp contDiff_fst)).mul contDiff_snd))
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℂ) ∞
        fun p : ℝ × Circle => (p.1, (p.2 : ℂ)) := contMDiff_fst.prodMk_space
      ((Manifold.contMDiff_circle_coe (n := ∞)).comp contMDiff_snd)
    exact ContMDiff.comp (g := fun p : ℝ × ℂ => K p.1 ((r p.1 : ℂ) * p.2))
      (f := fun p : ℝ × Circle => (p.1, (p.2 : ℂ))) h.contMDiff h1
  · have h0 : r 0 = 1 ∧ s 0 = 1 := by
      constructor
      · simp [r, τ]
      · simp [s, τ, Real.smoothTransition.zero_of_nonpos]
    ext x
    simp only [h0, K, mem_range, mem_image, mem_sphere_zero_iff_norm, Complex.ofReal_one, one_mul,
      one_smul, add_sub_cancel]
    exact ⟨fun ⟨u, hu⟩ => ⟨u, Circle.norm_coe u, hu⟩, fun ⟨z, hz, e⟩ =>
      ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, e⟩⟩
  · have h1 : r 1 = ρ ∧ s 1 = κ⁻¹ := by
      constructor
      · simp [r, τ, Real.smoothTransition.one_of_one_le]
      · simp only [s, τ]
        norm_num
    have h2 : ∀ u : Circle, K 1 ((r 1 : ℂ) * u) = c + (R : ℂ) * u := fun u => by
      have hρu : ‖(ρ : ℂ) * u‖ = ρ := h1.1 ▸ hnorm 1 u
      have h3 := univBall_apply (c := c) hR ((ρ : ℂ) * u)
      have h4 := hlast _ hρu
      rw [← hqdef, hρu] at h3
      rw [h3, norm_smul, hρu, Real.norm_of_nonneg (by positivity)] at h4
      simp only [K, h1]
      rw [hfix _ hρu.ge, h3, smul_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_assoc, h4]
      congr 3
      field_simp
    ext x
    simp only [h2, mem_range, mem_sphere_iff_norm]
    constructor
    · rintro ⟨u, rfl⟩
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg hR.le]
    · intro hx
      refine ⟨⟨(R : ℂ)⁻¹ * (x - c), mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
      · rw [norm_mul, hx, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le,
          inv_mul_cancel₀ hR.ne']
      · show c + (R : ℂ) * ((R : ℂ)⁻¹ * (x - c)) = x
        rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hR.ne'), add_sub_cancel]
  · exact isSmoothEmbedding_stage hΨ hΨ' hinv hR (zero_lt_one.trans_le (hr1 t)) (hs0 t)
  · show K t ((r t : ℂ) * u) ∈ _
    rcases le_total t (1 / 2) with ht | ht
    · have h1 : s t = 1 := by
        simp only [s, τ]
        rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]
      have h2 : K t ((r t : ℂ) * u) = q (Ψ ((r t : ℂ) * u)) := by simp [K, h1]
      rw [h2]
      refine ⟨ball_subset_closedBall (hqb _), ?_⟩
      rintro ⟨z, hz, e⟩
      rw [hΨi (hqi e), mem_ball_zero_iff, hnorm] at hz
      exact hz.not_ge (hr1 t)
    · have h1 : r t = ρ := by
        simp only [r, τ]
        rw [Real.smoothTransition.one_of_one_le (by linarith)]
        ring
      have h2 : ‖K t ((r t : ℂ) * u) - c‖ = s t * (R * κ) := by
        rw [hK]
        simp only [add_sub_cancel_left, norm_smul]
        rw [hfix _ (by rw [hnorm, h1]), hlast _ (by rw [hnorm, h1]),
          Real.norm_of_nonneg (zero_le_one.trans (hs1 t).1)]
      have h3 : 0 < R * κ := mul_pos hR hκ0
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall_iff_norm, h2]
        calc s t * (R * κ) ≤ κ⁻¹ * (R * κ) := mul_le_mul_of_nonneg_right (hs1 t).2 h3.le
          _ = R := by field_simp
      · rintro ⟨z, hz, e⟩
        have h4 := hsmall z hz
        simp only at e
        rw [e, h2] at h4
        nlinarith [(hs1 t).1]

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
  [IsManifold 𝓘(ℝ, ℂ) ∞ X] {f : ℂ → X} {U : Set ℂ}

/-- An immersion that is injective on an open set of the plane embeds the smooth circles there. -/
theorem isSmoothEmbedding_comp (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f U)
    (hf' : ∀ z ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)) (hfi : InjOn f U) {e : Circle → ℂ}
    (he : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ e) (heU : ∀ u, e u ∈ U) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (f ∘ e) := by
  have : IsManifold (𝓡 1) ∞ Circle := IsManifold.of_le (n := ω) le_top
  have hat : ∀ u, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f (e u) := fun u =>
    hf.contMDiffAt (hU.mem_nhds (heU u))
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
    (fun u => (hat u).comp u (he.contMDiff u))
    (fun u v h => he.isEmbedding.injective (hfi (heU u) (heU v) h)) fun u => ?_
  rw [mfderiv_comp u ((hat u).mdifferentiableAt (by simp))
    ((he.contMDiff u).mdifferentiableAt (by simp))]
  exact (hf' _ (heU u)).comp (he.isImmersion.injective_mfderiv (by simp) u)

/-- **A circle in a round disc of a surface is moved to the rim**, off the other circles and off
every set that misses the disc outside the circle. -/
theorem isSmoothCircleIsotopy_rim (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f U)
    (hf' : ∀ z ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)) (hfi : InjOn f U) {γ : Circle → ℂ}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) {c : ℂ} {R : ℝ} (hin : range γ ⊆ ball c R)
    (hsub : closedBall c R \ Jordan.inside (range γ) ⊆ U) {avoid : Set X}
    (havoid : Disjoint (f '' (closedBall c R \ Jordan.inside (range γ))) avoid) {n : ℕ}
    {κ κ' : Fin n → Circle → X} {j : Fin n}
    (hκ : ∀ l ≠ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (κ l) ∧ Disjoint (range (κ l)) avoid)
    (hκd : Pairwise fun l m => Disjoint (range (κ l)) (range (κ m)))
    (hdis : ∀ l ≠ j, Disjoint (f '' (closedBall c R \ Jordan.inside (range γ))) (range (κ l)))
    (hl : ∀ l ≠ j, range (κ' l) = range (κ l)) (hj : range (κ j) = f '' range γ)
    (hj' : range (κ' j) = f '' sphere c R) : FloerAnalysis.IsSmoothCircleIsotopy avoid κ κ' := by
  classical
  obtain ⟨F, hF, hF0, hF1, hFt⟩ := exists_isotopy_sphere hγ hin
  have hmem : ∀ t, range (fun u => f (F (t, u))) ⊆
      f '' (closedBall c R \ Jordan.inside (range γ)) := fun t => by
    rintro _ ⟨u, rfl⟩
    exact mem_image_of_mem f ((hFt t).2 u)
  have hr : ∀ t, range (fun u => f (F (t, u))) = f '' range fun u => F (t, u) := fun t =>
    range_comp f _
  refine ⟨fun l p => if l = j then f (F p) else κ l p.2, fun l => ?_, ?_, ?_,
    fun t _ => ⟨fun l => ?_, fun l m hlm => ?_⟩⟩
  · by_cases h : l = j
    · simp only [if_pos h]
      exact fun p => (hf.contMDiffAt (hU.mem_nhds (hsub ((hFt p.1).2 p.2)))).comp p (hF p)
    · simp only [if_neg h]
      exact (hκ l h).1.contMDiff.comp contMDiff_snd
  · congr 1
    funext l
    rcases eq_or_ne l j with rfl | h
    · simp only [↓reduceIte, hr, hF0, comp_apply, hj]
    · simp only [if_neg h, comp_apply]
  · congr 1
    funext l
    rcases eq_or_ne l j with rfl | h
    · simp only [↓reduceIte, hr, hF1, comp_apply, hj']
    · simp only [if_neg h, comp_apply, hl l h]
  · by_cases h : l = j
    · simp only [if_pos h]
      exact ⟨isSmoothEmbedding_comp hU hf hf' hfi (hFt t).1 fun u => hsub ((hFt t).2 u),
        havoid.mono_left (hmem t)⟩
    · simp only [if_neg h]
      exact hκ l h
  · by_cases h : l = j
    · have hm : m ≠ j := fun e => hlm (h.trans e.symm)
      simp only [if_pos h, if_neg hm]
      exact (hdis m hm).mono_left (hmem t)
    · by_cases hm : m = j
      · simp only [if_pos hm, if_neg h]
        exact ((hdis l h).mono_left (hmem t)).symm
      · simp only [if_neg hm, if_neg h]
        exact hκd hlm

end Surface

end FurtherProofs.BorderedSlides
