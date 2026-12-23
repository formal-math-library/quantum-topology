/-
The tube over a ribbon disc in radial position is standard at both ends.
-/
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.RibbonThick
import Canon.Lemmas.Knot.DiscTube
import Canon.Lemmas.Knot.DiscTubeFraming

/-!
# The thickened ribbon disc

The tube over a ribbon disc in radial position, already conical near the sphere, is made the
standard tube of the coordinate plane near the centre: first its fibre is turned there, along a
path of non-singular maps, so that its normal part at the centre is the identity, then it is
blended with the standard tube.

## Main results

* `Kirby.ExoticTrace.exists_ribbonThickDisc`: the thickened ribbon disc.
-/

open Set Metric Function Filter
open scoped Manifold Topology ContDiff InnerProductSpace

noncomputable section

namespace Kirby.ExoticTrace

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {S : Set (EuclideanSpace ℝ (Fin 4))}
  {D : ℂ → EuclideanSpace ℝ (Fin 4)} {Δ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)}

/-- A neighbourhood of the centre contains a disc of small squared radius. -/
theorem exists_sq_radius_subset {p : ℂ → Prop} (h : ∀ᶠ z in 𝓝 0, p z) :
    ∃ a > 0, ∀ z, ‖z‖ ^ 2 ≤ a → p z := by
  obtain ⟨r, hr, hp⟩ := nhds_basis_closedBall.eventually_iff.1 h
  exact ⟨r ^ 2, by positivity, fun z hz =>
    hp (mem_closedBall_zero_iff.2 ((pow_le_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1 hz))⟩

/-- At a point of the disc near the centre the normal part of the tube has positive determinant
when the tube is an oriented cone near the sphere. -/
theorem exists_normalPart (T : Knot.Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hΔ : ContDiff ℝ ∞ Δ)
    (hd : ∀ z ∈ closedBall (0 : ℂ) 1, Bijective (fderiv ℝ Δ (z, 0))) {η : ℝ} (hη : 0 < η)
    (hrim : ∀ z b, |‖z‖ - 1| ≤ η → Δ (z, b) = radialTube T (z, b))
    (h0 : ∀ᶠ z in 𝓝 (0 : ℂ), Δ (z, 0) = toR4 (z, 0)) :
    ∃ N : ℂ →L[ℝ] ℂ, 0 < N.det ∧ (∀ b, (toR4.symm (fderiv ℝ Δ (0, 0) (0, b))).2 = N b) ∧
      ∀ u, fderiv ℝ Δ (0, 0) (u, 0) = toR4 (u, 0) := by
  have hu : ∀ u, fderiv ℝ Δ (0, 0) (u, 0) = toR4 (u, 0) := fun u => by
    have h1 : HasFDerivAt (fun z : ℂ => toR4 (z, 0))
        ((fderiv ℝ Δ (0, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) 0 :=
      ((hΔ.differentiable (by simp) (0, 0)).hasFDerivAt.comp (f := fun z : ℂ => (z, (0 : ℂ))) 0
        (hasFDerivAt_prodMk_left 0 0)).congr_of_eventuallyEq (h0.mono fun z hz => hz.symm)
    exact DFunLike.congr_fun (h1.unique
      (((toR4 : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
        (ContinuousLinearMap.inl ℝ ℂ ℂ)).hasFDerivAt)) u
  refine ⟨(ContinuousLinearMap.snd ℝ ℂ ℂ).comp
    ((toR4.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ).comp
      ((fderiv ℝ Δ (0, 0)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ))), ?_, fun b => rfl, hu⟩
  set det' : ℝ → ℝ := fun t => ((fderiv ℝ Δ ((t : ℂ), 0)).comp
    (toR4.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ)).det with hdet'
  have hc : Continuous det' := ContinuousLinearMap.continuous_det.comp
    (((hΔ.continuous_fderiv (by simp)).comp
      (Complex.continuous_ofReal.prodMk continuous_const)).clm_comp continuous_const)
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, det' t ≠ 0 := fun t ht h => by
    refine (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h) (LinearMap.ker_eq_bot.2 ?_)
    exact (hd _ (by simpa [abs_of_nonneg ht.1] using ht.2)).1.comp toR4.symm.injective
  have hev : Δ =ᶠ[𝓝 ((1 : ℂ), (0 : ℂ))] radialTube T := by
    filter_upwards [(continuous_fst.norm.sub continuous_const).abs.continuousAt.eventually_lt
      continuousAt_const (show |‖((1 : ℂ), (0 : ℂ)).1‖ - 1| < η by simpa using hη)] with p hp
    exact hrim p.1 p.2 hp.le
  have h1 : 0 < det' 1 := by
    simp only [det', Complex.ofReal_one, hev.fderiv_eq]
    exact det_fderiv_radialTube_pos T hT
  have hpos : 0 < det' 0 := by
    by_contra h
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc zero_le_one hc.continuousOn ⟨not_lt.1 h, h1.le⟩
    exact hne t ht ht0
  set M : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    (toR4.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ).comp (fderiv ℝ Δ (0, 0))
  have key := det_eq_of_triangular M ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
    (M.comp (ContinuousLinearMap.inr ℝ ℂ ℂ))) (fun u => by simp [M, hu u]) fun b => rfl
  refine key.symm ▸ lt_of_lt_of_eq hpos ?_
  simp only [det', Complex.ofReal_zero, ContinuousLinearMap.det]
  rw [← LinearMap.det_conj (M : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) toR4.toLinearEquiv]
  congr 1
  refine LinearMap.ext fun v => ?_
  simp [M]

/-- **The tube is made standard at the centre.** -/
theorem exists_centreTube (T : Knot.Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hΔ : ContDiff ℝ ∞ Δ)
    (hΔD : ∀ z, Δ (z, 0) = D z)
    (hd : ∀ z ∈ closedBall (0 : ℂ) 1, Bijective (fderiv ℝ Δ (z, 0))) {η : ℝ} (hη : 0 < η)
    (hη1 : η < 1) (hrim : ∀ z b, |‖z‖ - 1| ≤ η → Δ (z, b) = radialTube T (z, b))
    (hD0 : ∀ᶠ z in 𝓝 (0 : ℂ), D z = toR4 (z, 0)) :
    ∃ (Δ' : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (δ : ℝ), 0 < δ ∧ δ ≤ η ∧ ContDiff ℝ ∞ Δ' ∧
      (∀ z, Δ' (z, 0) = D z) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, Bijective (fderiv ℝ Δ' (z, 0))) ∧
      (∀ z b, |‖z‖ - 1| ≤ δ → Δ' (z, b) = radialTube T (z, b)) ∧
      ∀ z b, ‖z‖ ≤ δ → Δ' (z, b) = toR4 (z, b) := by
  obtain ⟨N, hN, hNb, hNu⟩ := exists_normalPart T hT hΔ hd hη hrim
    (hD0.mono fun z hz => by rw [hΔD, hz])
  have hNne : N.det ≠ 0 := hN.ne'
  let e : ℂ ≃ₗ[ℝ] ℂ := LinearEquiv.ofIsUnitDet (v := Complex.basisOneI) (v' := Complex.basisOneI)
    (f := (N : ℂ →ₗ[ℝ] ℂ)) (by rw [LinearMap.det_toMatrix]; exact isUnit_iff_ne_zero.2 hNne)
  have hNe : ∀ b, N (e.symm b) = b := fun b => e.apply_symm_apply b
  obtain ⟨P, hP, hP0, hP1, hPi⟩ := exists_fibrePath e.symm.toContinuousLinearEquiv
    (by
      have h : LinearMap.det (e.symm : ℂ →ₗ[ℝ] ℂ) * N.det = 1 := by
        rw [ContinuousLinearMap.det, ← LinearMap.det_comp,
          show (e.symm : ℂ →ₗ[ℝ] ℂ).comp (N : ℂ →ₗ[ℝ] ℂ) = LinearMap.id from
            LinearMap.ext fun b => e.symm_apply_apply b, LinearMap.det_id]
      exact pos_of_mul_pos_left (h.symm ▸ one_pos) hN.le)
  -- the fibre is turned near the centre
  obtain ⟨a, ha, haη⟩ := exists_sq_radius_subset (p := fun z => ‖z‖ < 1 - η)
    (continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hη1))
  set Δ₁ := fun q : ℂ × ℂ => Δ (q.1, P (nearCentre a q.1) q.2) with hΔ₁def
  have hPs : ContDiff ℝ ∞ fun q : ℂ × ℂ => P (nearCentre a q.1) q.2 :=
    (hP.comp ((contDiff_nearCentre a).comp contDiff_fst)).clm_apply contDiff_snd
  have hΔ₁ : ContDiff ℝ ∞ Δ₁ := hΔ.comp (contDiff_fst.prodMk hPs)
  have hd₁ : ∀ z v, fderiv ℝ Δ₁ (z, 0) v =
      fderiv ℝ Δ (z, 0) (v.1, P (nearCentre a z) v.2) := fun z v => by
    have hc : HasFDerivAt (fun q : ℂ × ℂ => P (nearCentre a q.1)) _ (z, (0 : ℂ)) :=
      ((hP.comp ((contDiff_nearCentre a).comp contDiff_fst)).differentiable (by simp) _).hasFDerivAt
    have h := (hΔ.differentiable (by simp) (z, P (nearCentre a z) 0)).hasFDerivAt.comp
      (f := fun q : ℂ × ℂ => (q.1, P (nearCentre a q.1) q.2)) (z, (0 : ℂ))
      (hasFDerivAt_fst.prodMk (hc.clm_apply hasFDerivAt_snd))
    have h' : HasFDerivAt Δ₁ _ (z, (0 : ℂ)) := h
    rw [h'.fderiv]
    simp
  have hP01 : ∀ z, nearCentre a z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hb₁ : ∀ z ∈ closedBall (0 : ℂ) 1, Bijective (fderiv ℝ Δ₁ (z, 0)) := fun z hz =>
    bijective_of_injective_four fun v v' h => by
      rw [hd₁, hd₁] at h
      have h' := Prod.ext_iff.1 ((hd z hz).1 h)
      exact Prod.ext h'.1 (hPi _ (hP01 z) h'.2)
  have hcore : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ ^ 2 ≤ a / 2 ∧ D z = toR4 (z, 0) :=
    ((((continuous_norm.pow 2).continuousAt (x := (0 : ℂ))).eventually_lt continuousAt_const
      (by simpa using half_pos ha)).mono fun z hz => le_of_lt hz).and hD0
  -- the combinations with the standard tube are non-singular near the centre
  obtain ⟨r, hr, hinj⟩ := exists_radius_forall_injective (F := fun z => fderiv ℝ Δ₁ (z, 0))
    (G := fun _ => (toR4 : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4))) (isCompact_singleton (x := 0))
    (fun z _ => ((hΔ₁.continuous_fderiv (by simp)).comp
      (continuous_id.prodMk continuous_const)).continuousAt)
    (fun z _ => continuousAt_const) (by
      rintro _ rfl t -
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h0 : nearCentre a 0 = 1 := nearCentre_eq_one ha (by simp; linarith)
      have e1 : fderiv ℝ Δ₁ (0, 0) v =
          toR4 (v.1, 0) + fderiv ℝ Δ (0, 0) (0, e.symm v.2) := by
        rw [hd₁, h0, hP1, ← hNu, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
        rfl
      simp only [add_apply, smul_apply, sub_apply, e1] at hv
      have h := congrArg toR4.symm hv
      simp only [map_add, map_smul, map_sub, map_zero, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply] at h
      have h2 : v.2 = 0 := by
        have h' := congrArg Prod.snd h
        simpa [hNb, hNe] using h'
      have h1 : v.1 = 0 := by
        have h' := congrArg Prod.fst h
        simpa [h2, Prod.mk_zero_zero] using h'
      exact Prod.ext h1 h2)
  obtain ⟨b, hb, hbp⟩ := exists_sq_radius_subset
    (p := fun z => (‖z‖ ^ 2 ≤ a / 2 ∧ D z = toR4 (z, 0)) ∧ ‖z‖ < min r (1 - η))
    (hcore.and (continuous_norm.continuousAt.eventually_lt continuousAt_const
      (by simpa using ⟨hr, hη1⟩)))
  have hs : ContDiff ℝ ∞ (blend (nearCentre b) Δ₁ toR4) :=
    contDiff_blend hΔ₁ (contDiff_nearCentre b) fun q => Or.inr toR4.contDiff.contDiffAt
  have hzero : ∀ z, Δ₁ (z, 0) = D z := fun z => by simp [Δ₁, hΔD]
  refine ⟨blend (nearCentre b) Δ₁ toR4, min η √(b / 2), by positivity, min_le_left _ _, hs,
    fun z => ?_, fun z hz => bijective_of_injective_four ?_, fun z w hz => ?_, fun z w hz => ?_⟩
  · rw [blend_of_eq (q := (z, (0 : ℂ))) (fun h => by
      rw [hzero, (hbp z (le_of_not_gt fun h' => h (nearCentre_eq_zero hb h'.le))).1.2]), hzero]
  · rcases le_or_gt (‖z‖ ^ 2) b with h | h
    · rw [fderiv_blend (hΔ₁.differentiable (by simp) _) toR4.differentiableAt
        ((contDiff_nearCentre b).differentiable (by simp) _) (by rw [hzero, (hbp z h).1.2]),
        toR4.fderiv]
      exact hinj z 0 rfl (by simpa using ((hbp z h).2.le.trans (min_le_left _ _))) _
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · rw [EventuallyEq.fderiv_eq (f := Δ₁) ((continuousAt_fst (p := (z, (0 : ℂ)))).eventually
        (continuousAt_const.eventually_lt (continuous_norm.pow 2).continuousAt h)
          |>.mono fun p hp => blend_of_eq_zero (nearCentre_eq_zero hb (le_of_lt hp)))]
      exact (hb₁ z hz).1
  · have hz0 : nearCentre b z = 0 := nearCentre_eq_zero hb (le_of_not_gt fun h => by
      have := (hbp z h.le).2.trans_le (min_le_right _ _)
      linarith [(abs_le.1 (hz.trans (min_le_left _ _))).1])
    have hza : nearCentre a z = 0 := nearCentre_eq_zero ha (le_of_not_gt fun h => by
      linarith [haη z h.le, (abs_le.1 (hz.trans (min_le_left _ _))).1])
    rw [blend_of_eq_zero (q := (z, w)) hz0]
    simp only [Δ₁, hza, hP0, ContinuousLinearMap.id_apply]
    exact hrim z w (hz.trans (min_le_left _ _))
  · refine blend_of_eq_one (q := (z, w)) (nearCentre_eq_one hb ?_)
    exact (Real.le_sqrt (norm_nonneg z) (by positivity)).1 (hz.trans (min_le_right _ _))

/-- **The thickened ribbon disc.**  A ribbon disc with an oriented tube without linking has a
thickening, conical near the sphere and standard near the centre, on whose core the radius is
ribbon away from the centre. -/
theorem exists_ribbonThickDisc (hS : Knot.IsRibbonDisc K S) (T : Knot.Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hlk : (T.corePair 0).sphereLinkingNumber 0 1 = 0) :
    ∃ (Δ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (ε : ℝ), 0 < ε ∧ ContDiff ℝ ∞ Δ ∧
      InjOn Δ (closedBall 0 1 ×ˢ closedBall 0 ε) ∧
      (∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) ε, Bijective (fderiv ℝ Δ q)) ∧
      (∀ z b, ‖z‖ < 1 → ‖b‖ ≤ ε → ‖Δ (z, b)‖ < 1) ∧
      (∀ z b, |‖z‖ - 1| ≤ ε → ‖b‖ ≤ ε → Δ (z, b) = radialTube T (z, b)) ∧
      (∀ z b, ‖z‖ ≤ ε → ‖b‖ ≤ ε → Δ (z, b) = toR4 (z, b)) ∧
      ∀ z, z ≠ 0 → ‖z‖ < 1 → IsRibbonAt (fun y => Δ (y, 0)) z := by
  obtain ⟨D, εD, hεD, hεD1, hD, hDi, hDd, hDin, hDK, hcone, hD0, hrib⟩ := exists_radialDisc hS
  have hout : ∀ z, ‖z‖ = 1 → 0 < ⟪D z, fderiv ℝ D z z⟫_ℝ := fun z hz => by
    have hn : ∀ᶠ y in 𝓝 z, ‖D y‖ = ‖y‖ := by
      filter_upwards [(continuous_norm.sub continuous_const).abs.continuousAt.eventually_lt
        continuousAt_const (show |‖z‖ - 1| < εD by simpa [hz] using hεD)] with y hy
      have hy0 : y ≠ 0 := fun h => by rw [h] at hy; simp at hy; linarith
      rw [hcone y hy.le, norm_smul, norm_norm]
      obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff (‖y‖⁻¹ • y)).1
        (norm_smul_inv_norm (𝕜 := ℝ) hy0)
      rw [← hθ, hDK, norm_eq_of_mem_sphere, mul_one]
    rw [inner_fderiv_eq (hD.differentiable (by simp) z) hn, real_inner_self_eq_norm_sq, hz,
      one_pow]
    exact one_pos
  obtain ⟨n, Δ₀, δ, hδ, hδ1, hΔ₀, hi₀, hd₀, hin₀, hT₀, -, hc₀⟩ :=
    T.exists_discTube hD hDi hDd hDin hDK hout
  obtain rfl : n = 0 :=
    T.eq_zero_of_twisted_discTube hlk n Δ₀ hδ hΔ₀.continuous.continuousOn hi₀ hin₀ hT₀
  obtain ⟨Δ₁, η, hη, hη1, hΔ₁, hc₁, hd₁, hrim₁⟩ := exists_rimTube T hΔ₀ hc₀
    (fun z hz => hd₀ _ ⟨hz, mem_closedBall_self hδ.le⟩) hεD hδ
    (fun θ w hw => by simpa using hT₀ θ w hw) hDK hcone
  obtain ⟨Δ₂, δ', hδ', -, hΔ₂, hc₂, hd₂, hrim₂, hmid⟩ := exists_centreTube T hT hΔ₁ hc₁ hd₁ hη hη1
    hrim₁ (eventually_of_mem (closedBall_mem_nhds 0 hεD)
      fun z hz => hD0 z (mem_closedBall_zero_iff.1 hz))
  obtain ⟨ε, hε, hεle, hi, hd, hin⟩ := exists_discNeighbourhood hΔ₂
    (by simpa only [hc₂] using hDi) hd₂ (by simpa only [hc₂] using hDin) hδ' fun z b hz _ => by
      rw [hrim₂ z b hz, radialTube, norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]
  exact ⟨Δ₂, ε, hε, hΔ₂, hi, hd, hin, fun z b hz _ => hrim₂ z b (hz.trans hεle),
    fun z b hz _ => hmid z b (hz.trans hεle), fun z h0 h1 => by simpa only [hc₂] using hrib z h0 h1⟩

end Kirby.ExoticTrace

end
