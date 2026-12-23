/-
A ribbon disc in radial position, straight at the centre and conical at the sphere.
-/
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.ConeRim
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.RadialRim
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.RibbonParam
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.TurnCentre
import Mathlib.Analysis.Complex.Basic

/-!
# Ribbon discs in radial position

The point of a ribbon disc nearest to the centre is pulled to the centre, the parameter is
stretched so that the disc is the cone over the knot near the sphere, and the spheres about the
centre are turned so that the disc is the first coordinate plane near the centre.  Between the two
ends the squared radius stays ribbon: the disc is a concordance of an unknot to the knot on which
the radius has no maximum.

## Main results

* `Kirby.ExoticTrace.exists_radialDisc`: the disc in radial position.
-/

open Set Metric Function Filter Module
open scoped Manifold Topology ContDiff InnerProductSpace

noncomputable section

namespace Kirby.ExoticTrace

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {S : Set (EuclideanSpace ℝ (Fin 4))}

/-- A ribbon disc through the centre, linear there, the cone over the knot at the sphere and
ribbon in between. -/
theorem exists_conedRibbonDisc (hS : Knot.IsRibbonDisc K S) :
    ∃ (F : ℂ → EuclideanSpace ℝ (Fin 4)) (A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) (ε : ℝ),
      0 < ε ∧ ε < 1 ∧ ContDiff ℝ ∞ F ∧ InjOn F (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ F z)) ∧ (∀ z, ‖z‖ < 1 → ‖F z‖ < 1) ∧
      (∀ θ : ℝ, F (Complex.exp (θ * Complex.I)) = K 0 θ) ∧
      (∀ z, |‖z‖ - 1| ≤ ε → F z = ‖z‖ • F (‖z‖⁻¹ • z)) ∧ Injective A ∧ F =ᶠ[𝓝 0] A ∧
      ∀ z, z ≠ 0 → ‖z‖ < 1 → IsRibbonAt F z := by
  obtain ⟨d, hd, hdi, hdd, hdin, hdK, hdout, hrib, hmin, h0, c, hc, hgrow⟩ := exists_ribbonParam hS
  obtain ⟨F, δ, hδ, hδ1, hF, hFd, hFi, hFdd, hFin, hFgrow, hF0⟩ :=
    exists_fingerMove hd hdi hdd hdin hmin h0 hc hgrow
  have hFev : ∀ z, δ < ‖z‖ → F =ᶠ[𝓝 z] d := fun z hz => by
    filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hz)] with y hy
      using hFd y (le_of_lt hy)
  have hFrib : ∀ z, z ≠ 0 → ‖z‖ < 1 → IsRibbonAt F z := fun z hz0 hz1 => by
    rcases le_or_gt ‖z‖ δ with h | h
    · exact isRibbonAt_of_inner_pos (hF.differentiable (by simp) z) (hFgrow z hz0 h)
    · exact (hrib z hz1).congr (hFev z h).symm
  have hFK : ∀ θ : ℝ, F (Complex.exp (θ * Complex.I)) = K 0 θ := fun θ => by
    rw [hFd _ (by rw [Complex.norm_exp_ofReal_mul_I]; exact hδ1.le), hdK]
  have hF1 : ∀ z, ‖z‖ = 1 → ‖F z‖ = 1 := fun z hz => by
    obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff z).1 hz
    rw [hFK]
    exact norm_eq_of_mem_sphere _
  have hO : IsOpen {z | F z ≠ 0} := isOpen_ne.preimage hF.continuous
  have hσgrow : ∀ z, ‖z‖ = 1 → 0 < fderiv ℝ (fun y => ‖F y‖) z z := fun z hz => by
    have h2 : HasFDerivAt (fun y => √(‖F y‖ ^ 2)) _ z :=
      ((hF.differentiable (by simp) z).hasFDerivAt.norm_sq).sqrt (by simp [hF1 z hz])
    rw [show (fun y => ‖F y‖) = fun y => √(‖F y‖ ^ 2) from
      funext fun y => (Real.sqrt_sq (norm_nonneg _)).symm, h2.fderiv]
    have hzδ : δ < ‖z‖ := hz ▸ hδ1
    have hd1 : ‖d z‖ = 1 := by rw [← hFd z hzδ.le]; exact hF1 z hz
    simp [(hFev z hzδ).fderiv_eq, (hFev z hzδ).self_of_nhds, hd1]
    linarith [hdout z hz]
  obtain ⟨G, η, hη, hη1, hG, hGi, hGd, hG1, hGin, hG0, hGn⟩ := exists_rayStretch hO
    (fun z hz => (hF.contDiffAt.norm ℝ hz).contDiffWithinAt)
    (fun z hz h => absurd (hF1 z (mem_sphere_zero_iff_norm.1 hz)) (by simp [h])) hF1 hσgrow
  have hG00 : G 0 = 0 := hG0.self_of_nhds
  have hGle : ∀ z ∈ closedBall (0 : ℂ) 1, G z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact mem_closedBall_zero_iff.2 (hGin z h).le
    · rwa [hG1 z h]
  obtain ⟨F₂, ε, hε, hε1, hF₂, hF₂i, hF₂d, hF₂in, hrim, hF₂0, hF₂r⟩ :=
    exists_coneRim (d := F ∘ G) (hF.comp hG) (hFi.comp hGi.injOn hGle) (fun z hz => by
      rw [fderiv_comp z (hF.differentiable (by simp) _) (hG.differentiable (by simp) z)]
      exact (hFdd _ (hGle z hz)).comp (hGd z).1)
      (fun z hz => hFin _ (hGin z hz)) hη hη1 hGn
  have hone : ∀ z, ‖z‖ = 1 → F₂ z = F z := fun z hz => by
    rw [hrim z (by simp [hz, hε.le]), hz, one_smul, inv_one, one_smul, comp_apply, hG1 z hz]
  refine ⟨F₂, fderiv ℝ d 0, ε, hε, hε1, hF₂, hF₂i, hF₂d, hF₂in, fun θ => ?_, fun z hz => ?_,
    hdd 0 (mem_closedBall_self zero_le_one), ?_, fun z hz0 hz1 => ?_⟩
  · rw [hone _ (Complex.norm_exp_ofReal_mul_I θ), hFK]
  · have hz0 : z ≠ 0 := fun h => by
      rw [h] at hz
      simp at hz
      linarith
    have hn : ‖‖z‖⁻¹ • z‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hz0
    rw [hrim z hz, hrim (‖z‖⁻¹ • z) (by rw [hn]; simp [hε.le]), hn, one_smul, inv_one, one_smul]
  · refine hF₂0.trans ?_
    filter_upwards [hG0, hF0] with y hy hy' using by rw [comp_apply, hy, id, hy']
  · rcases hF₂r z hz1 with h | h
    · exact isRibbonAt_of_inner_pos (hF₂.differentiable (by simp) z) h
    · exact ((hFrib _ (fun e => hz0 (hGi (e.trans hG00.symm))) (hGin z hz1)).comp
        (hF.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
        (hG.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt (hGd z)).congr h.symm

/-- An injective linear map of the plane is an isometry after a positive change of the plane. -/
theorem exists_isometric_comp (A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) (hA : Injective A) :
    ∃ Q : ℂ →L[ℝ] ℂ, 0 < Q.det ∧ ‖A (Q 1)‖ = 1 ∧ ‖A (Q Complex.I)‖ = 1 ∧
      ⟪A (Q 1), A (Q Complex.I)⟫_ℝ = 0 := by
  set a := A 1 with hadef
  set b := A Complex.I with hbdef
  set s := ⟪a, b⟫_ℝ / ‖a‖ ^ 2 with hsdef
  have ha : 0 < ‖a‖ := norm_pos_iff.2 fun h => one_ne_zero (hA (h.trans (map_zero A).symm))
  have hb : 0 < ‖b - s • a‖ := norm_pos_iff.2 fun h => by
    rw [hadef, hbdef, ← map_smul, ← map_sub] at h
    have h' := congrArg Complex.im (hA (h.trans (map_zero A).symm))
    simp at h'
  set p := ‖a‖⁻¹ with hpdef
  set q := ‖b - s • a‖⁻¹ with hqdef
  let Q : ℂ →L[ℝ] ℂ := Complex.reCLM.smulRight ((p : ℂ)) +
    Complex.imCLM.smulRight ((q : ℂ) * (Complex.I - s))
  have h1 : A (Q 1) = p • a := by
    rw [show Q 1 = p • (1 : ℂ) by simp [Q, Complex.real_smul], map_smul]
  have hI : A (Q Complex.I) = q • (b - s • a) := by
    rw [show Q Complex.I = q • (Complex.I - s • (1 : ℂ)) by simp [Q, Complex.real_smul], map_smul,
      map_sub, map_smul]
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [Q, LinearMap.toMatrix_apply]
    positivity
  · rw [h1, norm_smul, hpdef, norm_inv, norm_norm, inv_mul_cancel₀ ha.ne']
  · rw [hI, norm_smul, hqdef, norm_inv, norm_norm, inv_mul_cancel₀ hb.ne']
  · rw [h1, hI, real_inner_smul_left, real_inner_smul_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hsdef, div_mul_cancel₀ _ (by positivity),
      sub_self, mul_zero, mul_zero]

/-- **A ribbon disc in radial position.**  It is the first coordinate plane near the centre, the
cone over the knot near the sphere and ribbon in between. -/
theorem exists_radialDisc (hS : Knot.IsRibbonDisc K S) :
    ∃ (D : ℂ → EuclideanSpace ℝ (Fin 4)) (ε : ℝ), 0 < ε ∧ ε < 1 ∧ ContDiff ℝ ∞ D ∧
      InjOn D (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ D z)) ∧
      (∀ z, ‖z‖ < 1 → ‖D z‖ < 1) ∧ (∀ θ : ℝ, D (Complex.exp (θ * Complex.I)) = K 0 θ) ∧
      (∀ z, |‖z‖ - 1| ≤ ε → D z = ‖z‖ • D (‖z‖⁻¹ • z)) ∧
      (∀ z, ‖z‖ ≤ ε → D z = toR4 (z, 0)) ∧ ∀ z, z ≠ 0 → ‖z‖ < 1 → IsRibbonAt D z := by
  obtain ⟨F, A, ε, hε, hε1, hF, hFi, hFd, hFin, hFK, hrim, hA, hFA, hrib⟩ :=
    exists_conedRibbonDisc hS
  obtain ⟨Q, hQ, hQ1, hQI, hQ1I⟩ := exists_isometric_comp A hA
  -- the parameter is changed near the centre
  obtain ⟨Φ, hΦ, hΦQ⟩ := Manifold.exists_isPush_comp_eventuallyEq (E := ℂ) (M := ℂ)
    (o := Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (Module.finBasis ℝ ℂ).orientation)
    (oE := (Module.finBasis ℝ ℂ).orientation) (f := id) (g := Q)
    (isOpen_ball (x := (0 : ℂ)) (ε := 1 - ε)) (convex_ball 0 _).isPreconnected contMDiff_id
    Q.contDiff.contMDiff (Manifold.Orientation.preservesAt_id _ _)
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by rwa [Q.fderiv]))
    (by simpa using hε1) (by simpa using hε1)
  have hΦc : ContDiff ℝ ∞ Φ := Φ.contMDiff.contDiff
  have hΦ0 : Φ 0 = 0 := by simpa using hΦQ.self_of_nhds
  have hfix : ∀ z, 1 - ε ≤ ‖z‖ → Φ z = z := fun z hz =>
    hΦ.eq_of_notMem (by rw [mem_ball_zero_iff, not_lt]; exact hz)
  have hΦin : ∀ z, ‖z‖ < 1 → ‖Φ z‖ < 1 := fun z hz => not_le.1 fun h => by
    have e : Φ z = z := Φ.injective (hfix _ ((by linarith : 1 - ε ≤ 1).trans h))
    rw [e] at h
    linarith
  have hΦle : ∀ z ∈ closedBall (0 : ℂ) 1, Φ z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact mem_closedBall_zero_iff.2 (hΦin z h).le
    · rwa [hfix z (by linarith)]
  have hbij : ∀ z, Bijective (fderiv ℝ Φ z) := fun z => by
    rw [← mfderiv_eq_fderiv]
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) z).bijective
  -- the spheres near the centre are turned
  obtain ⟨Ψ, R, hΨ, hΨi, hΨd, hΨn, hΨfix, hΨR, hR1, hRI⟩ :=
    exists_turnCentre hQ1 hQI hQ1I (r := 1 - ε) (by linarith)
  set D := fun z => Ψ (F (Φ z)) with hDdef
  have hDrim : ∀ z, |‖z‖ - 1| ≤ ε → D z = F z := fun z hz => by
    have hge : 1 - ε ≤ ‖z‖ := by linarith [(abs_le.1 hz).1]
    simp only [D, hfix z hge]
    refine hΨfix _ ?_
    rw [hrim z hz, norm_smul, norm_norm]
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff (‖z‖⁻¹ • z)).1
      (norm_smul_inv_norm (𝕜 := ℝ) (fun h => by rw [h, norm_zero] at hge; linarith))
    rw [← hθ, hFK, norm_eq_of_mem_sphere, mul_one]
    exact hge
  have h0 : ∀ᶠ z in 𝓝 0, D z = toR4 (z, 0) := by
    have hF0 : Tendsto (F ∘ Φ) (𝓝 0) (𝓝 0) := (hF.continuous.comp hΦc.continuous).tendsto' 0 0
      (by rw [comp_apply, hΦ0, hFA.self_of_nhds, map_zero])
    have hΦt : Tendsto Φ (𝓝 0) (𝓝 0) := hΦc.continuous.tendsto' 0 0 hΦ0
    filter_upwards [hΦQ, hΦt.eventually hFA, hF0.eventually hΨR] with z h1 h2 h3
    simp only [id_eq] at h1
    simp only [comp_apply] at h3
    simp only [D]
    rw [h3, h2, h1]
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by simp [Complex.real_smul]
    have hz' : (z, (0 : ℂ)) = z.re • ((1 : ℂ), (0 : ℂ)) + z.im • (Complex.I, (0 : ℂ)) := by
      simp [Complex.real_smul]
    rw [hz', map_add, map_smul, map_smul, ← hR1, ← hRI]
    conv_lhs => rw [hz]
    simp only [map_add, map_smul]
  obtain ⟨δ, hδ, hδ0⟩ := nhds_basis_closedBall.eventually_iff.1 h0
  have hd' : ∀ z, fderiv ℝ D z = (fderiv ℝ Ψ (F (Φ z))).comp
      ((fderiv ℝ F (Φ z)).comp (fderiv ℝ Φ z)) := fun z => by
    rw [← fderiv_comp z (hF.differentiable (by simp) _) (hΦc.differentiable (by simp) z)]
    exact fderiv_comp z (hΨ.differentiable (by simp) _)
      ((hF.comp hΦc).differentiable (by simp) z)
  refine ⟨D, min ε δ, lt_min hε hδ, (min_le_left _ _).trans_lt hε1, hΨ.comp (hF.comp hΦc),
    fun z hz w hw e => Φ.injective (hFi (hΦle z hz) (hΦle w hw) (hΨi e)), fun z hz => ?_,
    fun z hz => (hΨn _).trans_lt (hFin _ (hΦin z hz)), fun θ => ?_, fun z hz => ?_,
    fun z hz => hδ0 (mem_closedBall_zero_iff.2 (hz.trans (min_le_right _ _))),
    fun z hz0 hz1 => ?_⟩
  · rw [hd']
    exact (hΨd _).comp ((hFd _ (hΦle z hz)).comp (hbij z).1)
  · rw [hDrim _ (by simp [Complex.norm_exp_ofReal_mul_I, hε.le]), hFK]
  · have hz' := hz.trans (min_le_left ε δ)
    rw [hDrim z hz', hrim z hz', hDrim]
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz'; simp at hz'; linarith
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)]
    simp [hε.le]
  · have h := (hrib (Φ z) (fun e => hz0 (Φ.injective (e.trans hΦ0.symm))) (hΦin z hz1)).comp
      (hF.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
      (hΦc.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt (hbij z)
    intro hc
    have e : (fun y => ‖D y‖ ^ 2) = fun y => ‖(F ∘ Φ) y‖ ^ 2 := funext fun y => by
      simp [D, hΨn]
    rw [e] at hc ⊢
    exact h hc

end Kirby.ExoticTrace

end
