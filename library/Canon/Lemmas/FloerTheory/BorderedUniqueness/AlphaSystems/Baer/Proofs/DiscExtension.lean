/-
A map of a smooth Jordan curve extended over the discs.
-/
import Canon.Bridge.Proofs.Surface.PunctureNormal.CircleExtension
import Canon.Lemmas.Jordan.SmoothDisc
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Extending over discs

A local diffeomorphism near a smooth Jordan curve which carries it onto another one, and carries
points outside the first one, as near as wished to a point of the curve, to points outside the
second one, extends over the insides.

## Main results

* `FloerTheory.BorderedUniqueness.Baer.exists_disc_extension`.
-/

open Set Filter Topology Metric Function Complex Jordan
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FloerTheory.BorderedUniqueness.Baer

/-- An embedded disc with its smooth inverse. -/
private theorem exists_disc_chart {β : ℂ → ℂ} {O : Set ℂ} (hβ : ContDiff ℝ ∞ β) (hO : IsOpen O)
    (hinj : InjOn β O) (hd : ∀ z ∈ O, Injective (fderiv ℝ β z)) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, e.source = O ∧ ⇑e = β ∧
      ∀ y ∈ e.target, ContDiffAt ℝ ∞ e.symm y ∧ Injective (fderiv ℝ e.symm y) := by
  have hd' : ∀ z ∈ O, ∃ A : ℂ ≃L[ℝ] ℂ, HasStrictFDerivAt β (A : ℂ →L[ℝ] ℂ) z := fun z hz =>
    ⟨(LinearEquiv.ofInjectiveEndo _ (show Injective (fderiv ℝ β z).toLinearMap from
        hd z hz)).toContinuousLinearEquiv,
      (hβ.contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)⟩
  set e := OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv β O)
    hβ.continuous.continuousOn
    (fun U hU => by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨A, hA⟩ := hd' x x.2
      have h1 : Subtype.val '' U ∈ 𝓝 (x : ℂ) :=
        (hO.isOpenMap_subtype_val U hU).mem_nhds ⟨x, hx, rfl⟩
      have := hA.map_nhds_eq_of_equiv ▸ image_mem_map h1
      rwa [image_image] at this) hO
  refine ⟨e, rfl, rfl, fun y hy => ?_⟩
  obtain ⟨A, hA⟩ := hd' _ (e.map_target hy)
  have hA' : HasFDerivAt e (A : ℂ →L[ℝ] ℂ) (e.symm y) := hA.hasFDerivAt
  refine ⟨e.contDiffAt_symm hy hA' hβ.contDiffAt, ?_⟩
  rw [(e.hasFDerivAt_symm hy hA').fderiv]
  exact A.symm.injective

/-- The radial derivative of the square of the norm of `h`. -/
private def radial (h : ℂ → ℂ) (z : ℂ) : ℝ :=
  fderiv ℝ (fun w => ‖h w‖ ^ 2) z z

/-- Where a map of the circle to itself has bijective differential, the radial derivative is not
zero. -/
private theorem radial_ne_zero {h : ℂ → ℂ} {z : ℂ} (hz : ‖z‖ = 1) (hd : DifferentiableAt ℝ h z)
    (hi : Injective (fderiv ℝ h z)) (hs : ∀ w, ‖w‖ = 1 → ‖h w‖ = 1) : radial h z ≠ 0 := by
  intro h0
  have hn : HasFDerivAt (fun w => ‖h w‖ ^ 2) _ z := hd.hasFDerivAt.norm_sq
  have hc : HasDerivAt (fun t : ℝ => z * exp (t * I)) (z * I) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).cexp.const_mul z
  have hz0 : z * exp (((0 : ℝ) : ℂ) * I) = z := by simp
  have h1 := (hz0 ▸ hn : HasFDerivAt _ _ (z * exp (((0 : ℝ) : ℂ) * I))).comp_hasDerivAt (0 : ℝ) hc
  have h2 : HasDerivAt ((fun w => ‖h w‖ ^ 2) ∘ fun t : ℝ => z * exp (t * I)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    show ‖h (z * exp (t * I))‖ ^ 2 = 1
    rw [hs _ (by rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, hz]), one_pow]
  have h3 := h1.unique h2
  rw [hz0] at h3
  rw [radial, hn.fderiv] at h0
  -- the differential has image orthogonal to the value
  have hzi : ∀ v : ℂ, v = (v * conj z).re • z + (v * conj z).im • (z * I) := fun v => by
    have h4 : conj z * z = 1 := by rw [conj_mul', hz]; simp
    rw [real_smul, real_smul]
    have h5 := re_add_im (v * conj z)
    linear_combination -v * h4 - z * h5
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective (f := (fderiv ℝ h z).toLinearMap)).1 hi
    (h z)
  have hv' : fderiv ℝ h z v = h z := hv
  have h6 : ∀ T : ℂ →L[ℝ] ℝ, T z = 0 → T (z * I) = 0 → T v = 0 := fun T a b => by
    rw [hzi v, map_add, map_smul, map_smul, a, b, smul_zero, smul_zero, add_zero]
  have h7 := h6 _ h0 h3
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, coe_innerSL_apply,
    smul_apply, hv', real_inner_self_eq_norm_sq, hs z hz] at h7
  norm_num at h7

/-- Beside the circle the sign of the radial derivative says on which side the values lie. -/
private theorem eventually_side {h : ℂ → ℂ} {z : ℂ} (hz : ‖z‖ = 1)
    (hd : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 h w) (hs : ∀ w, ‖w‖ = 1 → ‖h w‖ = 1)
    (hr : radial h z < 0) : ∀ᶠ w in 𝓝 z, (1 < ‖w‖ → ‖h w‖ < 1) ∧ (‖w‖ < 1 → 1 < ‖h w‖) := by
  have hcont : ContinuousAt (radial h) z := by
    have h1 : ContDiffAt ℝ 1 (fun w => ‖h w‖ ^ 2) z := hd.self_of_nhds.norm_sq ℝ
    exact (h1.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_id
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hd.and (hcont.eventually_lt continuousAt_const hr)).and
      ((isOpen_ne (x := (0 : ℂ))).mem_nhds (norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero))))
  filter_upwards [ball_mem_nhds z (half_pos hε)] with w hw
  rw [mem_ball] at hw
  have hw0 : w ≠ 0 := (hball (hw.trans (half_lt_self hε))).2
  set e : ℂ := (‖w‖⁻¹ : ℝ) • w
  have he : ‖e‖ = 1 := by simp [e, hw0]
  have hwe : w = ‖w‖ • e := by simp [e, hw0]
  have hmem : ∀ t ∈ uIcc 1 ‖w‖, dist (t • e) z < ε := fun t ht => by
    have h1 : dist (t • e) w = |t - ‖w‖| := by
      conv_lhs => rw [hwe]
      rw [dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
    have h2 : |t - ‖w‖| ≤ |‖w‖ - 1| :=
      (Set.abs_sub_right_of_mem_uIcc ht).trans_eq' (abs_sub_comm _ _)
    have h3 : |‖w‖ - 1| ≤ dist w z := by
      rw [← hz, dist_eq_norm]; exact abs_norm_sub_norm_le w z
    linarith [dist_triangle (t • e) w z]
  let ψ : ℝ → ℝ := fun t => ‖h (t • e)‖ ^ 2
  have hψ : ∀ t ∈ uIcc 1 ‖w‖, ∃ d < 0, HasDerivAt ψ d t := fun t ht => by
    obtain ⟨⟨hc, hneg⟩, hne⟩ := hball (hmem t ht)
    have ht0 : 0 < t := lt_of_lt_of_le (lt_min one_pos (norm_pos_iff.2 hw0)) ht.1
    have hb := ((hc.norm_sq ℝ).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const e)
    refine ⟨_, ?_, hb⟩
    rw [radial, map_smul, smul_eq_mul] at hneg
    simpa using (mul_neg_iff.1 hneg).resolve_right (fun h => absurd h.1 ht0.not_gt) |>.2
  have hcψ : ContinuousOn ψ (uIcc 1 ‖w‖) := fun t ht => by
    obtain ⟨d, -, hdt⟩ := hψ t ht
    exact hdt.continuousAt.continuousWithinAt
  have hanti : StrictAntiOn ψ (uIcc 1 ‖w‖) :=
    strictAntiOn_of_deriv_neg (convex_uIcc _ _) hcψ fun t ht => by
      obtain ⟨d, hd0, hdt⟩ := hψ t (interior_subset ht)
      rwa [hdt.deriv]
  have h1 : ψ 1 = 1 := by simp [ψ, hs e he]
  have hw' : ψ ‖w‖ = ‖h w‖ ^ 2 := by simp only [ψ]; rw [← hwe]
  constructor <;> intro hlt
  · have := hanti left_mem_uIcc right_mem_uIcc hlt
    rw [h1, hw'] at this
    exact (sq_lt_one_iff₀ (norm_nonneg _)).1 this
  · have := hanti right_mem_uIcc left_mem_uIcc hlt
    rw [h1, hw'] at this
    exact (one_lt_sq_iff₀ (norm_nonneg _)).1 this

/-- **Extending over discs.** -/
theorem exists_disc_extension {γ γ' : Circle → ℂ} (hγ : Continuous γ) (hγi : Injective γ)
    (hγ' : Continuous γ') (hγi' : Injective γ')
    (hc : ∀ p ∈ range γ, PlaneCurve.IsCurveAt (range γ) p)
    (hc' : ∀ p ∈ range γ', PlaneCurve.IsCurveAt (range γ') p)
    {F : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W) (hJW : range γ ⊆ W)
    (hF : ∀ z ∈ W, ContDiffAt ℝ ∞ F z ∧ Injective (fderiv ℝ F z))
    (hFi : InjOn F (range γ)) (hFJ : F '' range γ = range γ') {z₀ : ℂ} (hz₀ : z₀ ∈ range γ)
    (hout : ∃ᶠ z in 𝓝 z₀, z ∈ outside (range γ) ∧ F z ∈ outside (range γ')) :
    ∃ G : ℂ → ℂ, ContinuousOn G (cell (range γ)) ∧
      BijOn G (inside (range γ)) (inside (range γ')) ∧
      (∀ z ∈ inside (range γ), ContDiffAt ℝ ∞ G z ∧ Injective (fderiv ℝ G z)) ∧
      ∀ᶠ z in 𝓝ˢ (range γ), G z = F z := by
  set J := range γ
  set J' := range γ'
  obtain ⟨β, O, hβ, hO, hOb, hβi, hβd, hβs, hβin, hβc⟩ := PlaneCurve.exists_smoothDisc hγ hγi hc
  obtain ⟨β', O', hβ', hO', hOb', hβi', hβd', hβs', hβin', hβc'⟩ :=
    PlaneCurve.exists_smoothDisc hγ' hγi' hc'
  obtain ⟨e, hes, he, hei⟩ := exists_disc_chart hβ hO hβi hβd
  obtain ⟨e', hes', he', hei'⟩ := exists_disc_chart hβ' hO' hβi' hβd'
  have hsph : sphere (0 : ℂ) 1 ⊆ O := sphere_subset_closedBall.trans hOb
  have hsph' : sphere (0 : ℂ) 1 ⊆ O' := sphere_subset_closedBall.trans hOb'
  let hb : ℂ → ℂ := fun w => e'.symm (F (β w))
  let U₀ : Set ℂ := O ∩ β ⁻¹' W
  have hU₀ : IsOpen U₀ := hO.inter (hW.preimage hβ.continuous)
  have hFc : ContinuousOn (fun w => F (β w)) U₀ := fun w hw =>
    ((hF _ hw.2).1.continuousAt.comp hβ.continuous.continuousAt).continuousWithinAt
  let U : Set ℂ := U₀ ∩ (fun w => F (β w)) ⁻¹' e'.target
  have hU : IsOpen U := hFc.isOpen_inter_preimage hU₀ e'.open_target
  have hJ'mem : ∀ y ∈ J', ∃ x ∈ sphere (0 : ℂ) 1, β' x = y ∧ e'.symm y = x ∧ y ∈ e'.target := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hβs'.ge hy
    have hxs : x ∈ e'.source := hes' ▸ hsph' hx
    refine ⟨x, hx, rfl, ?_, ?_⟩ <;> rw [← he']
    exacts [e'.left_inv hxs, e'.map_source hxs]
  have hSU : sphere (0 : ℂ) 1 ⊆ U := fun w hw => by
    have hwJ : β w ∈ J := hβs.le (mem_image_of_mem β hw)
    obtain ⟨x, -, -, -, hxt⟩ := hJ'mem _ (hFJ ▸ mem_image_of_mem F hwJ)
    exact ⟨⟨hsph hw, hJW hwJ⟩, hxt⟩
  have hhs : ∀ w ∈ U, ContDiffAt ℝ ∞ hb w ∧ Injective (fderiv ℝ hb w) := fun w hw => by
    obtain ⟨⟨hwO, hwW⟩, hwt⟩ := hw
    obtain ⟨h1, h1'⟩ := hF _ hwW
    obtain ⟨h2, h2'⟩ := hei' _ hwt
    have h12 : ContDiffAt ℝ ∞ (fun w => F (β w)) w := h1.comp w hβ.contDiffAt
    refine ⟨h2.comp w h12, ?_⟩
    rw [fderiv_fun_comp w (h2.differentiableAt (by simp)) (h12.differentiableAt (by simp)),
      fderiv_fun_comp w (h1.differentiableAt (by simp)) (hβ.differentiable (by simp) _)]
    exact h2'.comp (h1'.comp (hβd w hwO))
  have hmaps : MapsTo hb (sphere (0 : ℂ) 1) (sphere 0 1) := fun w hw => by
    obtain ⟨x, hx, -, hxe, -⟩ :=
      hJ'mem _ (hFJ ▸ mem_image_of_mem F (hβs.le (mem_image_of_mem β hw)))
    exact (show hb w = x from hxe) ▸ hx
  have hnorm : ∀ w, ‖w‖ = 1 → ‖hb w‖ = 1 := fun w hw =>
    mem_sphere_zero_iff_norm.1 (hmaps (mem_sphere_zero_iff_norm.2 hw))
  have hbi : InjOn hb (sphere (0 : ℂ) 1) := fun a ha b hb' e₁ => by
    have ha' : β a ∈ J := hβs.le (mem_image_of_mem β ha)
    have hb'' : β b ∈ J := hβs.le (mem_image_of_mem β hb')
    obtain ⟨x, -, h1, h2, -⟩ := hJ'mem _ (hFJ ▸ mem_image_of_mem F ha')
    obtain ⟨y, -, h3, h4, -⟩ := hJ'mem _ (hFJ ▸ mem_image_of_mem F hb'')
    exact hβi (hsph ha) (hsph hb') (hFi ha' hb''
      (by rw [← h1, ← h3, ← h2, ← h4, show e'.symm (F (β a)) = e'.symm (F (β b)) from e₁]))
  -- the outside of the one is sent to the outside of the other
  have hrad : ∀ w, ‖w‖ = 1 → 0 < radial hb w := by
    have hne : ∀ w ∈ sphere (0 : ℂ) 1, radial hb w ≠ 0 := fun w hw =>
      radial_ne_zero (mem_sphere_zero_iff_norm.1 hw) ((hhs w (hSU hw)).1.differentiableAt (by simp))
        (hhs w (hSU hw)).2 hnorm
    have hcont : ContinuousOn (radial hb) (sphere (0 : ℂ) 1) := fun w hw =>
      (((((hhs w (hSU hw)).1.of_le (m := 1) (by simp)).norm_sq ℝ).continuousAt_fderiv
        one_ne_zero).clm_apply continuousAt_id).continuousWithinAt
    intro w hw
    by_contra! hle
    obtain ⟨ζ₀, hζ₀, hζz⟩ := hβs.ge hz₀
    have hζn : ‖ζ₀‖ = 1 := mem_sphere_zero_iff_norm.1 hζ₀
    have hconn : IsPreconnected (sphere (0 : ℂ) 1) :=
      (isConnected_sphere (by rw [rank_real_complex]; norm_num) _ zero_le_one).isPreconnected
    have hneg : radial hb ζ₀ < 0 := by
      by_contra! hge
      obtain ⟨x, hx, hx0⟩ := hconn.intermediate_value (mem_sphere_zero_iff_norm.2 hw) hζ₀ hcont
        (show (0 : ℝ) ∈ Icc _ _ from ⟨hle, hge⟩)
      exact hne x hx hx0
    have hζs : ζ₀ ∈ e.source := hes ▸ hsph hζ₀
    have hζt : z₀ ∈ e.target := by rw [← hζz, ← he]; exact e.map_source hζs
    have hζsymm : e.symm z₀ = ζ₀ := by rw [← hζz, ← he]; exact e.left_inv hζs
    obtain ⟨x, hx, -, -, hxt⟩ := hJ'mem _ (hFJ ▸ mem_image_of_mem F hz₀)
    have hev := (e.continuousAt_symm hζt).eventually (hζsymm.symm ▸ eventually_side hζn
      (eventually_of_mem (hU.mem_nhds (hSU hζ₀)) fun w hw => (hhs w hw).1.of_le (by simp))
      hnorm hneg)
    obtain ⟨z, ⟨hzo, hzo'⟩, hsd, hzt, hzt'⟩ := (hout.and_eventually
      (hev.and ((e.open_target.eventually_mem hζt).and
        ((hF z₀ (hJW hz₀)).1.continuousAt.eventually (e'.open_target.eventually_mem hxt))))).exists
    have hlt : ∀ {E : OpenPartialHomeomorph ℂ ℂ} {b : ℂ → ℂ} {K : Set ℂ} {y : ℂ}, ⇑E = b →
        b '' closedBall 0 1 = cell K → y ∈ E.target → y ∈ outside K → 1 < ‖E.symm y‖ :=
      fun {E b K y} hE hc hyE hyK => by
        by_contra! hle
        have hmem : y ∈ cell K := hc ▸ ⟨E.symm y, mem_closedBall_zero_iff.2 hle,
          hE ▸ E.right_inv hyE⟩
        exact hmem.elim (fun h => disjoint_left.1 (disjoint_inside_outside K) h hyK) hyK.1
    refine absurd (hsd.1 (hlt he hβc hzt hzo)) (not_lt.2 ?_)
    simp only [hb, ← he, e.right_inv hzt]
    exact (hlt he' hβc' hzt' hzo').le
  -- make the map of the circle positive
  have hdne : ∀ w ∈ sphere (0 : ℂ) 1, (fderiv ℝ hb w).det ≠ 0 := fun w hw h0 => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0)
    exact hv0 ((hhs w (hSU hw)).2 (hv.trans (map_zero (fderiv ℝ hb w)).symm))
  have hdc : ContinuousOn (fun w => (fderiv ℝ hb w).det) (sphere (0 : ℂ) 1) := fun w hw =>
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      (((hhs w (hSU hw)).1).continuousAt_fderiv (by simp))).continuousWithinAt
  obtain ⟨s, hs⟩ : ∃ s : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ w, ‖w‖ = 1 →
      0 < (fderiv ℝ hb (s w)).det * LinearMap.det (s.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := by
    have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have hconn : IsPreconnected (sphere (0 : ℂ) 1) :=
      (isConnected_sphere (by rw [rank_real_complex]; norm_num) _ zero_le_one).isPreconnected
    have hsame : ∀ w ∈ sphere (0 : ℂ) 1,
        0 < (fderiv ℝ hb 1).det * (fderiv ℝ hb w).det := fun w hw => by
      by_contra! hle
      obtain ⟨x, hx, hx0⟩ := hconn.intermediate_value hw h1 (continuousOn_const.mul hdc)
        (show (0 : ℝ) ∈ Icc _ _ from ⟨hle, mul_self_nonneg _⟩)
      exact mul_ne_zero (hdne 1 h1) (hdne x hx) hx0
    rcases lt_or_gt_of_ne (hdne 1 h1) with hneg | hpos
    · refine ⟨conjLIE, fun w hw => mul_pos_of_neg_of_neg
        (neg_of_mul_pos_right (hsame _ (by simp [hw])) hneg.le) ?_⟩
      show LinearMap.det conjAe.toLinearMap < 0
      simp
    · refine ⟨.refl ℝ ℂ, fun w hw => mul_pos
        (pos_of_mul_pos_right (hsame _ (by simp [hw])) hpos.le) ?_⟩
      simp
  let h' : ℂ → ℂ := fun w => hb (s w)
  obtain ⟨G₁, η, hη, hG₁, -, hG₁d, hG₁b⟩ := Canon.exists_diffeomorph_eqOn_circle
    (h := h') (U := s ⁻¹' U) (hU.preimage s.continuous) (fun w hw => hSU (by simpa using hw))
    (fun w hw => ((hhs _ hw).1.comp w s.toContinuousLinearEquiv.contDiff.contDiffAt).contDiffWithinAt)
    (fun w hw => hmaps (by simpa using hw))
    (fun a ha b hb' e₁ => s.injective (hbi (by simpa using ha) (by simpa using hb') e₁))
    (fun w hw => by
      show 0 < (fderiv ℝ (hb ∘ s.toContinuousLinearEquiv) w).det
      rw [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.det,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      exact hs w hw)
    (fun w hw => by
      have hsw : ‖s w‖ = 1 := by rw [s.norm_map, hw]
      have hd : HasDerivAt (fun t : ℝ => ‖hb (t • s w)‖ ^ 2) (radial hb (s w)) 1 := by
        have h1 := ((((hhs _ (hSU (mem_sphere_zero_iff_norm.2 hsw))).1.of_le (m := 1)
          (by simp)).norm_sq ℝ).differentiableAt one_ne_zero).hasFDerivAt
        have h2 := ((one_smul ℝ (s w)).symm ▸ h1 : HasFDerivAt _ _ ((1 : ℝ) • s w)).comp_hasDerivAt
          (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const (s w))
        refine h2.congr_deriv ?_
        simp [radial]
      have h3 := (hd.tendsto_slope.mono_left (nhdsWithin_mono _ fun t (ht : t < 1) => ne_of_lt ht)
        ).eventually (lt_mem_nhds (hrad _ hsw))
      filter_upwards [h3, self_mem_nhdsWithin] with t ht ht1
      rw [slope_def_field, one_smul, hnorm _ hsw, one_pow] at ht
      show ‖hb (s (t • w))‖ ≤ 1
      rw [map_smul]
      have : ‖hb (t • s w)‖ ^ 2 < 1 := by
        have ht2 : t < 1 := ht1
        rcases div_pos_iff.1 ht with h4 | h4 <;> [linarith [h4.2]; linarith [h4.1]]
      exact ((sq_lt_one_iff₀ (norm_nonneg _)).1 this).le)
  let G₀ : ℂ → ℂ := fun w => G₁ (s.symm w)
  have hG₀ : ∀ w, |‖w‖ - 1| < η → G₀ w = hb w := fun w hw => by
    simp only [G₀]
    rw [hG₁ _ (by simpa using hw)]
    simp [h']
  have hsball : ∀ S : Set ℂ, G₀ '' S = G₁ '' (s.symm '' S) := fun S => by rw [image_image]
  have hG₀b : G₀ '' ball 0 1 = ball 0 1 := by
    rw [hsball, s.symm.image_ball, map_zero, hG₁b]
  have hcell : cell J ⊆ e.target := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hβc.ge hz
    rw [← he]; exact e.map_source (hes ▸ hOb hx)
  have hin : ∀ z ∈ inside J, e.symm z ∈ ball (0 : ℂ) 1 ∧ z ∈ e.target := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hβin.ge hz
    have hxs : x ∈ e.source := hes ▸ hOb (ball_subset_closedBall hx)
    rw [← he, e.left_inv hxs]
    exact ⟨hx, e.map_source hxs⟩
  refine ⟨fun z => β' (G₀ (e.symm z)), ?_, ⟨?_, ?_, ?_⟩, fun z hz => ?_, ?_⟩
  · exact hβ'.continuous.comp_continuousOn ((G₁.continuous.comp
      s.symm.continuous).comp_continuousOn (e.continuousOn_symm.mono hcell))
  · intro z hz
    exact hβin' ▸ mem_image_of_mem β' (hG₀b ▸ mem_image_of_mem G₀ (hin z hz).1)
  · intro a ha b hb' e₁
    have hmem : ∀ c ∈ inside J, G₀ (e.symm c) ∈ O' := fun c hc =>
      hOb' (ball_subset_closedBall (hG₀b ▸ mem_image_of_mem G₀ (hin c hc).1))
    exact e.symm.injOn (hin a ha).2 (hin b hb').2 (s.symm.injective (G₁.injective
      (hβi' (hmem a ha) (hmem b hb') e₁)))
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hβin'.ge hy
    obtain ⟨w, hw, rfl⟩ := hG₀b.ge hx
    refine ⟨β w, hβin ▸ mem_image_of_mem β hw, ?_⟩
    simp only [← he, e.left_inv (hes ▸ hOb (ball_subset_closedBall hw))]
  · obtain ⟨hzb, hzt⟩ := hin z hz
    obtain ⟨h1, h1'⟩ := hei z hzt
    have h2 : ContDiff ℝ ∞ G₀ :=
      (contMDiff_iff_contDiff.1 G₁.contMDiff).comp s.symm.toContinuousLinearEquiv.contDiff
    have h12 : ContDiffAt ℝ ∞ (fun y => G₀ (e.symm y)) z := h2.contDiffAt.comp z h1
    refine ⟨hβ'.contDiffAt.comp z h12, ?_⟩
    rw [fderiv_fun_comp z (hβ'.differentiable (by simp) _) (h12.differentiableAt (by simp)),
      fderiv_fun_comp z (h2.differentiable (by simp) _) (h1.differentiableAt (by simp))]
    have hG₁i : ∀ w, Injective (fderiv ℝ G₁ w) := fun w => LinearMap.ker_eq_bot.1
      (by_contra fun hk => (hG₁d w).ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hk))
    rw [show G₀ = G₁ ∘ s.symm.toContinuousLinearEquiv from rfl,
      ContinuousLinearEquiv.comp_right_fderiv]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe]
    exact (hβd' _ (hOb' (ball_subset_closedBall (hG₀b ▸ mem_image_of_mem G₀ hzb)))).comp
      (((hG₁i _).comp s.symm.toContinuousLinearEquiv.injective).comp h1')
  · refine eventually_nhdsSet_iff_forall.2 fun p hp => ?_
    obtain ⟨x, hx, rfl⟩ := hβs.ge hp
    have hxs : x ∈ e.source := hes ▸ hsph hx
    have hpt : β x ∈ e.target := by rw [← he]; exact e.map_source hxs
    have hex : e.symm (β x) = x := by rw [← he]; exact e.left_inv hxs
    have hN : U ∩ {w : ℂ | |‖w‖ - 1| < η} ∈ 𝓝 x :=
      inter_mem (hU.mem_nhds (hSU hx)) ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
        (by simp [mem_sphere_zero_iff_norm.1 hx, hη]))
    filter_upwards [e.open_target.mem_nhds hpt,
      (e.continuousAt_symm hpt).preimage_mem_nhds (hex.symm ▸ hN)] with z hzt hzU
    have hz : β (e.symm z) = z := by rw [← he]; exact e.right_inv hzt
    rw [hG₀ _ hzU.2]
    show β' (e'.symm (F (β (e.symm z)))) = _
    rw [hz, ← he', e'.right_inv]
    have := hzU.1.2
    simpa [hz] using this

end FloerTheory.BorderedUniqueness.Baer

end
