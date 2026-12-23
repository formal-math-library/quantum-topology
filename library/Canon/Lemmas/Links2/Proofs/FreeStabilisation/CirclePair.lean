import Canon.Lemmas.FloerAnalysis.BP.FingerPlaneArcs
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.InversionDomain
import Canon.Lemmas.Links2.Proofs.FreeStabilisation.AxisCrossings
import Canon.Lemmas.Manifold.MovePoints
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.PoleLoop

/-!
# Two plane circles that cross in two points

Two smooth loops in the plane that cross in exactly two points are carried by one diffeomorphism of
the plane to the round circles of radius one about `± 1 / 2`.  One of the loops becomes a round
circle by the theorem of Schoenflies, and an inversion about one of its points outside the other
loop takes it to the real axis.  There the other loop crosses the axis twice, and it is made round
without moving the centre of the inversion.

## Main results

* `Published2.Links.FreeStabilisation.exists_diffeomorph_circles`: the diffeomorphism.
-/

noncomputable section

open Canon.PlaneCurves Complex Filter Function Metric Set
open PlaneCurve (inversion)
open scoped ComplexConjugate ContDiff Manifold Real Topology

namespace Published2.Links.FreeStabilisation

/-- A diffeomorphism of the plane that fixes the centre of an inversion and is the identity off a
compact set stays a diffeomorphism when it is conjugated by the inversion. -/
theorem exists_diffeomorph_inversion {z₀ : ℂ} {H : ℂ ≃ₘ[ℝ] ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hH : ∀ z ∉ K, H z = z) (h0 : H z₀ = z₀) :
    ∃ G : ℂ ≃ₘ[ℝ] ℂ, ∀ z, G z = inversion z₀ (H (inversion z₀ z)) := by
  have hinv := PlaneCurve.inversion_involutive z₀
  have key {H : ℂ ≃ₘ[ℝ] ℂ} (hH : ∀ z ∉ K, H z = z) (h0 : H z₀ = z₀) :
      ContDiff ℝ ∞ fun z => inversion z₀ (H (inversion z₀ z)) := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z = z₀
    · obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 z₀
      refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds z (inv_pos.2 hR)] with y hy
      by_cases hy0 : y = z₀
      · rw [hy0, PlaneCurve.inversion_self, h0, PlaneCurve.inversion_self, id]
      · rw [hH, hinv, id]
        refine fun h => (mem_closedBall.1 (hKR h)).not_gt ?_
        rw [dist_eq_norm, PlaneCurve.norm_inversion_sub]
        rw [hz, mem_ball, dist_eq_norm] at hy
        exact (lt_inv_comm₀ (norm_pos_iff.2 (sub_ne_zero.2 hy0)) hR).1 hy
    · have h1 : inversion z₀ z ≠ z₀ := PlaneCurve.inversion_ne hz
      have h2 : H (inversion z₀ z) ≠ z₀ := fun h => h1 (H.injective (h.trans h0.symm))
      have hc {y : ℂ} (hy : y ≠ z₀) : ContDiffAt ℝ ∞ (inversion z₀) y :=
        (PlaneCurve.contDiffOn_inversion z₀).contDiffAt (isOpen_compl_singleton.mem_nhds hy)
      have h3 : ContDiffAt ℝ ∞ (H ∘ inversion z₀) z :=
        H.contMDiff.contDiff.contDiffAt.comp z (hc hz)
      exact ContDiffAt.comp (g := inversion z₀) z (hc h2) h3
  refine ⟨⟨⟨fun z => inversion z₀ (H (inversion z₀ z)),
    fun z => inversion z₀ (H.symm (inversion z₀ z)), fun z => ?_, fun z => ?_⟩,
    (key hH h0).contMDiff, (key (H := H.symm) (fun z hz => ?_) ?_).contMDiff⟩, fun _ => rfl⟩
  · beta_reduce
    rw [hinv, H.symm_apply_apply, hinv]
  · beta_reduce
    rw [hinv, H.apply_symm_apply, hinv]
  · rw [← hH z hz, H.symm_apply_apply, hH z hz]
  · rw [← h0, H.symm_apply_apply, h0]

/-- The lower half of an annulus is connected. -/
theorem isPreconnected_lowerAnnulus {r R : ℝ} (hr : 0 < r) :
    IsPreconnected {z : ℂ | z.im < 0 ∧ ‖z‖ ∈ Ioo r R} := by
  have h : {z : ℂ | z.im < 0 ∧ ‖z‖ ∈ Ioo r R} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)) '' (Ioo r R ×ˢ Ioo (-Real.pi) 0) := by
    ext z
    refine ⟨fun hz => ⟨(‖z‖, z.arg), ⟨hz.2, neg_pi_lt_arg z, arg_neg_iff.2 hz.1⟩,
      norm_mul_exp_arg_mul_I z⟩, ?_⟩
    rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    have hs0 : 0 < s := hr.trans hs.1
    refine ⟨?_, ?_⟩
    · rw [im_ofReal_mul, exp_ofReal_mul_I_im]
      exact mul_neg_of_pos_of_neg hs0 (Real.sin_neg_of_neg_of_neg_pi_lt ht.2 ht.1)
    · rwa [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hs0, norm_exp_ofReal_mul_I, mul_one]
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (by fun_prop)

/-- A diffeomorphism carries the closed disc of a curve to that of the image. -/
theorem image_cell (H : ℂ ≃ₘ[ℝ] ℂ) (J : Set ℂ) : H '' Jordan.cell J = Jordan.cell (H '' J) := by
  have h := Jordan.inside_image H.toHomeomorph J
  rw [Jordan.cell, Jordan.cell, image_union]
  exact congrArg (· ∪ _) h.symm

/-- The closed disc of a round circle. -/
theorem cell_sphere {r : ℝ} (hr : 0 < r) : Jordan.cell (sphere (0 : ℂ) r) = closedBall 0 r := by
  rw [Jordan.cell, Jordan.inside_sphere hr, ball_union_sphere]

/-- The diffeomorphism that makes a loop crossing the axis twice round can be taken to fix a point
below the axis and outside the loop. -/
theorem CrossesTwice.exists_diffeomorph_fix {c : ℝ → ℂ} {θ : ℝ} (h : CrossesTwice c θ)
    (hI : -I ∉ Jordan.cell (range c)) :
    ∃ H : ℂ ≃ₘ[ℝ] ℂ, (∃ K, IsCompact K ∧ ∀ z ∉ K, H z = z) ∧ H (-I) = -I ∧
      (∀ z, SignType.sign (H z).im = SignType.sign z.im) ∧ H '' range c = sphere 0 (1 / 2) := by
  obtain ⟨H, ⟨K, hK, hH⟩, hs, hc⟩ := h.exists_diffeomorph
  have hI' : H (-I) ∉ closedBall 0 (1 / 2) := by
    rw [← cell_sphere (by norm_num), ← hc, ← image_cell]
    exact fun ⟨z, hz, e⟩ => hI (H.injective e ▸ hz)
  have him : (H (-I)).im < 0 := by
    have h := hs (-I)
    rw [neg_im, I_im, sign_neg neg_one_lt_zero, sign_eq_neg_one_iff] at h
    exact h
  set W : Set ℂ := {z | z.im < 0 ∧ ‖z‖ ∈ Ioo (1 / 2 : ℝ) (max ‖H (-I)‖ 1 + 1)}
  have hW : IsOpen W := (isOpen_lt continuous_im continuous_const).inter
    (isOpen_Ioo.preimage continuous_norm)
  obtain ⟨Φ, hΦ, hΦW, -, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓘(ℝ, ℂ)) hW (isPreconnected_lowerAnnulus (by norm_num))
    (fun x _ => BoundarylessManifold.isInteriorPoint) (a := H (-I)) (b := -I)
    ⟨him, by simpa using hI', (le_max_left _ _).trans_lt (lt_add_one _)⟩
    ⟨by simp, by simp; norm_num, by simp⟩
  have hΦm {z : ℂ} (hz : z ∈ W) : Φ z ∈ W := by
    by_contra h
    have e : Φ z = z := Φ.injective (hΦW _ h)
    exact h (e.symm ▸ hz)
  refine ⟨H.trans Φ, ⟨K ∪ closedBall 0 (max ‖H (-I)‖ 1 + 1), hK.union (isCompact_closedBall _ _),
    fun z hz => ?_⟩, hΦ, fun z => ?_, ?_⟩
  · rw [mem_union, not_or] at hz
    change Φ (H z) = z
    rw [hH z hz.1, hΦW z fun h => hz.2 (mem_closedBall_zero_iff.2 h.2.2.le)]
  · refine Eq.trans ?_ (hs z)
    change SignType.sign (Φ (H z)).im = _
    by_cases hz : H z ∈ W
    · rw [sign_neg (hΦm hz).1, sign_neg hz.1]
    · rw [hΦW _ hz]
  · change (Φ ∘ H) '' range c = _
    rw [image_comp, hc]
    refine (image_congr fun z hz => hΦW z fun h => ?_).trans (image_id' _)
    exact h.2.1.ne' (mem_sphere_zero_iff_norm.1 hz)

/-- A function that is constant along one of two crossing curves has a nonzero derivative along the
other one. -/
theorem deriv_comp_ne_zero {α β : ℝ → ℂ} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) {s t : ℝ}
    (hst : α s = β t) (htr : (conj (deriv α s) * deriv β t).im ≠ 0) {f : ℂ → ℝ}
    (hf : DifferentiableAt ℝ f (β t)) (hf0 : fderiv ℝ f (β t) ≠ 0)
    (hfα : ∀ᶠ τ in 𝓝 s, f (α τ) = f (α s)) : deriv (fun τ => f (β τ)) t ≠ 0 := by
  have hα' := (hα.differentiable (by simp) s).hasDerivAt
  have hβ' := (hβ.differentiable (by simp) t).hasDerivAt
  have h1 : fderiv ℝ f (β t) (deriv α s) = 0 := by
    have h := (hst ▸ hf).hasFDerivAt.comp_hasDerivAt s hα'
    rw [hst] at h
    exact h.unique ((hasDerivAt_const s (f (α s))).congr_of_eventuallyEq hfα)
  rw [show deriv (fun τ => f (β τ)) t = fderiv ℝ f (β t) (deriv β t) from
    (hf.hasFDerivAt.comp_hasDerivAt t hβ').deriv]
  refine fun h2 => hf0 (ContinuousLinearMap.ext fun z => ?_)
  set a := deriv α s
  set b := deriv β t
  have hz : z = ((conj z * b).im / (conj a * b).im) • a +
      ((conj a * z).im / (conj a * b).im) • b := by
    have hD : a.re * b.im - a.im * b.re ≠ 0 := by
      refine fun h => htr ?_
      simp only [mul_im, conj_re, conj_im]
      linarith
    have hD' : (conj a * b).im = a.re * b.im - a.im * b.re := by
      simp only [mul_im, conj_re, conj_im]
      ring
    rw [hD']
    apply Complex.ext <;>
    · simp only [add_re, add_im, smul_re, smul_im, smul_eq_mul, mul_im, conj_re, conj_im]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD]
      ring
  rw [hz, map_add, map_smul, map_smul, h1, h2]
  simp

/-- A loop that crosses another one leaves its closed disc. -/
theorem exists_notMem_cell {α β : ℝ → ℂ} (hα : IsLoop α) (hβ : IsLoop β) {s t : ℝ}
    (hst : α s = β t) (htr : (conj (deriv α s) * deriv β t).im ≠ 0) :
    ∃ σ, α σ ∉ Jordan.cell (range β) := by
  obtain ⟨T, -, hT⟩ := hβ.exists_motion_image_sphere
  set G : ℂ ≃ₘ[ℝ] ℂ := ⟨⟨T.toFun 1, T.invFun 1, T.left_inv 1, T.right_inv 1⟩,
    T.contMDiff_toFun_apply 1, T.contMDiff_invFun_apply 1⟩
  have hG : G '' sphere 0 1 = range β := hT
  have hcell : Jordan.cell (range β) = G '' closedBall 0 1 := by
    rw [← cell_sphere one_pos, image_cell, hG]
  by_contra! h
  have hle (σ) : ‖G.symm (α σ)‖ ≤ 1 := by
    obtain ⟨z, hz, e⟩ := hcell.le (h σ)
    rw [← e, G.symm_apply_apply]
    exact mem_closedBall_zero_iff.1 hz
  have hβ1 (τ) : ‖G.symm (β τ)‖ = 1 := by
    obtain ⟨z, hz, e⟩ := hG.ge (mem_range_self τ)
    rw [← e, G.symm_apply_apply]
    exact mem_sphere_zero_iff_norm.1 hz
  have hd : HasFDerivAt (fun z => ‖G.symm z‖ ^ 2)
      ((2 • innerSL ℝ (G.symm (α s))).comp (fderiv ℝ G.symm (α s))) (α s) :=
    (hasStrictFDerivAt_norm_sq _).hasFDerivAt.comp (α s)
      (G.symm.contMDiff.contDiff.differentiable (by simp) _).hasFDerivAt
  refine deriv_comp_ne_zero (f := fun z => ‖G.symm z‖ ^ 2) hβ.contDiff hα.contDiff hst.symm ?_
    hd.differentiableAt ?_ (Eventually.of_forall fun τ => by simp only [hβ1]) ?_
  · rw [← neg_ne_zero, ← conj_im, map_mul, conj_conj, mul_comm]
    exact htr
  · rw [hd.fderiv]
    intro h0
    obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective (f := (fderiv ℝ G.symm (α s)).toLinearMap)
      (injective_fderiv G.symm (α s)) (G.symm (α s))
    have h1 := DFunLike.congr_fun h0 v
    rw [ContinuousLinearMap.comp_apply, show fderiv ℝ G.symm (α s) v = _ from hv] at h1
    simp [hst, hβ1] at h1
  · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun τ => ?_)
    change ‖G.symm (α τ)‖ ^ 2 ≤ ‖G.symm (α s)‖ ^ 2
    rw [hst, hβ1]
    exact pow_le_pow_left₀ (norm_nonneg _) (hle τ) 2

/-- The inversion about `-i` takes to the real axis the circle with diameter from `-i` to `0`. -/
theorem inversion_im_eq_zero {z : ℂ} (hz : z ≠ -I) :
    (inversion (-I) z).im = 0 ↔ ‖z + I / 2‖ = 1 / 2 := by
  have h0 : normSq (z + I) ≠ 0 := normSq_eq_zero.not.2 fun h => hz (eq_neg_of_add_eq_zero_left h)
  have h1 : (inversion (-I) z).im = (z.im + 1 - normSq (z + I)) / normSq (z + I) := by
    rw [inversion, sub_neg_eq_add, one_div, add_im, inv_im, normSq_conj, conj_im, neg_neg, add_im,
      I_im, neg_im, I_im, sub_div, div_self h0]
    ring
  have h2 : z.im + 1 - normSq (z + I) = (1 / 2) ^ 2 - ‖z + I / 2‖ ^ 2 := by
    rw [← normSq_eq_norm_sq]
    simp [normSq_apply]
    ring
  rw [h1, div_eq_zero_iff, or_iff_left h0, h2, sub_eq_zero, eq_comm,
    sq_eq_sq₀ (norm_nonneg _) (by norm_num)]

/-- The inversion has injective differentials off its centre. -/
theorem injective_fderiv_inversion {z₀ z : ℂ} (hz : z ≠ z₀) :
    Injective (fderiv ℝ (inversion z₀) z) := by
  have hc {y : ℂ} (hy : y ≠ z₀) : HasFDerivAt (inversion z₀) (fderiv ℝ (inversion z₀) y) y :=
    (((PlaneCurve.contDiffOn_inversion z₀).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have h := ((hc (PlaneCurve.inversion_ne hz)).comp z (hc hz)).unique
    ((hasFDerivAt_id z).congr_of_eventuallyEq
      (Eventually.of_forall (PlaneCurve.inversion_involutive z₀)))
  exact fun x y e => (DFunLike.congr_fun h x).symm.trans
    ((congrArg (fderiv ℝ (inversion z₀) (inversion z₀ z)) e).trans (DFunLike.congr_fun h y))

/-- A loop has the points of a Jordan curve. -/
theorem isJordanCurve_range {c : ℝ → ℂ} (hc : IsLoop c) : Jordan.IsJordanCurve (range c) := by
  obtain ⟨T, -, hT⟩ := hc.exists_motion_image_sphere
  refine ⟨fun u => T.toFun 1 u, (T.contMDiff_toFun_apply 1).continuous.comp continuous_subtype_val,
    (LeftInverse.injective (T.left_inv 1)).comp Subtype.val_injective, ?_⟩
  rw [← hT]
  refine (range_subset_iff.2 fun u => mem_image_of_mem _ (by
    simp [Circle.norm_coe u])).antisymm ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨⟨z, hz⟩, rfl⟩

/-- **Normal position of two circles.**  Two loops that cross in exactly two points are carried to
two fixed curves by a diffeomorphism of the plane. -/
theorem exists_diffeomorph_standard {α β : ℝ → ℂ} (hα : IsLoop α) (hβ : IsLoop β)
    (htr : ∀ s t, α s = β t → (conj (deriv α s) * deriv β t).im ≠ 0)
    (hcard : (range α ∩ range β).ncard = 2) :
    ∃ G : ℂ ≃ₘ[ℝ] ℂ, G '' range α = sphere (-I / 2) (1 / 2) ∧
      G '' range β = inversion (-I) '' sphere 0 (1 / 2) := by
  have hinv := PlaneCurve.inversion_involutive (-I)
  obtain ⟨p, q, hpq, hpq'⟩ := ncard_eq_two.1 hcard
  obtain ⟨⟨s₀, hs₀⟩, a, ha⟩ := hpq'.ge (mem_insert p _)
  obtain ⟨⟨s₁, hs₁⟩, b₀, hb₀⟩ := hpq'.ge (mem_insert_of_mem p rfl)
  obtain ⟨σ, hσ⟩ := exists_notMem_cell hα hβ (hs₀.trans ha.symm) (htr _ _ (hs₀.trans ha.symm))
  -- the first loop becomes the circle through the centre of the inversion
  obtain ⟨T, -, hT⟩ := hα.exists_motion_image_sphere
  obtain ⟨s, hs, hsσ⟩ := hT.ge (mem_range_self σ)
  have hs1 : ‖s‖ = 1 := mem_sphere_zero_iff_norm.1 hs
  have hs0 : s ≠ 0 := norm_ne_zero_iff.1 (by rw [hs1]; exact one_ne_zero)
  set u : ℂ := -I / (2 * s)
  have hu : ‖u‖ = 1 / 2 := by simp [u, hs1]
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; norm_num)
  set F : ℂ ≃ₘ[ℝ] ℂ := ⟨⟨fun z => u * T.invFun 1 z - I / 2, fun z => T.toFun 1 ((z + I / 2) / u),
    fun z => by simp [hu0, T.right_inv], fun z => by simp [T.left_inv, mul_div_cancel₀ _ hu0]⟩,
    ((contDiff_const.mul (T.contMDiff_invFun_apply 1).contDiff).sub contDiff_const).contMDiff,
    ((T.contMDiff_toFun_apply 1).contDiff.comp
      ((contDiff_id.add contDiff_const).div_const u)).contMDiff⟩
  have hF (z : ℂ) : F z = u * T.invFun 1 z - I / 2 := rfl
  have hFσ : F (α σ) = -I := by
    have hus : u * s = -I / 2 := by
      simp only [u]
      field_simp
    rw [hF, ← hsσ, T.left_inv, hus]
    ring
  have hFα (z : ℂ) : ‖F z + I / 2‖ = 1 / 2 ↔ z ∈ range α := by
    rw [hF, sub_add_cancel, norm_mul, hu, mul_eq_left₀ (by norm_num), ← mem_sphere_zero_iff_norm,
      ← hT]
    exact ⟨fun h => ⟨_, h, T.right_inv 1 z⟩, by rintro ⟨y, hy, rfl⟩; rwa [T.left_inv]⟩
  have hne (t : ℝ) : F (β t) ≠ -I := fun h => hσ <| by
    rw [← F.injective (h.trans hFσ.symm)]
    exact Jordan.subset_cell _ ⟨t, rfl⟩
  have hβ₁ : IsLoop (F ∘ β) :=
    hβ.comp_immersion F.contMDiff.contDiff F.injective (injective_fderiv F)
  -- the inversion makes it the real axis
  have hcd {z : ℂ} (hz : z ≠ -I) : ContDiffAt ℝ ∞ (inversion (-I)) z :=
    (PlaneCurve.contDiffOn_inversion _).contDiffAt (isOpen_compl_singleton.mem_nhds hz)
  set c : ℝ → ℂ := fun t => inversion (-I) (F (β t))
  have hc : IsLoop c := by
    refine ⟨contDiff_iff_contDiffAt.2 fun t => ContDiffAt.comp (g := inversion (-I)) t (hcd (hne t))
      hβ₁.contDiff.contDiffAt, fun t => congrArg (inversion (-I)) (hβ₁.periodic t),
      fun s t h => hβ₁.inj s t (hinv.injective h), fun t h => ?_⟩
    have h1 := (((hcd (hne t)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hβ₁.contDiff.differentiable (by simp) t).hasDerivAt)).deriv
    exact hβ₁.deriv_ne t
      (injective_fderiv_inversion (hne t) (h1.symm.trans (h.trans (map_zero _).symm)))
  have him (t : ℝ) : (c t).im = 0 ↔ β t ∈ range α := (inversion_im_eq_zero (hne t)).trans (hFα _)
  have hd {t : ℝ} (ht : β t ∈ range α) : (deriv c t).im ≠ 0 := by
    obtain ⟨r, hr⟩ := ht
    rw [deriv_im hc.contDiff]
    have h1 := ((hcd (hne t)).differentiableAt (by simp)).hasFDerivAt.comp (β t)
      (F.contMDiff.contDiff.differentiable (by simp) (β t)).hasFDerivAt
    have h2 : HasFDerivAt (fun z => (inversion (-I) (F z)).im) _ (β t) :=
      imCLM.hasFDerivAt.comp (β t) h1
    refine deriv_comp_ne_zero hα.contDiff hβ.contDiff hr (htr _ _ hr) h2.differentiableAt ?_ ?_
    · rw [h2.fderiv]
      intro h0
      obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective
        (f := ((fderiv ℝ (inversion (-I)) (F (β t))).comp (fderiv ℝ F (β t))).toLinearMap)
        ((injective_fderiv_inversion (hne t)).comp (injective_fderiv F _)) I
      have h3 := (congrArg Complex.im hv).symm.trans (DFunLike.congr_fun h0 v)
      exact one_ne_zero h3
    · have hα0 (τ : ℝ) (h : F (α τ) ≠ -I) : (inversion (-I) (F (α τ))).im = 0 :=
        (inversion_im_eq_zero h).2 ((hFα _).2 ⟨τ, rfl⟩)
      have hr' : F (α r) ≠ -I := hr ▸ hne t
      filter_upwards [(F.continuous.comp hα.contDiff.continuous).continuousAt.eventually_ne hr']
        with τ hτ
      rw [hα0 τ hτ, hα0 r hr']
  -- the two crossings
  obtain ⟨b, hb, hb'⟩ := hβ.periodic.exists_mem_Ico one_pos b₀ a
  rw [hb₀] at hb'
  have hba : a < b := hb.1.lt_of_ne fun h => hpq (by rw [← ha, h, ← hb'])
  have hpa : β a ∈ range α := ⟨s₀, hs₀.trans ha.symm⟩
  have hpb : β b ∈ range α := ⟨s₁, hs₁.trans hb'⟩
  obtain ⟨r, θ, hcr⟩ := exists_crossesTwice hc hba hb.2 ((him a).2 hpa) ((him b).2 hpb) (hd hpa)
    (hd hpb) fun t ht h => by
      have hm {m : ℤ} (h1 : (-1 : ℝ) < m) (h2 : (m : ℝ) < 1) : m = 0 := by
        have h3 : -1 < m := by exact_mod_cast h1
        have h4 : m < 1 := by exact_mod_cast h2
        omega
      have hb2 := hb.2
      rcases hpq'.le ⟨(him t).1 h, t, rfl⟩ with h | h
      · obtain ⟨m, rfl⟩ := hβ.inj a t (ha.trans h.symm)
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [hm (m := m) (by linarith) (by linarith)] at h1
        · simp [hm (m := m) (by linarith) (by linarith)] at h1
          linarith
      · obtain ⟨m, rfl⟩ := hβ.inj b t (hb'.symm.trans h.symm)
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [hm (m := m) (by linarith) (by linarith)] at h2
        · simp [hm (m := m) (by linarith) (by linarith)] at h1
  have hrange : range (fun t => c (r + t)) = range c :=
    (Equiv.addLeft r).surjective.range_comp c
  have hcι : range c = inversion (-I) '' (F '' range β) := by
    rw [← range_comp, ← range_comp]
    rfl
  obtain ⟨H, ⟨K, hK, hH⟩, hHI, hHs, hHc⟩ := hcr.exists_diffeomorph_fix (by
    rw [hrange]
    rintro (h | ⟨t, ht⟩)
    · obtain ⟨γ, hγ, hγi, hγr⟩ := isJordanCurve_range hc
      have h1 := PlaneCurve.inside_inversion hγ hγi (hγr ▸ h)
      rw [hγr, hcι, image_image] at h1
      simp only [hinv _, image_id'] at h1
      have h2 : -I ∈ Jordan.cell (F '' range β) := Or.inl (h1.ge (mem_insert _ _))
      rw [← image_cell, ← hFσ] at h2
      exact hσ (F.injective.mem_set_image.1 h2)
    · exact hne t ((hinv (F (β t))).symm.trans
        ((congrArg (inversion (-I)) ht).trans (PlaneCurve.inversion_self _))))
  obtain ⟨G, hG⟩ := exists_diffeomorph_inversion hK hH hHI
  have hGI : G (-I) = -I := by rw [hG, PlaneCurve.inversion_self, hHI, PlaneCurve.inversion_self]
  have hGA (z : ℂ) : ‖G z + I / 2‖ = 1 / 2 ↔ ‖z + I / 2‖ = 1 / 2 := by
    by_cases hz : z = -I
    · rw [hz, hGI]
    · have hz' : G z ≠ -I := fun h => hz (G.injective (h.trans hGI.symm))
      rw [← inversion_im_eq_zero hz, ← inversion_im_eq_zero hz', hG, hinv, ← sign_eq_zero_iff, hHs,
        sign_eq_zero_iff]
  refine ⟨F.trans G, ?_, ?_⟩
  · ext z
    obtain ⟨y, rfl⟩ := (F.trans G).surjective z
    refine (F.trans G).injective.mem_set_image.trans ?_
    rw [mem_sphere, dist_eq_norm, neg_div, sub_neg_eq_add]
    exact (hFα y).symm.trans (hGA (F y)).symm
  · rw [← hHc, hrange, hcι]
    simp only [image_image]
    exact image_congr fun y _ => hG (F y)

/-- **Two circles that cross in two points.**  Two loops that cross in exactly two points are the
images of the round circles about `± 1 / 2` under a diffeomorphism of the plane. -/
theorem exists_diffeomorph_circles {α β : ℝ → ℂ} (hα : IsLoop α) (hβ : IsLoop β)
    (htr : ∀ s t, α s = β t → (conj (deriv α s) * deriv β t).im ≠ 0)
    (hcard : (range α ∩ range β).ncard = 2) :
    ∃ G : ℂ ≃ₘ[ℝ] ℂ, G '' sphere (-(1 / 2)) 1 = range α ∧ G '' sphere (1 / 2) 1 = range β := by
  set σ : ℂ → ℝ → ℂ := fun c t => c + 1 * circleMap 0 1 (2 * π * t)
  have hσ (c : ℂ) : IsLoop (σ c) := isLoop_circle.add_mul c one_ne_zero
  have hσc (c : ℂ) (t : ℝ) : σ c t = circleMap c 1 (2 * π * t) := by simp [σ, circleMap]
  have hr (c : ℂ) : range (σ c) = sphere c 1 := by
    have h : Surjective fun t : ℝ => 2 * π * t := fun x => ⟨x / (2 * π), by field_simp⟩
    rw [funext (hσc c)]
    exact (h.range_comp (circleMap c 1)).trans (by rw [range_circleMap, abs_one])
  have hd (c : ℂ) (t : ℝ) : deriv (σ c) t = (2 * π : ℝ) * I * (σ c t - c) := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have h2 := ((hasDerivAt_circleMap c 1 (2 * π * t)).scomp t h1).deriv
    rw [funext (hσc c), show deriv (fun t => circleMap c 1 (2 * π * t)) t = _ from h2, real_smul,
      circleMap_sub_center]
    ring
  obtain ⟨G, hG, hG'⟩ := exists_diffeomorph_standard hα hβ htr hcard
  obtain ⟨S, hS, hS'⟩ := exists_diffeomorph_standard (hσ (-(1 / 2))) (hσ (1 / 2))
    (fun s t h => by
      have h1 : ‖σ (1 / 2) t - -(1 / 2)‖ = 1 := by
        rw [← h, ← dist_eq_norm]
        exact (hr _).le ⟨s, rfl⟩
      have h2 : ‖σ (1 / 2) t - 1 / 2‖ = 1 := by
        rw [← dist_eq_norm]
        exact (hr _).le ⟨t, rfl⟩
      rw [hd, hd, h]
      set x := σ (1 / 2) t
      have h3 : (conj ((2 * π : ℝ) * I * (x - -(1 / 2))) * ((2 * π : ℝ) * I * (x - 1 / 2))).im =
          (2 * π) ^ 2 * x.im := by
        simp
        ring
      rw [h3]
      refine mul_ne_zero (by positivity) fun h0 => ?_
      rw [← one_pow 2, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), ← normSq_eq_norm_sq,
        normSq_apply] at h1 h2
      simp [h0] at h1 h2
      nlinarith) (by
      rw [hr, hr, FloerAnalysis.BP.sphere_inter_sphere.1,
        ncard_pair FloerAnalysis.BP.sphere_inter_sphere.2])
  have key {A B : Set ℂ} (h : S '' A = G '' B) : S.trans G.symm '' A = B := by
    change (G.symm ∘ S) '' A = B
    rw [image_comp, h, ← image_comp]
    simp
  exact ⟨S.trans G.symm, key (hr _ ▸ hS.trans hG.symm), key (hr _ ▸ hS'.trans hG'.symm)⟩

end Published2.Links.FreeStabilisation
