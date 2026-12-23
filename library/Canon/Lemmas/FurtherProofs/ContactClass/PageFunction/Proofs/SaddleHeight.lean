/-
The critical points of the angle over a saddle of the page.
-/
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.Manifold.Rokhlin.Double
import Canon.Bridge.Proofs.Heegaard.Stable.Bend

/-!
# The angle over a saddle of the page

A function `μ` on the page of an open book makes the complex function `1 - μ exp (i t)` on the
turned pages.  Over a saddle of `μ` its angle is critical where `μ = cos t`.  We compute the second
derivative there: the point is nondegenerate, and it is low, of index at most one, exactly for
`0 < sin t`.

## Main results

* `FurtherProofs.ContactClass.isNondegenerateCriticalPoint_of_saddle`
-/

noncomputable section

open Set Function Filter Canon
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

/-- A number moving on a circle about `1` whose radius changes as at a saddle. -/
private def saddlePoint (a : ℝ) (p : ℝ × ℂ) : ℂ :=
  1 - ((Real.cos a + (p.2 ^ 2).re : ℝ) : ℂ) * Complex.exp ((a + p.1 : ℝ) * Complex.I)

private theorem contDiff_saddlePoint (a : ℝ) : ContDiff ℝ ∞ (saddlePoint a) := by
  refine contDiff_const.sub (ContDiff.mul ?_ ?_)
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.add
      (Complex.reCLM.contDiff.comp (contDiff_snd.pow 2)))
  · exact (((Complex.ofRealCLM.contDiff.comp (contDiff_const.add contDiff_fst)).mul
      contDiff_const).cexp)

private theorem saddlePoint_zero (a : ℝ) :
    saddlePoint a 0 = -(Real.sin a * Complex.I) * Complex.exp (a * Complex.I) := by
  have h := Complex.sin_sq_add_cos_sq (a : ℂ)
  simp only [saddlePoint, Complex.exp_mul_I, Prod.snd_zero, Prod.fst_zero]
  push_cast
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.zero_re,
    Complex.ofReal_zero, add_zero]
  linear_combination -h + Complex.sin a ^ 2 * Complex.I_sq

/-- The point moves along a line through the saddle. -/
private theorem hasDerivAt_saddlePoint (a : ℝ) (v : ℝ × ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => saddlePoint a (s • v))
      (-(((2 * s * (v.2 ^ 2).re : ℝ) : ℂ) + ((Real.cos a + s ^ 2 * (v.2 ^ 2).re : ℝ) : ℂ) *
        (v.1 * Complex.I)) * Complex.exp ((a + s * v.1 : ℝ) * Complex.I)) s := by
  have h1 : HasDerivAt (fun s : ℝ => ((Real.cos a + s ^ 2 * (v.2 ^ 2).re : ℝ) : ℂ))
      ((2 * s * (v.2 ^ 2).re : ℝ) : ℂ) s := by
    refine HasDerivAt.ofReal_comp ?_
    simpa using ((hasDerivAt_pow 2 s).mul_const (v.2 ^ 2).re).const_add (Real.cos a)
  have h2 : HasDerivAt (fun s : ℝ => Complex.exp ((a + s * v.1 : ℝ) * Complex.I))
      (Complex.exp ((a + s * v.1 : ℝ) * Complex.I) * (v.1 * Complex.I)) s := by
    refine HasDerivAt.cexp (HasDerivAt.mul_const ?_ _)
    refine HasDerivAt.ofReal_comp ?_
    simpa using ((hasDerivAt_id s).mul_const v.1).const_add a
  have h3 := (h1.mul h2).const_sub 1
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · ring
  · have e : ((s • v).2 ^ 2).re = s ^ 2 * (v.2 ^ 2).re := by
      rw [Prod.smul_snd, smul_pow, Complex.real_smul, Complex.re_ofReal_mul]
    simp only [saddlePoint, e, Prod.smul_fst, smul_eq_mul, Pi.mul_apply]

/-- The velocity of the point at the saddle changes. -/
private theorem hasDerivAt_deriv_saddlePoint (a : ℝ) (v : ℝ × ℂ) :
    HasDerivAt (fun s : ℝ => -(((2 * s * (v.2 ^ 2).re : ℝ) : ℂ) +
        ((Real.cos a + s ^ 2 * (v.2 ^ 2).re : ℝ) : ℂ) * (v.1 * Complex.I)) *
          Complex.exp ((a + s * v.1 : ℝ) * Complex.I))
      (((v.1 ^ 2 * Real.cos a - 2 * (v.2 ^ 2).re : ℝ) : ℂ) * Complex.exp (a * Complex.I)) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => ((Real.cos a + s ^ 2 * (v.2 ^ 2).re : ℝ) : ℂ))
      ((2 * 0 * (v.2 ^ 2).re : ℝ) : ℂ) 0 := by
    refine HasDerivAt.ofReal_comp ?_
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (v.2 ^ 2).re).const_add (Real.cos a)
  have h0 : HasDerivAt (fun s : ℝ => ((2 * s * (v.2 ^ 2).re : ℝ) : ℂ))
      ((2 * (v.2 ^ 2).re : ℝ) : ℂ) 0 := by
    refine HasDerivAt.ofReal_comp ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (v.2 ^ 2).re
  have h2 : HasDerivAt (fun s : ℝ => Complex.exp ((a + s * v.1 : ℝ) * Complex.I))
      (Complex.exp ((a + 0 * v.1 : ℝ) * Complex.I) * (v.1 * Complex.I)) 0 := by
    refine HasDerivAt.cexp (HasDerivAt.mul_const ?_ _)
    refine HasDerivAt.ofReal_comp ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add a
  refine ((h0.add (h1.mul_const (v.1 * Complex.I))).neg.mul h2).congr_deriv ?_
  simp
  linear_combination -(v.1 : ℂ) ^ 2 * Complex.cos a * Complex.exp (a * Complex.I) * Complex.I_sq

variable {a : ℝ}

private theorem saddlePoint_mem_slitPlane (hc : 0 < Real.cos a) (hs : Real.sin a ≠ 0) :
    saddlePoint a 0 ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.2 (.inr ?_)
  rw [saddlePoint_zero, Complex.exp_mul_I]
  simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, hc.ne', hs]

private theorem contDiffAt_arg_saddlePoint (hc : 0 < Real.cos a) (hs : Real.sin a ≠ 0) :
    ContDiffAt ℝ ∞ (fun p => (saddlePoint a p).arg) 0 := by
  have h : ContDiffAt ℝ ∞ (fun z : ℂ => (Complex.log z).im) (saddlePoint a 0) :=
    Complex.imCLM.contDiff.contDiffAt.comp _ ((Complex.contDiffAt_log (n := ∞)
      (saddlePoint_mem_slitPlane hc hs)).restrict_scalars ℝ)
  simpa only [comp_def, Complex.log_im] using h.comp 0 (contDiff_saddlePoint a).contDiffAt

/-- The second derivative of the angle at the saddle. -/
private theorem fderiv_fderiv_arg_saddlePoint (hc : 0 < Real.cos a) (hs : Real.sin a ≠ 0)
    (v : ℝ × ℂ) :
    fderiv ℝ (fun p => (saddlePoint a p).arg) 0 v = 0 ∧
      fderiv ℝ (fderiv ℝ fun p => (saddlePoint a p).arg) 0 v v =
        (v.1 ^ 2 * Real.cos a - 2 * (v.2 ^ 2).re) / Real.sin a := by
  set G : ℝ × ℂ → ℝ := fun p => (saddlePoint a p).arg
  have hG := contDiffAt_arg_saddlePoint hc hs
  set u : ℝ → ℂ := fun s => saddlePoint a (s • v)
  set u' : ℝ → ℂ := fun s => -(((2 * s * (v.2 ^ 2).re : ℝ) : ℂ) +
    ((Real.cos a + s ^ 2 * (v.2 ^ 2).re : ℝ) : ℂ) * (v.1 * Complex.I)) *
      Complex.exp ((a + s * v.1 : ℝ) * Complex.I)
  have hu : ∀ s, HasDerivAt u (u' s) s := hasDerivAt_saddlePoint a v
  have hline : Tendsto (fun s : ℝ => s • v) (𝓝 0) (𝓝 0) := by
    have h : Continuous fun s : ℝ => s • v := continuous_id.smul continuous_const
    simpa using h.tendsto 0
  have hu0 : u 0 = saddlePoint a 0 := by simp [u]
  -- the first derivative along the line
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), fderiv ℝ G (s • v) v = (u' s / u s).im := by
    have h1 : ∀ᶠ p in 𝓝 (0 : ℝ × ℂ), DifferentiableAt ℝ G p := by
      filter_upwards [(hG.of_le (m := 1) (by norm_cast)).eventually (by simp)] with p hp
        using hp.differentiableAt one_ne_zero
    have h2 : ∀ᶠ p in 𝓝 (0 : ℝ × ℂ), saddlePoint a p ∈ Complex.slitPlane :=
      (contDiff_saddlePoint a).continuous.continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (saddlePoint_mem_slitPlane hc hs))
    filter_upwards [hline.eventually h1, hline.eventually h2] with s h1 h2
    have h3 : HasDerivAt (fun s : ℝ => G (s • v)) (fderiv ℝ G (s • v) v) s := by
      have h4 : HasDerivAt (fun s : ℝ => s • v) v s := by
        simpa using (hasDerivAt_id s).smul_const v
      exact h1.hasFDerivAt.comp_hasDerivAt s h4
    have h5 : HasDerivAt (fun s : ℝ => (Complex.log (u s)).im) (u' s / u s).im s := by
      have := (hu s).clog_real h2
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt s this
    refine h3.unique (h5.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
    simp only [Complex.log_im, G, u]
  have he : Complex.exp (a * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hs' : Complex.sin a ≠ 0 := by exact_mod_cast hs
  have hu0' : u 0 = -(Complex.sin a * Complex.I) * Complex.exp (a * Complex.I) := by
    rw [hu0, saddlePoint_zero, Complex.ofReal_sin]
  have hne : u 0 ≠ 0 := by
    rw [hu0']
    exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero hs' Complex.I_ne_zero)) he
  have hq : u' 0 = ((Real.cos a * v.1 / Real.sin a : ℝ) : ℂ) * u 0 := by
    rw [hu0']
    simp only [u', mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Complex.ofReal_zero, zero_add]
    push_cast
    field_simp
  refine ⟨?_, ?_⟩
  · have := hev.self_of_nhds
    rwa [zero_smul, hq, mul_div_cancel_right₀ _ hne, Complex.ofReal_im] at this
  -- the second derivative
  have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ G (s • v) v) (fderiv ℝ (fderiv ℝ G) 0 v v) 0 := by
    have h2 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) 0) ((0 : ℝ) • v) := by
      rw [zero_smul]
      exact ((hG.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
    have h4 : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (h2.comp_hasDerivAt (0 : ℝ) h4)
  set w : ℂ := ((v.1 ^ 2 * Real.cos a - 2 * (v.2 ^ 2).re : ℝ) : ℂ) * Complex.exp (a * Complex.I)
    with hw
  have h2 : HasDerivAt u' w 0 := hasDerivAt_deriv_saddlePoint a v
  have h3 : HasDerivAt (fun s => (u' s / u s).im) ((w * u 0 - u' 0 * u' 0) / u 0 ^ 2).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h2.fun_div (hu 0) hne)
  refine (h1.unique (h3.congr_of_eventuallyEq hev)).trans ?_
  have h5 : w = (((v.1 ^ 2 * Real.cos a - 2 * (v.2 ^ 2).re) / Real.sin a : ℝ) : ℂ) * Complex.I *
      u 0 := by
    rw [hw, hu0', Complex.ofReal_div, Complex.ofReal_sin]
    field_simp
    rw [Complex.I_sq]
    ring
  have h6 : (w * u 0 - u' 0 * u' 0) / u 0 ^ 2 =
      (((v.1 ^ 2 * Real.cos a - 2 * (v.2 ^ 2).re) / Real.sin a : ℝ) : ℂ) * Complex.I -
        (((Real.cos a * v.1 / Real.sin a) ^ 2 : ℝ) : ℂ) := by
    rw [h5, hq, div_eq_iff (pow_ne_zero 2 hne), Complex.ofReal_pow]
    ring
  rw [h6, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.im_ofReal_mul, Complex.I_im, mul_one]

/-- The angle has a nondegenerate critical point at the saddle. -/
private theorem isNondegenerateCriticalPoint_arg_saddlePoint (hc : 0 < Real.cos a)
    (hs : Real.sin a ≠ 0) :
    IsNondegenerateCriticalPoint 𝓘(ℝ, ℝ × ℂ) (fun p => (saddlePoint a p).arg) 0 := by
  have hG := contDiffAt_arg_saddlePoint hc hs
  refine ⟨BoundarylessManifold.isInteriorPoint, (hG.of_le (by norm_cast)).contMDiffAt,
    ⟨(hG.differentiableAt (by simp)).mdifferentiableAt, ?_⟩, fun u hu => ?_⟩
  · rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext fun v => (fderiv_fderiv_arg_saddlePoint hc hs v).1
  have hu' : ∀ v, fderiv ℝ (fderiv ℝ fun p => (saddlePoint a p).arg) 0 u v = 0 := hu
  have hsymm : IsSymmSndFDerivAt ℝ (fun p => (saddlePoint a p).arg) 0 :=
    (hG.of_le (m := 2) (by norm_cast)).isSymmSndFDerivAt (by simp)
  have hq := fun v => (fderiv_fderiv_arg_saddlePoint hc hs v).2
  have key : ∀ v : ℝ × ℂ, (u.1 + v.1) ^ 2 * Real.cos a - 2 * ((u.2 + v.2) ^ 2).re =
      v.1 ^ 2 * Real.cos a - 2 * (v.2 ^ 2).re := fun v => by
    have h1 := hq (u + v)
    simp only [map_add, add_apply] at h1
    rw [hu', hsymm v u, hu', hq v, zero_add, zero_add, zero_add, div_left_inj' hs] at h1
    exact h1.symm
  have h0 := key 0
  have h1 := key (1, 0)
  have h2 := key (0, 1)
  have h3 := key (0, Complex.I)
  simp [sq] at h0 h1 h2 h3
  have e1 : u.1 = 0 := by
    have : u.1 * Real.cos a = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hc.ne'
  exact Prod.ext e1 (Complex.ext (by simp; linarith) (by simp; linarith))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {f : M → ℝ} {E : ℝ × ℂ → M}

/-- **The angle over a saddle of the page.**  In the coordinates of a turned page about a saddle the
angle has a nondegenerate critical point, and it is low on one side of the page. -/
theorem isNondegenerateCriticalPoint_of_saddle
    (hE : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ E 0) (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 2 f (E 0))
    (hc : 0 < Real.cos a) (hs : Real.sin a ≠ 0)
    (hfE : f ∘ E =ᶠ[𝓝 0] fun p => (1 - ((Real.cos a + (p.2 ^ 2).re : ℝ) : ℂ) *
      Complex.exp ((a + p.1 : ℝ) * Complex.I)).arg) :
    IsNondegenerateCriticalPoint (𝓡 3) f (E 0) ∧ (IsLowCritical f (E 0) ↔ 0 < Real.sin a) := by
  set G : ℝ × ℂ → ℝ := fun p => (saddlePoint a p).arg
  have hG := isNondegenerateCriticalPoint_arg_saddlePoint hc hs
  have hH : chartHessian 𝓘(ℝ, ℝ × ℂ) (f ∘ E) 0 = fderiv ℝ (fderiv ℝ G) 0 := hfE.fderiv.fderiv_eq
  have hcr : IsCriticalPoint 𝓘(ℝ, ℝ × ℂ) (f ∘ E) 0 :=
    ⟨hG.2.2.1.1.congr_of_eventuallyEq hfE, hfE.mfderiv_eq.trans hG.2.2.1.2⟩
  have hint : (𝓡 3).IsInteriorPoint (E 0) := BoundarylessManifold.isInteriorPoint
  have hnd : IsNondegenerateCriticalPoint (𝓡 3) f (E 0) :=
    isNondegenerateCriticalPoint_of_comp_isLocalDiffeomorphAt' hE hint hf
      ⟨hG.1, hG.2.1.congr_of_eventuallyEq hfE, hcr, fun u hu => hG.2.2.2 u fun v =>
        (DFunLike.congr_fun (DFunLike.congr_fun hH u) v).symm.trans (hu v)⟩
  -- the second derivative in the coordinates
  let e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := hE.mfderivToContinuousLinearEquiv (by simp)
  have he : ∀ v : ℝ × ℂ, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) E 0 v = e v := fun v =>
    (DFunLike.congr_fun (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hE (by simp))
      v).symm
  have hq : ∀ v : ℝ × ℂ, chartHessian (𝓡 3) f (E 0) (e v) (e v) =
      (v.1 ^ 2 * Real.cos a - 2 * (v.2 ^ 2).re) / Real.sin a := fun v => by
    have h1 := MorseTransfer.chartHessian_comp hE hint hf hnd.2.2.1 v v
    rw [hH, (fderiv_fderiv_arg_saddlePoint hc hs v).2, he] at h1
    exact h1.symm
  refine ⟨hnd, fun ⟨_, L, hL⟩ => ?_, fun h => ⟨hnd.2.2.1, ?_⟩⟩
  · -- on a plane the real part of the disc coordinate vanishes somewhere
    by_contra hneg
    obtain ⟨v, hv, hv0⟩ : ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ (e.symm (L v)).2.re = 0 := by
      let ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := Complex.reLm ∘ₗ LinearMap.snd ℝ ℝ ℂ ∘ₗ
        e.symm.toLinearEquiv.toLinearMap ∘ₗ L.toLinearMap
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (LinearMap.ker_ne_bot_of_finrank_lt (f := ℓ) (by simp))
      exact ⟨v, hv0, hv⟩
    have h1 := hL v hv
    rw [← e.apply_symm_apply (L v), hq] at h1
    have h2 : 0 ≤ (e.symm (L v)).1 ^ 2 * Real.cos a - 2 * ((e.symm (L v)).2 ^ 2).re := by
      have : ((e.symm (L v)).2 ^ 2).re = -((e.symm (L v)).2.im * (e.symm (L v)).2.im) := by
        simp [sq, hv0]
      rw [this]
      nlinarith [mul_nonneg (sq_nonneg (e.symm (L v)).1) hc.le, mul_self_nonneg (e.symm (L v)).2.im]
    exact (div_nonpos_of_nonneg_of_nonpos h2 (not_lt.1 hneg)).not_gt h1
  · let K : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℂ :=
      (EuclideanSpace.proj 0).prod ((EuclideanSpace.proj 1).smulRight Complex.I)
    refine ⟨(e : (ℝ × ℂ) →L[ℝ] _).comp K, fun v hv => (hq (K v)).symm ▸ div_pos ?_ h⟩
    have h1 : ((K v).2 ^ 2).re = -v 1 ^ 2 := by
      simp [K, sq]
    have h2 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h
      exact hv (by ext l; fin_cases l <;> simp [h.1, h.2])
    rw [h1]
    change 0 < v 0 ^ 2 * Real.cos a - 2 * -v 1 ^ 2
    rcases h2 with h2 | h2
    · nlinarith [mul_pos (pow_pos (abs_pos.2 h2) 2) hc, sq_abs (v 0), sq_nonneg (v 1)]
    · nlinarith [mul_nonneg (sq_nonneg (v 0)) hc.le, pow_pos (abs_pos.2 h2) 2, sq_abs (v 1)]

end FurtherProofs.ContactClass
