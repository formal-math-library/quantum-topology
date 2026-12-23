/-
Circles which run along rays cross the circles of the ring of a slide.
-/
import Canon.Lemmas.FloerAnalysis.BP.GraphVelocity
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SlidePlace

/-!
# Rays in the ring of a slide

In the ring of a slide the circles of one system are moved onto rays near the negative axis, and
those of the other system run along the unit circle and along a vertical line there.  So the moved
circles are transverse to the other system where the isotopy moves the surface, and nothing changes
elsewhere.

## Main result

* `FurtherProofs.KuperbergFramed.crosses_of_rays`: the moved circle is transverse.
-/

open Set Metric Filter
open FloerAnalysis FloerAnalysis.Isotopy HeegaardFloer
open scoped Manifold ContDiff ComplexConjugate Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {κ : ℂ → S}

/-- The velocity of a circle which is near a point in a level of a function on a disc. -/
private theorem exists_velocity_eq_of_level {O : Set ℂ} (hκ : BP.IsDisc κ O) {c : Circle → S}
    (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {s : Circle} {z : ℂ} (hz : z ∈ O) (hs : c s = κ z)
    (hv : velocity c s ≠ 0) {h : ℂ → ℝ} {L : ℂ →L[ℝ] ℝ} (hh : HasFDerivAt h L z)
    (hlevel : ∀ᶠ w in 𝓝 z, κ w ∈ range c → h w = h z) :
    ∃ x : ℂ, x ≠ 0 ∧ L x = 0 ∧ velocity c s = BP.discDeriv κ z x := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨q, hqd, hqe, -⟩ := hκ.exists_lift hc
  have hθ : c (Circle.exp θ) ∈ κ '' O := ⟨z, hz, hs.symm⟩
  have hq₀ : q θ = z := hqe θ z hz hs
  have hexp : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ) :=
    hc.comp contMDiff_circleExp
  have hev : ∀ᶠ t in 𝓝 θ, q t ∈ O ∧ κ (q t) = c (Circle.exp t) := by
    filter_upwards [((hκ.isOpen_image hκ.isOpen subset_rfl).preimage hexp.continuous).mem_nhds hθ]
      with t ht
    obtain ⟨w, hw, hwt⟩ := ht
    obtain rfl := hqe t w hw hwt.symm
    exact ⟨hw, hwt⟩
  have hd : HasDerivAt q (deriv q θ) θ :=
    ((hqd θ hθ).differentiableAt (by simp)).hasDerivAt
  have hvel : velocity c (Circle.exp θ) = BP.discDeriv κ z (deriv q θ) := by
    rw [← RegionIndex.curveVelocity_comp_exp (hexp.of_le (by simp)),
      BP.curveVelocity_congr (hev.mono fun t ht => ht.2.symm)]
    exact (BP.curveVelocity_comp (hq₀ ▸ hκ.mdifferentiableAt hz) hd).trans (by rw [hq₀]; rfl)
  refine ⟨deriv q θ, fun h0 => hv (by rw [hvel, h0, map_zero]), ?_, hvel⟩
  subst hq₀
  refine (hh.comp_hasDerivAt θ hd).unique ((hasDerivAt_const θ (h (q θ))).congr_of_eventuallyEq ?_)
  filter_upwards [hev, hd.continuousAt.tendsto.eventually hlevel] with t ht hgt
  exact hgt ⟨_, ht.2.symm⟩

/-- A direction along a ray of the left part crosses the unit circle and the vertical lines. -/
private theorem im_conj_mul_ne_zero {v x y : ℂ} (hv : |v.im| < -v.re) (hx0 : x ≠ 0)
    (hx : (conj v * x).im = 0) (hy0 : y ≠ 0) (hy : (conj v * y).re = 0 ∨ y.re = 0) :
    (conj x * y).im ≠ 0 := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] at hx hy ⊢
  have hp : v.re ≠ 0 := fun h => by
    rw [h, neg_zero] at hv
    exact hv.not_ge (abs_nonneg _)
  have hx1 : x.re ≠ 0 := fun h => hx0 (Complex.ext h (mul_left_cancel₀ hp (by
    rw [h] at hx
    simpa using hx)))
  intro h
  have h1 : v.re * y.im = v.im * y.re := mul_left_cancel₀ hx1 (by
    linear_combination v.re * h + y.re * hx)
  have h2 : y.re = 0 := hy.elim (fun hy => mul_left_cancel₀
    (by positivity : v.re ^ 2 + v.im ^ 2 ≠ 0) (by linear_combination v.re * hy - v.im * h1)) id
  refine hy0 (Complex.ext h2 (mul_left_cancel₀ hp ?_))
  rw [h1, h2, mul_zero, Complex.zero_im, mul_zero]

/-- **A circle which an isotopy carries onto rays** of the ring is transverse to a circle which runs
along the unit circle and a vertical line there, if the two circles were transverse before. -/
theorem crosses_of_rays
    (hκ : BP.IsDisc κ {v | 2 / 5 < ‖v‖ ∧ ‖v‖ < 12}) {C : Set ℂ} (hC : IsCompact C)
    (hCκ : C ⊆ {v | 2 / 5 < ‖v‖ ∧ ‖v‖ < 12 ∧ |v.im| < -v.re})
    (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (κ '' C)ᶜ) {a c : Circle → S}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {T : Set ℂ} (hT : T.Finite)
    (hT1 : T ⊆ sphere 0 1) (hTa : Φ.map 1 '' range a ∩ κ '' slideRing =
      κ '' {w ∈ slideRing | ∃ r : ℝ, 0 < r ∧ ∃ v ∈ T, w = r • v})
    (hcκ : range c ∩ κ '' {v | 2 / 5 < ‖v‖ ∧ ‖v‖ < 12 ∧ |v.im| < -v.re} ⊆
      κ '' {v ∈ slideRing | ‖v‖ = 1 ∨ v.re = -2})
    (hx : ∀ s t, a s = c t → (conj (velocity a s) * velocity c t).im ≠ 0) (s t : Circle)
    (hst : Φ.map 1 (a s) = c t) :
    (conj (velocity (fun u => Φ.map 1 (a u)) s) * velocity c t).im ≠ 0 := by
  have hring : slideRing ⊆ {v | 2 / 5 < ‖v‖ ∧ ‖v‖ < 12} := fun v hv =>
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hv0 {k : Circle → S} (hk : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ k)
      (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (s : Circle) : velocity (fun u => φ (k u)) s ≠ 0 :=
    (HeegaardFloer.SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
      (ι := φ.symm) φ.symm.toHomeomorph.isEmbedding φ.symm.contMDiff
        (MOV.injective_mfderiv φ.symm) (fun u => φ.left_inv (k u)) hk).2 s
  by_cases hp : c t ∈ κ '' C
  · obtain ⟨v, hvC, hvt⟩ := hp
    have hvL := hCκ hvC
    have hvO : v ∈ {v : ℂ | 2 / 5 < ‖v‖ ∧ ‖v‖ < 12} := ⟨hvL.1, hvL.2.1⟩
    obtain ⟨v', ⟨hvr, hvc⟩, hv'⟩ := hcκ ⟨mem_range_self t, v, hvL, hvt⟩
    obtain rfl : v' = v := hκ.injOn (hring hvr) hvO (hv'.trans hvt.symm)
    have hray (w : ℂ) (hw : w ∈ slideRing) (hwa : κ w ∈ range fun u => Φ.map 1 (a u)) :
        ‖w‖⁻¹ • w ∈ T := by
      obtain ⟨u, hu⟩ := hwa
      have h : κ w ∈ Φ.map 1 '' range a ∩ κ '' slideRing :=
        ⟨⟨a u, mem_range_self u, hu⟩, w, hw, rfl⟩
      rw [hTa] at h
      obtain ⟨w', ⟨hw'r, r, hr, e, he, rfl⟩, hw'⟩ := h
      obtain rfl := hκ.injOn (hring hw'r) (hring hw) hw'
      rwa [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.1 (hT1 he), mul_one,
        smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    have hvT := hray v' hvr ⟨s, hst.trans hvt.symm⟩
    have hv'0 : v' ≠ 0 := fun h => by
      have := hvL.1
      rw [h, norm_zero] at this
      norm_num at this
    obtain ⟨x, hx0, hLx, hxv⟩ := exists_velocity_eq_of_level hκ
      (c := fun u => Φ.map 1 (a u)) (s := s) ((Φ.map 1).contMDiff.comp ha.contMDiff) hvO
      (hst.trans hvt.symm) (hv0 ha (Φ.map 1) s)
      (Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj v'))).hasFDerivAt (by
        have h1 : ContinuousAt (fun w : ℂ => ‖w‖⁻¹ • w) v' :=
          (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hv'0)).smul continuousAt_id
        filter_upwards [((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)).mem_nhds hvr, h1.eventually
            ((hT.subset (sdiff_subset (t := {‖v'‖⁻¹ • v'}))).isClosed.isOpen_compl.mem_nhds
              fun h => h.2 rfl)] with w hw hwT hwa
        have h2 : ‖w‖⁻¹ • w = ‖v'‖⁻¹ • v' := by_contra fun h => hwT ⟨hray w hw hwa, h⟩
        have hw0 : ‖w‖ ≠ 0 := (one_half_pos.trans hw.1).ne'
        have h3 : w = (‖w‖ * ‖v'‖⁻¹) • v' := by
          rw [mul_smul, ← h2, smul_smul, mul_inv_cancel₀ hw0, one_smul]
        have h4 (r : ℝ) : (conj v' * r • v').im = 0 := by
          rw [mul_smul_comm, Complex.smul_im, mul_comm, Complex.mul_conj, Complex.ofReal_im,
            smul_zero]
        refine (congrArg (fun w => (conj v' * w).im) h3).trans ((h4 _).trans ?_)
        simpa using (h4 1).symm)
    have hcirc (w : ℂ) (hw : 2 / 5 < ‖w‖ ∧ ‖w‖ < 12 ∧ |w.im| < -w.re) (hwc : κ w ∈ range c) :
        ‖w‖ = 1 ∨ w.re = -2 := by
      obtain ⟨w', ⟨hw'r, h⟩, hw'⟩ := hcκ ⟨hwc, w, hw, rfl⟩
      rwa [← hκ.injOn (hring hw'r) ⟨hw.1, hw.2.1⟩ hw']
    have hopen : ∀ᶠ w in 𝓝 v', 2 / 5 < ‖w‖ ∧ ‖w‖ < 12 ∧ |w.im| < -w.re :=
      ((isOpen_lt continuous_const continuous_norm).inter ((isOpen_lt continuous_norm
        continuous_const).inter (isOpen_lt (continuous_abs.comp Complex.continuous_im)
          Complex.continuous_re.neg))).mem_nhds hvL
    obtain ⟨y, hy0, hLy, hyv⟩ : ∃ y : ℂ, y ≠ 0 ∧ ((conj v' * y).re = 0 ∨ y.re = 0) ∧
        velocity c t = BP.discDeriv κ v' y := by
      rcases hvc with hvc | hvc
      · obtain ⟨y, hy0, hLy, hyv⟩ := exists_velocity_eq_of_level hκ hc.contMDiff hvO hvt.symm
          (hv0 hc (.refl _ _ _) t) (hasStrictFDerivAt_norm_sq v').hasFDerivAt (by
            have h1 : v'.re ≠ -2 := fun h => by
              have h2 := Complex.abs_re_le_norm v'
              rw [h, hvc] at h2
              norm_num at h2
            filter_upwards [hopen, Complex.continuous_re.continuousAt.eventually_ne h1]
              with w hw hw' hwc
            rw [hvc, (hcirc w hw hwc).resolve_right hw'])
        refine ⟨y, hy0, .inl ?_, hyv⟩
        have h1 : 2 * (y.re * v'.re) + 2 * (y.im * v'.im) = 0 := by
          simpa [Complex.inner] using hLy
        rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        linear_combination h1 / 2
      · obtain ⟨y, hy0, hLy, hyv⟩ := exists_velocity_eq_of_level hκ hc.contMDiff hvO hvt.symm
          (hv0 hc (.refl _ _ _) t) Complex.reCLM.hasFDerivAt (by
            have h1 : ‖v'‖ ≠ 1 := fun h => by
              have h2 := Complex.abs_re_le_norm v'
              rw [h, hvc] at h2
              norm_num at h2
            filter_upwards [hopen, continuous_norm.continuousAt.eventually_ne h1] with w hw hw' hwc
            exact ((hcirc w hw hwc).resolve_left hw').trans hvc.symm)
        exact ⟨y, hy0, .inr hLy, hyv⟩
    rw [hxv, hyv, BP.im_conj_map_mul_map]
    exact mul_ne_zero (hκ.det_pos _ hvO).ne' (im_conj_mul_ne_zero hvL.2.2 hx0 hLx hy0 hLy)
  · have h1 : a s = c t := (Φ.map 1).injective (hst.trans (Φ.map_eq_self 1 _ hp).symm)
    have hcl : IsClosed (κ '' C) := (hC.image_of_continuousOn (hκ.contMDiffOn.continuousOn.mono
      fun v hv => ⟨(hCκ hv).1, (hCκ hv).2.1⟩)).isClosed
    have h2 : velocity (fun u => Φ.map 1 (a u)) s = velocity a s := by
      rw [velocity, velocity, hst, h1]
      refine EventuallyEq.deriv_eq ?_
      have h3 : Continuous fun θ : ℝ => a (s * Circle.exp θ) :=
        ha.contMDiff.continuous.comp (continuous_const.mul Circle.exp.continuous)
      filter_upwards [(h3.tendsto' 0 (c t) (by rw [Circle.exp_zero, mul_one, h1])).eventually
        (hcl.isOpen_compl.mem_nhds hp)] with θ hθ
      rw [Φ.map_eq_self 1 _ hθ]
    rw [h2]
    exact hx s t h1

end FurtherProofs.KuperbergFramed
