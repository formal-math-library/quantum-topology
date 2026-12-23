/-
Strips along regular arcs of a Riemann surface, with given ends.
-/
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Strips along arcs

A strip along a regular arc is a map of the plane which on the real axis runs along the arc and
near it is a local diffeomorphism preserving orientation.  Two strips over neighbouring intervals
are joined by one that agrees with the first and with the second far from the common end, so an
arc has a strip with given germs at its ends.

## Main definitions

* `FurtherProofs.IsStripAt`: the map `E` is a strip along `γ` at the parameter `s`.

## Main results

* `FurtherProofs.exists_strip`: strips with given ends.
-/

open Set Filter Function FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {γ : ℝ → S} {E E' : ℂ → S} {s : ℝ}

/-- Near `s` the map `E` is smooth and on the real axis it is `γ`; at `s` it preserves
orientation. -/
structure IsStripAt (γ : ℝ → S) (E : ℂ → S) (s : ℝ) : Prop where
  smooth : ∀ᶠ w in 𝓝 (s : ℂ), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ E w
  det_pos : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) E (s : ℂ) : ℂ →L[ℝ] ℂ).det
  eq : ∀ᶠ t : ℝ in 𝓝 s, E t = γ t

/-- Being a strip depends only on the germ. -/
theorem IsStripAt.congr (h : IsStripAt γ E s) (he : E' =ᶠ[𝓝 (s : ℂ)] E) : IsStripAt γ E' s where
  smooth := by
    filter_upwards [h.smooth, eventually_eventually_nhds.2 he] with w hw hw'
    exact hw.congr_of_eventuallyEq hw'
  det_pos := by
    rw [he.mfderiv_eq]
    exact h.det_pos
  eq := by
    filter_upwards [h.eq, Complex.continuous_ofReal.continuousAt.eventually he] with t ht ht'
    rw [ht', ht]

/-- A planar map fixing the real axis and preserving orientation, mixed with the identity. -/
theorem det_fderiv_mix_pos {h : ℂ → ℂ} {l : ℝ → ℝ} {t : ℝ} (hh : DifferentiableAt ℝ h t)
    (hl : DifferentiableAt ℝ l t) (hl' : l t ∈ Icc (0 : ℝ) 1) (he : ∀ᶠ u : ℝ in 𝓝 t, h u = u)
    (hd : 0 < (fderiv ℝ h t).det) :
    0 < (fderiv ℝ (fun w : ℂ => (l w.re : ℂ) * h w + (1 - (l w.re : ℂ)) * w) t).det := by
  have h0 : h t = t := he.self_of_nhds
  have h1 : fderiv ℝ h t 1 = 1 := by
    have e1 : HasDerivAt (fun u : ℝ => h u) (fderiv ℝ h t (Complex.ofRealCLM 1)) t :=
      hh.hasFDerivAt.comp_hasDerivAt t (Complex.ofRealCLM.hasDerivAt (x := t))
    have e2 : HasDerivAt (fun u : ℝ => h u) (Complex.ofRealCLM 1) t :=
      (Complex.ofRealCLM.hasDerivAt (x := t)).congr_of_eventuallyEq he
    simpa using e1.unique e2
  have hlr : HasFDerivAt (fun w : ℂ => (l w.re : ℂ))
      (Complex.ofRealCLM.comp ((ContinuousLinearMap.toSpanSingleton ℝ (deriv l t)).comp
        Complex.reCLM)) (t : ℂ) := by
    have := HasFDerivAt.comp (t : ℂ) (g := l) (f := Complex.reCLM) hl.hasDerivAt.hasFDerivAt
      Complex.reCLM.hasFDerivAt
    exact Complex.ofRealCLM.hasFDerivAt.comp (t : ℂ) this
  have hmix : HasFDerivAt (fun w : ℂ => (l w.re : ℂ) * h w + (1 - (l w.re : ℂ)) * w) _ (t : ℂ) :=
    (hlr.mul hh.hasFDerivAt).add
      (((hasFDerivAt_const (1 : ℂ) (t : ℂ)).sub hlr).mul (hasFDerivAt_id (𝕜 := ℝ) (t : ℂ)))
  have hdet : ∀ L : ℂ →L[ℝ] ℂ, L 1 = 1 → L.det = (L Complex.I).im := fun L hL => by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hL]
  rw [hdet _ h1] at hd
  rw [hmix.fderiv, hdet _ (by simp [h0, h1]; ring)]
  simp only [h0, Complex.ofReal_re, add_apply, smul_apply, ContinuousLinearMap.coe_comp, comp_apply,
    Complex.reCLM_apply, Complex.I_re, map_zero, sub_apply, zero_apply, sub_zero,
    ContinuousLinearMap.id_apply, smul_eq_mul, Pi.sub_apply, Complex.add_im, Complex.im_ofReal_mul,
    mul_zero, add_zero]
  have : (1 - (l t : ℂ)) * Complex.I = ((1 - l t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  rcases hl'.1.eq_or_lt with h | h
  · rw [← h]; norm_num
  · have := mul_pos h hd
    linarith [hl'.2]

variable [RiemannSurface S]

/-- Being a strip is an open condition on the parameter. -/
theorem IsStripAt.eventually (h : IsStripAt γ E s) : ∀ᶠ t in 𝓝 s, IsStripAt γ E t := by
  filter_upwards [Complex.continuous_ofReal.continuousAt.eventually
      (eventually_eventually_nhds.2 h.smooth), eventually_eventually_nhds.2 h.eq,
    Complex.continuous_ofReal.continuousAt.eventually
      (eventually_det_mfderiv_pos h.smooth h.det_pos)] with t h1 h2 h3
  exact ⟨h1, h3, h2⟩

/-- A strip is a local diffeomorphism. -/
theorem IsStripAt.isLocalDiffeomorphAt (h : IsStripAt γ E s) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ E s :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint h.smooth
    ((fun (L : ℂ →L[ℝ] ℂ) (h : L.det ≠ 0) =>
      (L.toContinuousLinearEquivOfDetNeZero h).bijective) _ h.det_pos.ne')

/-- **Two strips joined.** -/
theorem exists_strip_join {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (h : ∀ s ∈ Icc a c, IsStripAt γ E s) (h' : ∀ s ∈ Icc c b, IsStripAt γ E' s) :
    ∃ G : ℂ → S, (∀ s ∈ Icc a b, IsStripAt γ G s) ∧ G =ᶠ[𝓝 (a : ℂ)] E ∧ G =ᶠ[𝓝 (b : ℂ)] E' := by
  have hE := h c ⟨hac.le, le_rfl⟩
  have hE' := h' c ⟨le_rfl, hcb.le⟩
  -- the inverse of the second strip near the common end
  have hloc := hE'.isLocalDiffeomorphAt
  set g := hloc.localInverse
  have hEc : E c = E' c := hE.eq.self_of_nhds.trans hE'.eq.self_of_nhds.symm
  have hmem : E c ∈ g.source := hEc ▸ hloc.localInverse_mem_source
  let h₀ : ℂ → ℂ := fun w => g (E w)
  have hgs : ∀ y ∈ g.source, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g y := fun y hy =>
    g.contMDiffOn.contMDiffAt (g.open_source.mem_nhds hy)
  have hsrc : ∀ᶠ w in 𝓝 (c : ℂ), E w ∈ g.source :=
    hE.smooth.self_of_nhds.continuousAt.preimage_mem_nhds (g.open_source.mem_nhds hmem)
  have hsm : ∀ᶠ w in 𝓝 (c : ℂ), ContDiffAt ℝ ∞ h₀ w := by
    filter_upwards [hsrc, hE.smooth] with w h1 h2
    exact contMDiffAt_iff_contDiffAt.1 ((hgs _ h1).comp w h2)
  have hinv : ∀ᶠ w in 𝓝 (c : ℂ), E' (h₀ w) = E w := by
    filter_upwards [hsrc] with w hw
    exact hloc.localInverse_right_inv hw
  have hreal : ∀ᶠ t : ℝ in 𝓝 c, h₀ t = t := by
    filter_upwards [hE.eq, hE'.eq, Complex.continuous_ofReal.continuousAt.eventually
      (g.open_target.mem_nhds hloc.localInverse_mem_target)] with t h1 h2 h3
    show g (E t) = t
    rw [h1, ← h2]
    exact hloc.localInverse_left_inv h3
  have hdet : 0 < (fderiv ℝ h₀ c).det := by
    have h1 := det_mfderiv_comp (g := g) (f := E) (x := (c : ℂ))
      ((hgs _ hmem).mdifferentiableAt (by simp))
      (hE.smooth.self_of_nhds.mdifferentiableAt (by simp))
    have h2 : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (E' c) : ℂ →L[ℝ] ℂ).det :=
      det_mfderiv_pos_of_leftInverse ((hgs _ (hEc ▸ hmem)).mdifferentiableAt (by simp))
        (hE'.smooth.self_of_nhds.mdifferentiableAt (by simp))
        (eventually_of_mem (g.open_target.mem_nhds hloc.localInverse_mem_target)
          fun w hw => hloc.localInverse_left_inv hw) hE'.det_pos
    rw [← mfderiv_eq_fderiv]
    show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g ∘ E) (c : ℂ) : ℂ →L[ℝ] ℂ).det
    rw [h1, hEc]
    exact mul_pos h2 hE.det_pos
  have hdet' : ∀ᶠ w in 𝓝 (c : ℂ), 0 < (fderiv ℝ h₀ w).det :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      (hsm.self_of_nhds.continuousAt_fderiv (by simp))).eventually (eventually_gt_nhds hdet)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (hsm.and (hdet'.and (hinv.and
    (hE'.smooth.and (eventually_det_mfderiv_pos hE'.smooth hE'.det_pos)))))
  obtain ⟨ρ', hρ', hball'⟩ := Metric.eventually_nhds_iff.1 (hreal.and hE'.eq)
  set δ := min (min ρ ρ') (min (c - a) (b - c)) / 2 with hδ
  have hδ0 : 0 < δ := half_pos (lt_min (lt_min hρ hρ') (lt_min (by linarith) (by linarith)))
  have hδρ : 2 * δ ≤ ρ ∧ 2 * δ ≤ ρ' ∧ 2 * δ ≤ c - a ∧ 2 * δ ≤ b - c := by
    have e : 2 * δ = min (min ρ ρ') (min (c - a) (b - c)) := by rw [hδ]; ring
    rw [e]
    exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  let l : ℝ → ℝ := fun x => Real.smoothTransition ((c + δ / 2 - x) / δ)
  have hl : ContDiff ℝ ∞ l := Real.smoothTransition.contDiff.comp (by fun_prop)
  let m : ℂ → ℂ := fun w => (l w.re : ℂ) * h₀ w + (1 - (l w.re : ℂ)) * w
  let G : ℂ → S := fun w => if w.re < c - δ then E w else if c + δ < w.re then E' w else E' (m w)
  have hGl : ∀ s < c - δ, G =ᶠ[𝓝 (s : ℂ)] E := fun s hs => by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (show ∀ᶠ x in 𝓝 (s : ℂ).re, x < c - δ from eventually_lt_nhds (by simpa using hs))] with w hw
    exact if_pos hw
  have hGr : ∀ s > c + δ, G =ᶠ[𝓝 (s : ℂ)] E' := fun s hs => by
    filter_upwards [Complex.continuous_re.continuousAt.eventually
      (show ∀ᶠ x in 𝓝 (s : ℂ).re, c + δ < x from eventually_gt_nhds (by simpa using hs))] with w hw
    show (if w.re < c - δ then E w else if c + δ < w.re then E' w else E' (m w)) = _
    rw [if_neg (by linarith), if_pos hw]
  refine ⟨G, fun s hs => ?_, hGl a (by linarith [hδρ.2.2.1]), hGr b (by linarith [hδρ.2.2.2])⟩
  rcases lt_or_ge s (c - δ) with h1 | h1
  · exact (h s ⟨hs.1, by linarith⟩).congr (hGl s h1)
  rcases lt_or_ge (c + δ) s with h2 | h2
  · exact (h' s ⟨by linarith, hs.2⟩).congr (hGr s h2)
  have hsc : dist (s : ℂ) c < ρ := by
    rw [Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq]
    exact (abs_le.2 ⟨by linarith, by linarith⟩ : |s - c| ≤ δ).trans_lt (by linarith [hδρ.1])
  have hsc' : dist s c < ρ' := by
    rw [Real.dist_eq]
    exact (abs_le.2 ⟨by linarith, by linarith⟩ : |s - c| ≤ δ).trans_lt (by linarith [hδρ.2.1])
  have hev : ∀ᶠ w : ℂ in 𝓝 (s : ℂ), dist w (c : ℂ) < ρ := Metric.isOpen_ball.mem_nhds hsc
  have hev' : ∀ᶠ t : ℝ in 𝓝 s, dist t c < ρ' := Metric.isOpen_ball.mem_nhds hsc'
  have hGm : G =ᶠ[𝓝 (s : ℂ)] fun w => E' (m w) := by
    filter_upwards [hev] with w hw
    show (if w.re < c - δ then E w else if c + δ < w.re then E' w else E' (m w)) = _
    split_ifs with h3 h4
    · have e : l w.re = 1 := Real.smoothTransition.one_of_one_le (by
        rw [le_div_iff₀ hδ0]; linarith)
      simp only [m, e, Complex.ofReal_one, one_mul, sub_self, zero_mul, add_zero]
      exact (hball hw).2.2.1.symm
    · have e : l w.re = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le)
      simp only [m, e, Complex.ofReal_zero, zero_mul, sub_zero, one_mul, zero_add]
    · rfl
  have hms : ∀ᶠ t : ℝ in 𝓝 s, m t = t := by
    filter_upwards [hev'] with t ht
    simp only [m, (hball' ht).1]
    ring
  have hmd : ∀ᶠ w in 𝓝 (s : ℂ), ContDiffAt ℝ ∞ m w := by
    filter_upwards [hev] with w hw
    have hlw : ContDiffAt ℝ ∞ (fun w : ℂ => (l w.re : ℂ)) w :=
      (Complex.ofRealCLM.contDiff.comp (hl.comp Complex.reCLM.contDiff)).contDiffAt
    exact (hlw.mul (hball hw).1).add ((contDiffAt_const.sub hlw).mul contDiffAt_id)
  have hm0 := hms.self_of_nhds
  have hnear : ∀ᶠ w : ℂ in 𝓝 (s : ℂ), dist (m w) (c : ℂ) < ρ :=
    hmd.self_of_nhds.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (hm0.symm ▸ hsc))
  refine IsStripAt.congr ⟨?_, ?_, ?_⟩ hGm
  · filter_upwards [hmd, hnear] with w h3 h4
    exact (hball h4).2.2.2.1.comp w h3.contMDiffAt
  · have h3 := det_mfderiv_comp (g := E') (f := m) (x := (s : ℂ))
      (((hm0.symm ▸ (hball hsc).2.2.2.1 : ContMDiffAt _ _ _ E' (m s))).mdifferentiableAt (by simp))
      (hmd.self_of_nhds.contMDiffAt.mdifferentiableAt (by simp))
    rw [hm0, mfderiv_eq_fderiv] at h3
    refine lt_of_lt_of_eq (mul_pos (hball hsc).2.2.2.2 (det_fderiv_mix_pos
      ((hball hsc).1.differentiableAt (by simp)) (hl.differentiable (by simp) s)
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ ?_ (hball hsc).2.1)) h3.symm
    filter_upwards [hev'] with t ht using (hball' ht).1
  · filter_upwards [hms, hev'] with t h3 h4
    rw [h3]
    exact (hball' h4).2

/-- A regular curve has a strip at each parameter. -/
theorem exists_isStripAt (hγ : ∀ᶠ t in 𝓝 s, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ t)
    (hd : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ s ≠ 0) : ∃ E, IsStripAt γ E s := by
  have := SmoothEmbedding.isManifold_real S
  set φ := chartAt ℂ (γ s)
  have hs : γ s ∈ φ.source := mem_chart_source ℂ (γ s)
  have hφ : ∀ y ∈ φ.source, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ y := fun y hy =>
    contMDiffOn_chart.contMDiffAt (φ.open_source.mem_nhds hy)
  have hφ' : ∀ z ∈ φ.target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm z := fun z hz =>
    contMDiffOn_chart_symm.contMDiffAt (φ.open_target.mem_nhds hz)
  let c : ℝ → ℂ := fun t => φ (γ t)
  have hsrc : ∀ᶠ t in 𝓝 s, γ t ∈ φ.source :=
    hγ.self_of_nhds.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hs)
  have hc : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ ∞ c t := by
    filter_upwards [hγ, hsrc] with t h1 h2
    exact contMDiffAt_iff_contDiffAt.1 ((hφ _ h2).comp t h1)
  set d := deriv c s
  have hd0 : d ≠ 0 := fun h0 => by
    refine SmoothEmbedding.mfderiv_comp_ne_zero_of_injective (f := φ) (γ := γ)
      ((hφ _ hs).mdifferentiableAt (by simp)) (hγ.self_of_nhds.mdifferentiableAt (by simp))
      ((fun (L : ℂ →L[ℝ] ℂ) (h : L.det ≠ 0) =>
        (L.toContinuousLinearEquivOfDetNeZero h).injective) _
      (det_mfderiv_chartAt_pos hs).ne') hd ?_
    rw [mfderiv_eq_fderiv]
    refine ContinuousLinearMap.ext_ring ?_
    rw [fderiv_apply_one_eq_deriv]
    exact h0
  let L : ℂ → ℂ := fun w => c w.re + (w.im : ℂ) * (Complex.I * d)
  have hL : ∀ᶠ w in 𝓝 (s : ℂ), ContDiffAt ℝ ∞ L w := by
    filter_upwards [(Complex.continuous_re.tendsto' (s : ℂ) s rfl).eventually hc] with w hw
    exact (hw.comp w Complex.reCLM.contDiff.contDiffAt).add
      ((Complex.ofRealCLM.comp Complex.imCLM).contDiff.contDiffAt.mul contDiffAt_const)
  have hLs : L s = φ (γ s) := by simp [L, c]
  have hLd : HasFDerivAt L (((ContinuousLinearMap.id ℂ ℂ).smulRight d).restrictScalars ℝ)
      (s : ℂ) := by
    have h1 := HasFDerivAt.comp (s : ℂ) (g := c) (f := Complex.reCLM)
      (hc.self_of_nhds.differentiableAt (by simp)).hasDerivAt.hasFDerivAt Complex.reCLM.hasFDerivAt
    have h2 := ((Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt (x := (s : ℂ))).mul_const
      (Complex.I * d)
    refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have h3 := congrArg (· * d) (Complex.re_add_im v)
    simp only [add_mul, mul_assoc] at h3
    simpa [mul_comm, mul_left_comm] using h3
  refine ⟨fun w => φ.symm (L w), ?_, ?_, ?_⟩
  · filter_upwards [hL, hL.self_of_nhds.continuousAt.preimage_mem_nhds
      (φ.open_target.mem_nhds (hLs ▸ φ.map_source hs))] with w h1 h2
    exact (hφ' _ h2).comp w h1.contMDiffAt
  · have h1 := det_mfderiv_comp (g := φ.symm) (f := L) (x := (s : ℂ))
      ((hφ' _ (hLs ▸ φ.map_source hs)).mdifferentiableAt (by simp))
      (hL.self_of_nhds.contMDiffAt.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv (f := L), hLd.fderiv] at h1
    exact lt_of_lt_of_eq (mul_pos (det_mfderiv_chartAt_symm_pos (hLs ▸ φ.map_source hs))
      (det_restrictScalars_pos _ (by simpa using hd0))) h1.symm
  · filter_upwards [hsrc] with t ht
    simp [L, c, φ.left_inv ht]

/-- **Strips with given ends.** -/
theorem exists_strip {a b : ℝ} (hab : a < b) (hγ : ∀ s ∈ Icc a b, ∃ E, IsStripAt γ E s)
    {E₀ E₁ : ℂ → S} (h₀ : IsStripAt γ E₀ a) (h₁ : IsStripAt γ E₁ b) :
    ∃ E : ℂ → S, (∀ s ∈ Icc a b, IsStripAt γ E s) ∧ E =ᶠ[𝓝 (a : ℂ)] E₀ ∧
      E =ᶠ[𝓝 (b : ℂ)] E₁ := by
  choose F hF using fun s : Icc a b => hγ s s.2
  obtain ⟨t, ht0, htm, ⟨m, hm⟩, htc⟩ := exists_monotone_Icc_subset_open_cover_Icc hab.le
    (c := fun s : Icc a b => {u : Icc a b | ∀ᶠ v in 𝓝 (u : ℝ), IsStripAt γ (F s) v})
    (fun s => (isOpen_setOfPred_eventually_nhds (p := fun v => IsStripAt γ (F s) v)).preimage
      continuous_subtype_val) fun s _ => mem_iUnion.2 ⟨s, (hF s).eventually⟩
  -- a strip up to each of the subdivision points
  have key : ∀ n, ∃ E : ℂ → S, (∀ s ∈ Icc a (t n : ℝ), IsStripAt γ E s) ∧
      E =ᶠ[𝓝 (a : ℂ)] E₀ := fun n => by
    induction n with
    | zero => exact ⟨E₀, fun s hs => le_antisymm (ht0 ▸ hs.2) hs.1 ▸ h₀, .rfl⟩
    | succ n ih =>
      obtain ⟨E, hE, hEa⟩ := ih
      rcases (htm n.le_succ).eq_or_lt with h | h
      · exact ⟨E, by rwa [← h], hEa⟩
      obtain ⟨i, hi⟩ := htc n
      obtain ⟨ε, hε, hεE⟩ := Metric.eventually_nhds_iff.1 (hE _ ⟨(t n).2.1, le_rfl⟩).eventually
      have h' : (t n : ℝ) < t (n + 1) := h
      obtain ⟨c, hc, hc'⟩ := exists_between (lt_min (lt_add_of_pos_right (t n : ℝ) hε) h')
      rw [lt_min_iff] at hc'
      have h1 : ∀ s ∈ Icc a c, IsStripAt γ E s := fun s hs => by
        rcases le_or_gt s (t n) with h1 | h1
        · exact hE s ⟨hs.1, h1⟩
        · exact hεE (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 h1)]; linarith [hs.2])
      have h2 : ∀ s ∈ Icc c (t (n + 1) : ℝ), IsStripAt γ (F i) s := fun s hs =>
        (@hi ⟨s, (t n).2.1.trans (hc.le.trans hs.1), hs.2.trans (t (n + 1)).2.2⟩
          ⟨hc.le.trans hs.1, hs.2⟩).self_of_nhds
      obtain ⟨G, hG, hGa, -⟩ := exists_strip_join ((t n).2.1.trans_lt hc) hc'.2 h1 h2
      exact ⟨G, hG, hGa.trans hEa⟩
  obtain ⟨E, hE, hEa⟩ := key m
  rw [hm m le_rfl] at hE
  obtain ⟨ε, hε, hεE⟩ := Metric.eventually_nhds_iff.1 h₁.eventually
  obtain ⟨c, hc, hc'⟩ := exists_between (max_lt (sub_lt_self b hε) hab)
  rw [max_lt_iff] at hc
  obtain ⟨G, hG, hGa, hGb⟩ := exists_strip_join (γ := γ) hc.2 hc'
    (fun s hs => hE s ⟨hs.1, hs.2.trans hc'.le⟩) fun s hs => hεE (y := s) (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs.2)]; linarith [hs.1])
  exact ⟨G, hG, hGa.trans hEa, hGb⟩

end FurtherProofs

end
