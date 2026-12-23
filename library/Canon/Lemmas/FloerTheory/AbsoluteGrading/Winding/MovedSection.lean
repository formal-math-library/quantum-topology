/-
Quartic sections carried by diffeomorphisms of positive Jacobian.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.CircleTurning
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.FloerAnalysis.Stab.AppendPointSmooth

/-!
# Quartic sections carried by diffeomorphisms

A diffeomorphism of positive Jacobian has at each point a complex linear part of its derivative,
which has no zero.  It carries a section of the fourth power of the tangent lines by the fourth
power of this part.  The carried section is continuous where the section is, has the moved zeros,
and a moved curve turns against it as the curve against the section.

## Main definitions

* `FloerTheory.AbsoluteGrading.holFactor φ p`: the complex linear part of the derivative.
* `FloerTheory.AbsoluteGrading.moveSection φ σ`: the carried section.
* `FloerTheory.AbsoluteGrading.velocityQuotient φ c`: the turning of the velocity beside that part.

## Main results

* `FloerTheory.AbsoluteGrading.continuousOn_quarticComponent_moveSection`: it is continuous.
* `FloerTheory.AbsoluteGrading.circleTurning_moveSection`: **moved curves keep their turns.**
-/

noncomputable section

open Set Filter FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
  FloerAnalysis.Increment HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FloerTheory.AbsoluteGrading

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace T]
  [ChartedSpace ℂ T]

/-- The complex linear part of the derivative. -/
def holFactor (φ : S → T) (p : S) : ℂ :=
  clmHol (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p : ℂ →L[ℝ] ℂ)

/-- The section carried by a diffeomorphism. -/
def moveSection (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T) (σ : S → ℂ) (q : T) : ℂ :=
  holFactor φ (φ.symm q) ^ 4 * σ (φ.symm q)

/-- The carried section at a moved point. -/
theorem moveSection_apply (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T) (σ : S → ℂ) (p : S) :
    moveSection φ σ (φ p) = holFactor φ p ^ 4 * σ p := by
  rw [moveSection, φ.symm_apply_apply]

/-- A linear map of positive determinant has a non-zero complex linear part. -/
theorem clmHol_ne_zero {L : ℂ →L[ℝ] ℂ} (h : 0 < L.det) : clmHol L ≠ 0 := fun e => by
  rw [clm_det, e, map_zero] at h
  linarith [Complex.normSq_nonneg (clmAnti L)]

/-- A linear map of positive determinant turns every vector by less than a quarter from its
complex linear part. -/
theorem re_apply_div_clmHol_pos {L : ℂ →L[ℝ] ℂ} (h : 0 < L.det) {v : ℂ} (hv : v ≠ 0) :
    0 < (L v / (clmHol L * v)).re := by
  have hα := clmHol_ne_zero h
  rw [clm_apply L v, add_div, div_self (mul_ne_zero hα hv), Complex.add_re, Complex.one_re]
  have hlt : ‖clmAnti L * conj v / (clmHol L * v)‖ < 1 := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_conj,
      mul_div_mul_right _ _ (norm_ne_zero_iff.2 hv), div_lt_one (norm_pos_iff.2 hα)]
    rw [clm_det, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
  linarith [(abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hlt)).1]

/-- Multiplications before and after multiply the complex linear part. -/
theorem clmHol_comp_mul (a b : ℂ) (L : ℂ →L[ℝ] ℂ) :
    clmHol (((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).comp
      (L.comp ((ContinuousLinearMap.toSpanSingleton ℂ b).restrictScalars ℝ))) =
        a * clmHol L * b := by
  simp only [clmHol, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, one_mul]
  rw [clm_apply L b, clm_apply L (Complex.I * b), clm_apply L 1, clm_apply L Complex.I, map_one,
    map_mul, Complex.conj_I]
  linear_combination ((clmAnti L * conj b - clmHol L * b) * a / 2 -
    (clmAnti L - clmHol L) * a * b / 2) * Complex.I_mul_I

variable [RiemannSurface S] [RiemannSurface T]

omit [RiemannSurface S] [RiemannSurface T] in
/-- The derivative is that of the map read in the charts at the point and at its image. -/
theorem hasFDerivAt_inCharts {φ : S → T} {p : S}
    (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p) :
    HasFDerivAt (chartAt ℂ (φ p) ∘ φ ∘ (chartAt ℂ p).symm)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p : ℂ →L[ℝ] ℂ) (chartAt ℂ p p) := by
  have h := hφ.hasMFDerivAt.2
  simp [writtenInExtChartAt] at h
  exact hasFDerivWithinAt_univ.1 h

/-- The derivative of the map read in any two charts. -/
theorem hasFDerivAt_readIn {φ : S → T} (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ)
    {ψ : OpenPartialHomeomorph S ℂ} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    {χ : OpenPartialHomeomorph T ℂ} (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T) {p : S}
    (hp : p ∈ ψ.source) (hq : φ p ∈ χ.source) :
    HasFDerivAt (χ ∘ φ ∘ ψ.symm) (((ContinuousLinearMap.toSpanSingleton ℂ
      (deriv (χ ∘ (chartAt ℂ (φ p)).symm) (chartAt ℂ (φ p) (φ p)))).restrictScalars ℝ).comp
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p : ℂ →L[ℝ] ℂ).comp ((ContinuousLinearMap.toSpanSingleton ℂ
          (deriv (chartAt ℂ p ∘ ψ.symm) (ψ p))).restrictScalars ℝ))) (ψ p) := by
  set c := chartAt ℂ p
  set c' := chartAt ℂ (φ p)
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
  have hc' := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (φ p)
  have hcp : (c ∘ ψ.symm) (ψ p) = c p := by simp [ψ.left_inv hp]
  have hc'p : (c' ∘ φ ∘ c.symm) (c p) = c' (φ p) := by
    simp [c, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
  have h1 := ((ChartChange.hasStrictDerivAt hψ hc hp
    (mem_chart_source ℂ p)).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have h2 := hasFDerivAt_inCharts (hφ.mdifferentiable (by simp) p)
  have h3 := ((ChartChange.hasStrictDerivAt hc' hχ (mem_chart_source ℂ _)
    hq).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have h2' : HasFDerivAt (c' ∘ φ ∘ c.symm)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p : ℂ →L[ℝ] ℂ) ((c ∘ ψ.symm) (ψ p)) := by
    rw [hcp]; exact h2
  have h3' : HasFDerivAt (χ ∘ c'.symm) ((ContinuousLinearMap.toSpanSingleton ℂ
      (deriv (χ ∘ c'.symm) (c' (φ p)))).restrictScalars ℝ)
      (((c' ∘ φ ∘ c.symm) ∘ c ∘ ψ.symm) (ψ p)) := by
    rw [Function.comp_apply, hcp, hc'p]; exact h3
  refine (h3'.comp (ψ p) (h2'.comp (ψ p) h1)).congr_of_eventuallyEq ?_
  have hm1 : ∀ᶠ z in 𝓝 (ψ p), ψ.symm z ∈ c.source :=
    (ψ.continuousAt_symm (ψ.map_source hp)).preimage_mem_nhds
      (c.open_source.mem_nhds (by rw [ψ.left_inv hp]; exact mem_chart_source ℂ p))
  have hm2 : ∀ᶠ z in 𝓝 (ψ p), φ (ψ.symm z) ∈ c'.source :=
    (hφ.continuous.continuousAt.comp (ψ.continuousAt_symm (ψ.map_source hp))).preimage_mem_nhds
      (c'.open_source.mem_nhds (by
        simp only [Function.comp_apply, ψ.left_inv hp]; exact mem_chart_source ℂ (φ p)))
  filter_upwards [hm1, hm2] with z h₁ h₂
  simp [c.left_inv h₁, c'.left_inv h₂]

/-- The complex linear part of the map read in two charts. -/
theorem clmHol_fderiv_readIn {φ : S → T} (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ)
    {ψ : OpenPartialHomeomorph S ℂ} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    {χ : OpenPartialHomeomorph T ℂ} (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T) {p : S}
    (hp : p ∈ ψ.source) (hq : φ p ∈ χ.source) :
    clmHol (fderiv ℝ (χ ∘ φ ∘ ψ.symm) (ψ p)) *
        deriv (ψ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) =
      deriv (χ ∘ (chartAt ℂ (φ p)).symm) (chartAt ℂ (φ p) (φ p)) * holFactor φ p := by
  rw [(hasFDerivAt_readIn hφ hψ hχ hp hq).fderiv]
  refine (congrArg (· * _) (clmHol_comp_mul _ _ _)).trans ?_
  rw [holFactor, mul_assoc,
    mul_comm (deriv (chartAt ℂ p ∘ ψ.symm) (ψ p)),
    mul_comm (deriv (ψ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)),
    ChartChange.deriv_mul_deriv (IsManifold.chart_mem_maximalAtlas p) hψ
      (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source ℂ p) hp (mem_chart_source ℂ p),
    ChartChange.deriv_self (mem_chart_source ℂ p), mul_one]

omit [RiemannSurface T] in
/-- The complex linear part in two charts is continuous. -/
theorem continuousAt_clmHol_readIn {φ : S → T} (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ)
    {χ : OpenPartialHomeomorph T ℂ} (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T) {x : S}
    (hx : φ x ∈ χ.source) :
    ContinuousAt (fun p => clmHol (fderiv ℝ (χ ∘ φ ∘ (chartAt ℂ x).symm) (chartAt ℂ x p))) x := by
  set c := chartAt ℂ x
  have hχ' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ χ (φ x) :=
    contMDiffAt_of_mem_maximalAtlas (mem_maximalAtlas_real hχ) hx
  have hc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm (c x) :=
    contMDiffAt_symm_of_mem_maximalAtlas
      (mem_maximalAtlas_real (IsManifold.chart_mem_maximalAtlas x))
      (c.map_source (mem_chart_source ℂ x))
  have hcx : c.symm (c x) = x := c.left_inv (mem_chart_source ℂ x)
  have h : ContDiffAt ℝ ∞ (χ ∘ φ ∘ c.symm) (c x) :=
    contMDiffAt_iff_contDiffAt.1 (hχ'.comp_of_eq (hφ.contMDiffAt.comp _ hc)
      (by rw [Function.comp_apply, hcx]))
  have hd : ContinuousAt (fderiv ℝ (χ ∘ φ ∘ c.symm)) (c x) :=
    (h.fderiv_right (m := 0) (by simp)).continuousAt
  have hH : Continuous fun L : ℂ →L[ℝ] ℂ => clmHol L := by
    unfold clmHol
    fun_prop
  exact (hH.continuousAt.comp hd).comp (c.continuousAt (mem_chart_source ℂ x))

omit [RiemannSurface S] [RiemannSurface T] in
/-- The complex linear part of a diffeomorphism of positive Jacobian has no zero. -/
theorem holFactor_ne_zero {φ : S → T} {p : S}
    (h : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p : ℂ →L[ℝ] ℂ).det) : holFactor φ p ≠ 0 :=
  clmHol_ne_zero h

variable (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T) {σ : S → ℂ} {c : Circle → S}

/-- **The carried section is continuous.** -/
theorem continuousOn_quarticComponent_moveSection
    (hσ : ∀ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ χ) χ.source)
    {χ : OpenPartialHomeomorph T ℂ} (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T) :
    ContinuousOn (quarticComponent (moveSection φ σ) χ) χ.source := by
  intro q hq
  obtain ⟨x, rfl⟩ := φ.surjective q
  refine ContinuousAt.continuousWithinAt ?_
  set c := chartAt ℂ x
  have hm := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
  have h : ContinuousAt (fun p => clmHol (fderiv ℝ (χ ∘ φ ∘ c.symm) (c p)) ^ 4 *
      quarticComponent σ c p) x :=
    ((continuousAt_clmHol_readIn φ.contMDiff hχ hq).pow 4).mul
      ((hσ _ hm).continuousAt (c.open_source.mem_nhds (mem_chart_source ℂ x)))
  rw [← φ.symm_apply_apply x] at h
  refine (h.comp φ.symm.continuous.continuousAt).congr ?_
  have hnear : ∀ᶠ y in 𝓝 (φ x), y ∈ χ.source ∧ φ.symm y ∈ c.source :=
    (Filter.Eventually.and (χ.open_source.mem_nhds hq)
      (φ.symm.continuous.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds
        (by rw [φ.symm_apply_apply]; exact mem_chart_source ℂ x))))
  filter_upwards [hnear] with y ⟨hy, hy'⟩
  have e := clmHol_fderiv_readIn φ.contMDiff hm hχ hy' (by rwa [φ.apply_symm_apply])
  rw [φ.apply_symm_apply] at e
  simp only [Function.comp_apply, quarticComponent, moveSection, ← mul_assoc, ← mul_pow]
  rw [e]

variable (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p : ℂ →L[ℝ] ℂ).det)

include hdet in
omit [RiemannSurface S] [RiemannSurface T] in
/-- The zeros are the moved zeros. -/
theorem moveSection_eq_zero_iff (p : S) : moveSection φ σ (φ p) = 0 ↔ σ p = 0 := by
  rw [moveSection_apply, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (holFactor_ne_zero (hdet p)))]

/-- The velocity of a moved curve over the complex linear part applied to the velocity of the
curve. -/
def velocityQuotient (φ : S → T) (c : Circle → S) (t : Circle) : ℂ :=
  velocity (φ ∘ c) t / (holFactor φ (c t) * velocity c t)

include hdet in
omit [RiemannSurface S] [RiemannSurface T] in
/-- The quotient lies in the right half plane. -/
theorem re_velocityQuotient_pos (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hv : ∀ t, velocity c t ≠ 0) (t : Circle) : 0 < (velocityQuotient φ c t).re := by
  rw [velocityQuotient, MOV.velocity_comp hc φ.contMDiff]
  exact re_apply_div_clmHol_pos (hdet _) (hv t)

include hdet in
/-- The quotient is continuous. -/
theorem continuous_velocityQuotient (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hv : ∀ t, velocity c t ≠ 0) : Continuous (velocityQuotient φ c) := by
  have hc1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ) :=
    (hc.comp contMDiff_circleExp).of_le (by simp)
  have hc1' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => (φ ∘ c) (Circle.exp θ) :=
    ((φ.contMDiff.comp hc).comp contMDiff_circleExp).of_le (by simp)
  refine continuous_iff_continuousAt.2 fun t => ?_
  set x := c t
  have hm := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
  have hm' := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (φ x)
  have hs := mem_chart_source ℂ x
  have hs' := mem_chart_source ℂ (φ x)
  have hcc : Continuous c := hc.continuous
  have hden : clmHol (fderiv ℝ (chartAt ℂ (φ x) ∘ φ ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) *
      coordVelocity c x t ≠ 0 := by
    rw [coordVelocity_eq hc1 hs, component, ← mul_assoc,
      clmHol_fderiv_readIn φ.contMDiff hm hm' hs hs']
    exact mul_ne_zero (mul_ne_zero
      (ChartChange.deriv_ne_zero hm' hm' hs' hs') (holFactor_ne_zero (hdet x))) (hv t)
  refine ((continuousAt_coordVelocity hc1' (x := φ x) (s := t) hs').div
    (((continuousAt_clmHol_readIn φ.contMDiff hm' hs').comp hcc.continuousAt).mul
      (continuousAt_coordVelocity hc1 hs)) hden).congr ?_
  filter_upwards [hcc.continuousAt.preimage_mem_nhds
      ((chartAt ℂ x).open_source.mem_nhds hs),
    (φ.continuous.comp hcc).continuousAt.preimage_mem_nhds
      ((chartAt ℂ (φ x)).open_source.mem_nhds hs')] with s hsx hsy
  simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply, velocityQuotient,
    coordVelocity_eq hc1' (show (φ ∘ c) s ∈ (chartAt ℂ (φ x)).source from hsy),
    coordVelocity_eq hc1 hsx, component, ← mul_assoc,
    clmHol_fderiv_readIn φ.contMDiff hm hm' hsx hsy]
  rw [mul_assoc]
  exact mul_div_mul_left _ _ (ChartChange.deriv_ne_zero
    (IsManifold.chart_mem_maximalAtlas _) hm' (mem_chart_source ℂ _) hsy)

include hdet in
/-- **A moved curve keeps its turns** against the carried section. -/
theorem circleTurning_moveSection
    (hσ : ∀ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ χ) χ.source)
    (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hv : ∀ t, velocity c t ≠ 0) (hσ0 : ∀ t, σ (c t) ≠ 0) :
    circleTurning (moveSection φ σ) (φ ∘ c) = circleTurning σ c := by
  set w := velocityQuotient φ c with hw
  have hwre : ∀ t, 0 < (w t).re := re_velocityQuotient_pos φ hdet hc hv
  have hwc : Continuous w := continuous_velocityQuotient φ hdet hc hv
  have hw0 : ∀ t, w t ≠ 0 := fun t e => (hwre t).ne' (by rw [e, Complex.zero_re])
  have hc1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ) :=
    (hc.comp contMDiff_circleExp).of_le (by simp)
  have h : velocityRatio (moveSection φ σ) (φ ∘ c) = velocityRatio σ c * (w * w * (w * w)) :=
    funext fun t => by
      have := hv t
      have := holFactor_ne_zero (hdet (c t))
      simp only [velocityRatio, Function.comp_apply, Pi.mul_apply, moveSection_apply, hw,
        velocityQuotient]
      field_simp
  rw [circleTurning, circleTurning, h, loopTurns_mul (continuous_velocityRatio hσ hc1 hσ0)
      (velocityRatio_ne_zero hv hσ0) ((hwc.mul hwc).mul (hwc.mul hwc))
      (fun t => mul_ne_zero (mul_ne_zero (hw0 t) (hw0 t)) (mul_ne_zero (hw0 t) (hw0 t))),
    loopTurns_mul (hwc.mul hwc) (fun t => mul_ne_zero (hw0 t) (hw0 t)) (hwc.mul hwc)
      (fun t => mul_ne_zero (hw0 t) (hw0 t)), loopTurns_mul hwc hw0 hwc hw0,
    loopTurns_eq_zero_of_re_pos hwc hwre]
  simp

end FloerTheory.AbsoluteGrading
