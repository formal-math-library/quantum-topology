/-
Stokes' theorem for a weighted two-form on a surface, in a chart that straightens two curves.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Plane

/-!
# Stokes' theorem near a crossing of two curves

Let `η` be a smooth one-form on a Riemann surface whose support is a compact subset of the domain
of a straightening chart, and let `f` be a function that is constant on the four quadrants of this
chart.  Then the integral of `f dη` is the sum of the integrals of `η` along the half axes,
weighted by the jumps of `f`.

## Main definitions

* `FurtherProofs.TautFoliation.chartArea c w κ`: the integral, in the chart at `c`, of the
  two-form `κ` with the weight `w`.
* `FurtherProofs.TautFoliation.straightForm p Ψ η`: the one-form `η` in the coordinates `Ψ`.

## Main result

* `FurtherProofs.TautFoliation.chartArea_extDeriv_eq`
-/

open MeasureTheory Set Filter Topology Metric Manifold FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation

/-- An alternating two-form on the plane, on the images of the basis. -/
theorem apply_map_eq_det_mul (α : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (L : ℂ →L[ℝ] ℂ) :
    α ![L 1, L Complex.I] = L.det * α ![1, Complex.I] := by
  set e := Complex.basisOneI
  have he : (e : Fin 2 → ℂ) = ![1, Complex.I] := Complex.coe_basisOneI
  have h1 : ∀ v, α v = α ![1, Complex.I] * e.det v := fun v => by
    have := congrArg (fun β : ℂ [⋀^Fin 2]→ₗ[ℝ] ℝ => β v) (α.toAlternatingMap.eq_smul_basis_det e)
    simpa [he] using this
  have h2 : ![L 1, L Complex.I] = (L : ℂ →ₗ[ℝ] ℂ) ∘ e := by
    rw [he]; ext i; fin_cases i <;> rfl
  rw [h1, h2, e.det_comp, e.det_self, mul_one, mul_comm]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The integral, in the chart at `c`, of the two-form `κ` with the weight `w`. -/
def chartArea (c : S) (w : S → ℝ) (κ : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 2]→L[ℝ] ℝ) : ℝ :=
  ∫ z in (chartAt ℂ c).target,
    w ((chartAt ℂ c).symm z) * formInChartB 𝓘(ℝ, ℂ) c κ z ![1, Complex.I]

/-- The one-form `η` in the coordinates `Ψ`, extended by zero from the unit disc. -/
def straightForm (p : S) (Ψ : OpenPartialHomeomorph S ℂ)
    (η : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ) : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
  (ball 0 1).indicator fun w =>
    (formInChartB 𝓘(ℝ, ℂ) p η (chartAt ℂ p (Ψ.symm w))).compContinuousLinearMap
      (fderiv ℝ (chartAt ℂ p ∘ Ψ.symm) w)

section

variable {p : S} {Ψ : OpenPartialHomeomorph S ℂ}
  {η : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The form in straightened coordinates is smooth on the disc. -/
theorem contDiffOn_straightForm (hΨ : IsStraightening ⊤ p Ψ) (hη : IsSmoothForm 𝓘(ℝ, ℂ) η) :
    ContDiffOn ℝ ∞ (straightForm p Ψ η) (ball 0 1) := by
  have hmaps : MapsTo (chartAt ℂ p ∘ Ψ.symm) (ball 0 1) (extChartAt 𝓘(ℝ, ℂ) p).target := by
    intro w hw
    simpa only [mfld_simps] using (chartAt ℂ p).map_source
      (hΨ.source_subset (Ψ.map_target (hΨ.target_eq ▸ hw)))
  have h1 := (hη p).comp hΨ.contDiffOn hmaps
  have h2 := hΨ.contDiffOn.fderiv_of_isOpen (m := ∞) isOpen_ball (by simp)
  refine (contDiff_alternating_compContinuousLinearMap.comp_contDiffOn (h1.prodMk h2)).congr ?_
  intro w hw
  exact indicator_of_mem hw _

variable (hΨ : IsStraightening ⊤ p Ψ) {K : Set S} (hK : IsCompact K) (hKΨ : K ⊆ Ψ.source)
  (h0 : ∀ x ∉ K, η x = 0)

include hΨ h0 in
/-- The form in straightened coordinates vanishes off the image of its support. -/
theorem straightForm_eq_zero {w : ℂ} (hw : w ∉ Ψ '' K) : straightForm p Ψ η w = 0 := by
  by_cases hb : w ∈ ball (0 : ℂ) 1
  · have hs : Ψ.symm w ∈ Ψ.source := Ψ.map_target (hΨ.target_eq ▸ hb)
    have hk : Ψ.symm w ∉ K := fun h => hw ⟨_, h, Ψ.right_inv (hΨ.target_eq ▸ hb)⟩
    rw [straightForm, indicator_of_mem hb, formInChartB]
    have : (extChartAt 𝓘(ℝ, ℂ) p).symm (chartAt ℂ p (Ψ.symm w)) = Ψ.symm w := by
      simpa only [mfld_simps] using (chartAt ℂ p).left_inv (hΨ.source_subset hs)
    rw [this, h0 _ hk]
    rfl
  · exact indicator_of_notMem hb _

include hΨ hK hKΨ h0

/-- The form in straightened coordinates has compact support. -/
theorem hasCompactSupport_straightForm : HasCompactSupport (straightForm p Ψ η) :=
  HasCompactSupport.intro (hK.image_of_continuousOn (Ψ.continuousOn.mono hKΨ))
    fun _ hw => straightForm_eq_zero hΨ h0 hw

/-- The form in straightened coordinates is smooth on the plane. -/
theorem contDiff_straightForm (hη : IsSmoothForm 𝓘(ℝ, ℂ) η) :
    ContDiff ℝ ∞ (straightForm p Ψ η) := by
  have hc := hK.image_of_continuousOn (Ψ.continuousOn.mono hKΨ)
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  by_cases hb : w ∈ ball (0 : ℂ) 1
  · exact (contDiffOn_straightForm hΨ hη).contDiffAt (isOpen_ball.mem_nhds hb)
  · have hw : w ∉ Ψ '' K := fun ⟨x, hx, h⟩ => hb (h ▸ hΨ.target_eq ▸ Ψ.map_source (hKΨ hx))
    refine (contDiffAt_const (c := (0 : ℂ [⋀^Fin 1]→L[ℝ] ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hw] with v hv
    exact straightForm_eq_zero hΨ h0 hv

/-- **Stokes' theorem in a straightening chart**: for a one-form `η` with compact support in the
domain and a function `f` with the values `g` on the quadrants, the integral of `f dη` is that
of `η` along the half axes, weighted by the jumps of `f` from the right to the left. -/
theorem chartArea_extDeriv_eq (hη : IsSmoothForm 𝓘(ℝ, ℂ) η) {f : S → ℝ}
    {g : SignType → SignType → ℝ} (hg : ∀ w ∈ ball (0 : ℂ) 1, w.re ≠ 0 → w.im ≠ 0 →
      f (Ψ.symm w) = g (SignType.sign w.re) (SignType.sign w.im)) :
    chartArea p f (extDeriv 𝓘(ℝ, ℂ) η) =
      (∫ t : ℝ, (g (SignType.sign t) 1 - g (SignType.sign t) (-1)) *
        straightForm p Ψ η t ![1]) +
      ∫ t : ℝ, (g (-1) (SignType.sign t) - g 1 (SignType.sign t)) *
        straightForm p Ψ η (t * Complex.I) ![Complex.I] := by
  rw [← integral_quadrant_mul_extDeriv
    ((contDiff_straightForm hΨ hK hKΨ h0 hη).of_le (by exact_mod_cast le_top))
    (hasCompactSupport_straightForm hΨ hK hKΨ h0)]
  set φ := chartAt ℂ p with hφ
  set Φ := φ ∘ Ψ.symm with hΦ
  set ν := straightForm p Ψ η with hν
  have hsrc : ∀ w ∈ ball (0 : ℂ) 1, Ψ.symm w ∈ φ.source := fun w hw =>
    hΨ.source_subset (Ψ.map_target (hΨ.target_eq ▸ hw))
  have hΦt : ∀ w ∈ ball (0 : ℂ) 1, Φ w ∈ φ.target := fun w hw => φ.map_source (hsrc w hw)
  have hφΦ : ∀ w ∈ ball (0 : ℂ) 1, φ.symm (Φ w) = Ψ.symm w := fun w hw =>
    φ.left_inv (hsrc w hw)
  have hΦd : ∀ w ∈ ball (0 : ℂ) 1, ContDiffAt ℝ ∞ Φ w := fun w hw =>
    hΨ.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hw)
  have hinj : InjOn Φ (ball 0 1) := fun v hv w hw h =>
    Ψ.symm.injOn (show v ∈ Ψ.target from hΨ.target_eq ▸ hv)
      (show w ∈ Ψ.target from hΨ.target_eq ▸ hw) (φ.injOn (hsrc v hv) (hsrc w hw) h)
  have hd0 : ∀ x ∉ K, extDeriv 𝓘(ℝ, ℂ) η x = 0 := by
    intro x hx
    have h1 : ∀ᶠ y in 𝓝 x, η y = ((0 : ℝ) • η) y := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      rw [h0 y hy, zero_smul]
      rfl
    rw [extDeriv_congr_of_eventuallyEq h1, Manifold.extDeriv_smul, zero_smul]
    rfl
  have hder : ∀ w ∈ ball (0 : ℂ) 1, _root_.extDeriv ν w ![1, Complex.I] =
      (fderiv ℝ Φ w).det * formInChartB 𝓘(ℝ, ℂ) p (extDeriv 𝓘(ℝ, ℂ) η) (Φ w) ![1, Complex.I] := by
    intro w hw
    have h1 : ν =ᶠ[𝓝 w] fun w => (formInChartB 𝓘(ℝ, ℂ) p η (Φ w)).compContinuousLinearMap
        (fderiv ℝ Φ w) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with v hv
      exact indicator_of_mem hv _
    have h2 : Φ w ∈ (extChartAt 𝓘(ℝ, ℂ) p).target := by simpa only [mfld_simps] using hΦt w hw
    have h3 : DifferentiableAt ℝ (formInChartB 𝓘(ℝ, ℂ) p η) (Φ w) := by
      have := hη.differentiableWithinAt_of_mem_target p h2
      simpa only [mfld_simps, differentiableWithinAt_univ] using this
    rw [h1.extDeriv_eq, _root_.extDeriv_pullback h3 (hΦd w hw)
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out),
      formInChart_extDeriv hη p h2, ← apply_map_eq_det_mul]
    simp only [mfld_simps, extDerivWithin_univ]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    ext i
    fin_cases i <;> rfl
  have hae : ∀ᵐ w : ℂ, w.re ≠ 0 ∧ w.im ≠ 0 := by
    have h : ∀ (L : ℂ →ₗ[ℝ] ℝ) (v : ℂ), L v ≠ 0 → ∀ᵐ w : ℂ, L w ≠ 0 := by
      intro L v hv
      exact measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_submodule volume (LinearMap.ker L)
        fun h => hv (LinearMap.mem_ker.1 (h ▸ Submodule.mem_top : v ∈ LinearMap.ker L)))
    exact (h Complex.reLm 1 (by simp)).and (h Complex.imLm Complex.I (by simp))
  have hA : chartArea p f (extDeriv 𝓘(ℝ, ℂ) η) = ∫ z in Φ '' ball 0 1,
      f (φ.symm z) * formInChartB 𝓘(ℝ, ℂ) p (extDeriv 𝓘(ℝ, ℂ) η) z ![1, Complex.I] := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero φ.open_target.measurableSet
      (image_subset_iff.2 hΦt) fun z hz => ?_
    have hx : φ.symm z ∉ K := fun h => hz.2 ⟨Ψ (φ.symm z), hΨ.target_eq ▸ Ψ.map_source (hKΨ h), by
      rw [hΦ, Function.comp_apply, Ψ.left_inv (hKΨ h), φ.right_inv hz.1]⟩
    have : formInChartB 𝓘(ℝ, ℂ) p (Manifold.extDeriv 𝓘(ℝ, ℂ) η) z = 0 := by
      have h1 : (extChartAt 𝓘(ℝ, ℂ) p).symm z = φ.symm z := by simp only [mfld_simps, φ]
      rw [formInChartB, h1, hd0 _ hx]
      rfl
    rw [this]
    simp
  have hB : ∀ w ∉ ball (0 : ℂ) 1, _root_.extDeriv ν w = 0 := by
    intro w hw
    have hw' : w ∉ Ψ '' K := fun ⟨x, hx, h⟩ => hw (h ▸ hΨ.target_eq ▸ Ψ.map_source (hKΨ hx))
    have h1 : ν =ᶠ[𝓝 w] (0 : ℝ) • ν := by
      filter_upwards [(hK.image_of_continuousOn
        (Ψ.continuousOn.mono hKΨ)).isClosed.isOpen_compl.mem_nhds hw'] with v hv
      rw [Pi.smul_apply, zero_smul]
      exact straightForm_eq_zero hΨ h0 hv
    rw [h1.extDeriv_eq, _root_.extDeriv_smul, zero_smul]
  have hC : ∫ z : ℂ, g (SignType.sign z.re) (SignType.sign z.im) *
      _root_.extDeriv ν z ![1, Complex.I] = ∫ z in ball (0 : ℂ) 1,
      g (SignType.sign z.re) (SignType.sign z.im) * _root_.extDeriv ν z ![1, Complex.I] :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by rw [hB w hw]; simp).symm
  rw [hA, integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
    (fun w hw => ((hΦd w hw).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) hinj, hC]
  refine setIntegral_congr_ae measurableSet_ball (hae.mono fun w hw hb => ?_)
  rw [hder w hb, hφΦ w hb, hg w hb hw.1 hw.2, abs_of_pos (hΨ.det_pos w hb), smul_eq_mul]
  ring

end

end FurtherProofs.TautFoliation
