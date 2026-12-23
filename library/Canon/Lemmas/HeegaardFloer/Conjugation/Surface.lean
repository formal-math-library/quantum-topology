/-
Antiholomorphic homeomorphisms of Riemann surfaces in holomorphic charts.
-/
import Canon.HeegaardFloer.Conjugation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Antiholomorphic homeomorphisms

An antiholomorphic homeomorphism of Riemann surfaces with injective differentials, followed by
a holomorphic chart and complex conjugation, is a holomorphic chart.  So its inverse is
antiholomorphic too.

## Main results

* `HeegaardFloer.Conjugation.antiChart_mem_maximalAtlas`: the pulled back conjugate chart.
* `HeegaardFloer.Conjugation.IsAntiBiholomorphic.symm`: the inverse is antiholomorphic.
-/

open Set Topology
open scoped Manifold ContDiff ComplexConjugate

namespace HeegaardFloer
namespace Conjugation

section Restrict

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {Y Z : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [TopologicalSpace Z]
  [ChartedSpace F Z]

/-- The differential of a holomorphic map for the underlying real structures is its complex
differential. -/
theorem hasMFDerivAt_real {f : Y → Z} {y : Y} (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) f y) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, F) f y
      ((mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f y : E →L[ℂ] F).restrictScalars ℝ : E →L[ℝ] F) :=
  have h := hf.hasMFDerivAt
  ⟨h.1, HasFDerivWithinAt.restrictScalars (𝕜' := ℂ) ℝ h.2⟩

end Restrict

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S']

/-- Complex conjugation as an open partial homeomorphism of the plane. -/
noncomputable def conjChart : OpenPartialHomeomorph ℂ ℂ :=
  Complex.conjCLE.toHomeomorph.toOpenPartialHomeomorph

/-- The conjugate chart is complex conjugation. -/
@[simp] theorem conjChart_apply (z : ℂ) : conjChart z = conj z := rfl

/-- The inverse of the conjugate chart is complex conjugation. -/
@[simp] theorem conjChart_symm_apply (z : ℂ) : conjChart.symm z = conj z := rfl

/-- The chart `p ↦ conj (ψ (h p))` pulled back by a homeomorphism. -/
noncomputable def antiChart (h : S ≃ₜ S') (ψ : OpenPartialHomeomorph S' ℂ) :
    OpenPartialHomeomorph S ℂ :=
  (h.toOpenPartialHomeomorph ≫ₕ ψ) ≫ₕ conjChart

omit [ChartedSpace ℂ S] [ChartedSpace ℂ S'] in
/-- The values of the pulled back conjugate chart. -/
@[simp] theorem antiChart_apply (h : S ≃ₜ S') (ψ : OpenPartialHomeomorph S' ℂ) (p : S) :
    antiChart h ψ p = conj (ψ (h p)) := rfl

omit [ChartedSpace ℂ S] [ChartedSpace ℂ S'] in
/-- The values of the inverse of the pulled back conjugate chart. -/
@[simp] theorem antiChart_symm_apply (h : S ≃ₜ S') (ψ : OpenPartialHomeomorph S' ℂ) (z : ℂ) :
    (antiChart h ψ).symm z = h.symm (ψ.symm (conj z)) := rfl

omit [ChartedSpace ℂ S] [ChartedSpace ℂ S'] in
/-- The domain of the pulled back conjugate chart. -/
theorem antiChart_source (h : S ≃ₜ S') (ψ : OpenPartialHomeomorph S' ℂ) :
    (antiChart h ψ).source = h ⁻¹' ψ.source := by
  simp [antiChart, conjChart]

/-- The differential of a map of surfaces at a point, as a real linear endomorphism of the
plane. -/
noncomputable def surfaceDeriv (h : S → S') (p : S) : ℂ →L[ℝ] ℂ :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p

/-- The differential of an antiholomorphic map is conjugation followed by multiplication with a
complex number. -/
theorem mfderiv_apply_eq {h : S → S'} (hh : IsAntiholomorphic h) (p : S) (v : ℂ) :
    surfaceDeriv h p v = conj v * surfaceDeriv h p 1 := by
  set D : ℂ →L[ℝ] ℂ := surfaceDeriv h p
  have hI : D Complex.I = -(Complex.I * D 1) := by
    have h1 : D (Complex.I * 1) = -(Complex.I * D 1) := hh.2 p 1
    rwa [mul_one] at h1
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  show D v = conj v * D 1
  conv_lhs => rw [hv, map_add, map_smul, map_smul, hI]
  simp only [Complex.real_smul]
  rw [show (conj v : ℂ) = (v.re : ℂ) - v.im * Complex.I from
    Complex.ext (by simp) (by simp)]
  ring

/-- An antiholomorphic homeomorphism of Riemann surfaces with antiholomorphic inverse. -/
structure IsAntiBiholomorphic (h : S ≃ₜ S') : Prop where
  /-- The map is antiholomorphic. -/
  apply : IsAntiholomorphic h
  /-- Its differentials are injective. -/
  injective_mfderiv : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p)

variable [RiemannSurface S] [RiemannSurface S'] {h : S ≃ₜ S'}

omit [RiemannSurface S] [RiemannSurface S'] in
/-- In a chart of the source the pulled back conjugate chart is holomorphic, with a derivative
that is not zero. -/
theorem differentiableAt_antiChart_comp_symm (hh : IsAntiBiholomorphic h)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    {ψ : OpenPartialHomeomorph S' ℂ} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S') {z : ℂ}
    (hz : z ∈ (φ.symm ≫ₕ antiChart h ψ).source) :
    DifferentiableAt ℂ (φ.symm ≫ₕ antiChart h ψ) z ∧ deriv (φ.symm ≫ₕ antiChart h ψ) z ≠ 0 := by
  obtain ⟨hz1, hz2⟩ := hz
  have hp : h (φ.symm z) ∈ ψ.source := by
    have h2 : φ.symm z ∈ (antiChart h ψ).source := hz2
    rwa [antiChart_source] at h2
  have dφ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ.symm z :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds hz1)).mdifferentiableAt (by simp)
  have dψ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ (h (φ.symm z)) :=
    ((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt
      (ψ.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  set A : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm z
  set B : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) ψ (h (φ.symm z))
  set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (φ.symm z)
  have dh : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (φ.symm z) D :=
    ((hh.apply.1 (φ.symm z)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hcomp := ((hasMFDerivAt_real dψ).comp (φ.symm z) dh).comp z (hasMFDerivAt_real dφ)
  have hG : HasFDerivAt (φ.symm ≫ₕ antiChart h ψ)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
        (((B.restrictScalars ℝ).comp D).comp (A.restrictScalars ℝ))) z :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt).comp z
      (hasMFDerivAt_iff_hasFDerivAt.1 hcomp)
  set L : ℂ →L[ℝ] ℂ := (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
    (((B.restrictScalars ℝ).comp D).comp (A.restrictScalars ℝ)) with hL
  have hD : ∀ v, D v = conj v * D 1 := mfderiv_apply_eq hh.apply (φ.symm z)
  have hAv : ∀ v, A v = v * A 1 := fun v => by
    rw [show A v = A (v • (1 : ℂ)) by simp, map_smul, smul_eq_mul]
  have hBv : ∀ v, B v = v * B 1 := fun v => by
    rw [show B v = B (v • (1 : ℂ)) by simp, map_smul, smul_eq_mul]
  have hLv : ∀ v, L v = v * L 1 := fun v => by
    simp only [hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
    rw [hAv v, hD (v * A 1), hD (A 1), hBv (conj (v * A 1) * D 1), hBv (conj (A 1) * D 1)]
    simp [map_mul, mul_comm, mul_left_comm]
  have h2 : L Complex.I = Complex.I • L 1 := by rw [hLv Complex.I, smul_eq_mul]
  have hC := hG.complexOfReal_hasFDerivAt h2
  refine ⟨hC.differentiableAt, ?_⟩
  rw [← fderiv_apply_one_eq_deriv, hC.fderiv]
  show L 1 ≠ 0
  have hmφ : φ.symm.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
    ⟨(contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
      (contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩
  have hmψ : ψ.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp)⟩
  have hA1 : A 1 ≠ 0 := fun h0 =>
    one_ne_zero (α := ℂ) ((hmφ.mfderiv_injective hz1) (h0.trans (map_zero A).symm))
  have hB1 : B 1 ≠ 0 := fun h0 =>
    one_ne_zero (α := ℂ) ((hmψ.mfderiv_injective hp) (h0.trans (map_zero B).symm))
  intro h0
  simp only [hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearEquiv.coe_coe, EmbeddingLike.map_eq_zero_iff] at h0
  rw [hBv, mul_eq_zero] at h0
  have h3 : D (A 1) = 0 := h0.resolve_right hB1
  exact hA1 (hh.injective_mfderiv (φ.symm z) (h3.trans (map_zero D).symm))

omit [RiemannSurface S'] in
/-- An antiholomorphic homeomorphism followed by a chart and conjugation is a chart. -/
theorem antiChart_mem_maximalAtlas (hh : IsAntiBiholomorphic h) {ψ : OpenPartialHomeomorph S' ℂ}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S') :
    antiChart h ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := by
  have key : ∀ p : S,
      ContDiffOn ℂ ω ((chartAt ℂ p).symm ≫ₕ antiChart h ψ)
        ((chartAt ℂ p).symm ≫ₕ antiChart h ψ).source ∧
      ContDiffOn ℂ ω ((chartAt ℂ p).symm ≫ₕ antiChart h ψ).symm
        ((chartAt ℂ p).symm ≫ₕ antiChart h ψ).target := by
    intro p
    set G := (chartAt ℂ p).symm ≫ₕ antiChart h ψ with hG
    have hd : ∀ z ∈ G.source, DifferentiableAt ℂ G z ∧ deriv G z ≠ 0 := fun z hz =>
      differentiableAt_antiChart_comp_symm hh (IsManifold.chart_mem_maximalAtlas p) hψ hz
    refine ⟨DifferentiableOn.contDiffOn (fun z hz => (hd z hz).1.differentiableWithinAt)
      G.open_source, DifferentiableOn.contDiffOn (fun z hz => ?_) G.open_target⟩
    have h1 := hd _ (G.map_target hz)
    exact ((G.hasDerivAt_symm hz h1.2 h1.1.hasDerivAt).differentiableAt).differentiableWithinAt
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ (fun p hp => ?_) fun z hz => ?_
  · refine ContMDiffAt.contMDiffWithinAt ?_
    set φ := chartAt ℂ p
    have hmem : φ p ∈ (φ.symm ≫ₕ antiChart h ψ).source := by
      refine ⟨φ.map_source (mem_chart_source ℂ p), ?_⟩
      show φ.symm (φ p) ∈ (antiChart h ψ).source
      rwa [φ.left_inv (mem_chart_source ℂ p)]
    have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (φ.symm ≫ₕ antiChart h ψ) (φ p) :=
      contMDiffAt_iff_contDiffAt.2 ((key p).1.contDiffAt
        ((φ.symm ≫ₕ antiChart h ψ).open_source.mem_nhds hmem))
    refine (h1.comp p ((contMDiffOn_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas p)).contMDiffAt
      (φ.open_source.mem_nhds (mem_chart_source ℂ p)))).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds (mem_chart_source ℂ p)] with q hq
    show antiChart h ψ q = antiChart h ψ (φ.symm (φ q))
    rw [φ.left_inv hq]
  · refine ContMDiffAt.contMDiffWithinAt ?_
    set χ := antiChart h ψ with hχ
    set φ := chartAt ℂ (χ.symm z)
    have hp := mem_chart_source ℂ (χ.symm z)
    have hmem : z ∈ (φ.symm ≫ₕ χ).target := ⟨hz, by
      show χ.symm z ∈ φ.symm.target
      exact hp⟩
    have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (φ.symm ≫ₕ χ).symm z :=
      contMDiffAt_iff_contDiffAt.2 ((key (χ.symm z)).2.contDiffAt
        ((φ.symm ≫ₕ χ).open_target.mem_nhds hmem))
    have h2 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ.symm ((φ.symm ≫ₕ χ).symm z) :=
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (φ.open_target.mem_nhds (φ.map_source hp))
    refine (h2.comp z h1).congr_of_eventuallyEq ?_
    filter_upwards [(φ.symm ≫ₕ χ).open_target.mem_nhds hmem] with w hw
    show χ.symm w = φ.symm (φ (χ.symm w))
    rw [φ.left_inv hw.2]

/-- The inverse of an antiholomorphic homeomorphism with injective differentials is smooth. -/
theorem IsAntiBiholomorphic.contMDiff_symm (hh : IsAntiBiholomorphic h) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h.symm := by
  intro q
  set ψ := chartAt ℂ q
  have hq := mem_chart_source ℂ q
  have hχ := antiChart_mem_maximalAtlas hh (ψ := ψ) (IsManifold.chart_mem_maximalAtlas q)
  have hmem : conj (ψ q) ∈ (antiChart h ψ).target := by
    have h1 := (antiChart h ψ).map_source (x := h.symm q)
      (by rw [antiChart_source, mem_preimage, h.apply_symm_apply]; exact hq)
    simpa using h1
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (antiChart h ψ).symm (conj (ψ q)) := by
    have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (antiChart h ψ).symm (conj (ψ q)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas hχ).contMDiffAt
        ((antiChart h ψ).open_target.mem_nhds hmem)
    exact ⟨hc.1, (hc.2.restrict_scalars ℝ).of_le le_top⟩
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun x => Complex.conjCLE (ψ x)) q :=
    (Complex.conjCLE.contDiff.contMDiff).contMDiffAt.comp q
      (contMDiffOn_chart.contMDiffAt (ψ.open_source.mem_nhds hq))
  refine (h1.comp q h2).congr_of_eventuallyEq ?_
  filter_upwards [ψ.open_source.mem_nhds hq] with x hx
  simp [ψ.left_inv hx]

/-- The differentials of the map and of its inverse undo each other. -/
theorem IsAntiBiholomorphic.mfderiv_mfderiv_symm (hh : IsAntiBiholomorphic h) (q : S') (v : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (h.symm q) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h.symm q v) : ℂ) = v := by
  have h1 := mfderiv_comp_apply (f := h.symm) (g := h) q
    ((hh.apply.1 _).mdifferentiableAt (by simp))
    ((hh.contMDiff_symm q).mdifferentiableAt (by simp)) v
  rw [show (h ∘ h.symm : S' → S') = id from funext h.apply_symm_apply, mfderiv_id] at h1
  exact h1.symm

/-- The inverse of an antiholomorphic homeomorphism with injective differentials is one. -/
theorem IsAntiBiholomorphic.symm (hh : IsAntiBiholomorphic h) :
    IsAntiBiholomorphic h.symm where
  apply := by
    refine ⟨hh.contMDiff_symm, fun q v => ?_⟩
    apply hh.injective_mfderiv (h.symm q)
    set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (h.symm q)
    set E : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h.symm q
    show D (E (Complex.I * v)) = D (-(Complex.I * E v))
    have hDE : ∀ w, D (E w) = w := hh.mfderiv_mfderiv_symm q
    have hDI : ∀ w, D (Complex.I * w) = -(Complex.I * D w) := hh.apply.2 (h.symm q)
    rw [map_neg, hDI, hDE, hDE, neg_neg]
  injective_mfderiv q a b hab := by
    rw [← hh.mfderiv_mfderiv_symm q a, ← hh.mfderiv_mfderiv_symm q b, hab]

end Conjugation
end HeegaardFloer
