/-
Circles that run along the axes of smooth charts.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Velocity
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.Surface.CircleReparam

/-!
# Circles along axes

A smoothly embedded circle of a Riemann surface has nowhere zero velocity, and two of them that
run near a common point along the two axes of one smooth chart cross transversely there.

## Main results

* `FloerTheory.BorderedUniqueness.velocity_ne_zero`: the velocity does not vanish.
* `FloerTheory.BorderedUniqueness.crosses_of_axes`: transversality along two axes.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Metric Function HeegaardFloer BorderedFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- A smoothly embedded circle has nowhere zero velocity. -/
theorem velocity_ne_zero {a : Circle → X}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a) (s : Circle) : velocity a s ≠ 0 :=
  (FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding (d := 1) (c := fun _ => a)
    (fun _ => ha) fun i j hij => (hij (Subsingleton.elim i j)).elim).velocity_ne_zero 0 s

/-- Two smoothly embedded circles along the two axes of one smooth chart cross transversely. -/
theorem crosses_of_axes {a b : Circle → X} (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b) {s t : Circle} (h : a s = b t)
    {χ : OpenPartialHomeomorph X ℂ} (hχ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ χ χ.source)
    (hχ' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ χ.symm χ.target) (hs : a s ∈ χ.source)
    (hA : ∀ᶠ u in 𝓝 s, (χ (a u)).im = 0) (hB : ∀ᶠ u in 𝓝 t, (χ (b u)).re = 0) :
    (conj (velocity a s) * velocity b t).im ≠ 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := RiemannSurface.isManifold_real
  set p := a s
  set T := chartAt ℂ p
  have hTp : p ∈ T.source := mem_chart_source ℂ p
  have hT : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ T p :=
    contMDiffOn_chart.contMDiffAt (T.open_source.mem_nhds hTp)
  have hTs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ T.symm (T p) :=
    contMDiffOn_chart_symm.contMDiffAt (T.open_target.mem_nhds (T.map_source hTp))
  have hψ : DifferentiableAt ℝ (χ ∘ T.symm) (T p) :=
    (contMDiffAt_iff_contDiffAt.1 ((hχ.contMDiffAt (χ.open_source.mem_nhds hs)).comp_of_eq hTs
      (T.left_inv hTp))).differentiableAt (by simp)
  have hψ' : DifferentiableAt ℝ (T ∘ χ.symm) (χ p) :=
    (contMDiffAt_iff_contDiffAt.1 (hT.comp_of_eq (hχ'.contMDiffAt
      (χ.open_target.mem_nhds (χ.map_source hs))) (χ.left_inv hs))).differentiableAt (by simp)
  set D := fderiv ℝ (χ ∘ T.symm) (T p)
  have hinj : Injective D := by
    have h' : HasFDerivAt (T ∘ χ.symm) (fderiv ℝ (T ∘ χ.symm) (χ p)) ((χ ∘ T.symm) (T p)) := by
      rw [comp_apply, T.left_inv hTp]
      exact hψ'.hasFDerivAt
    have h1 := h'.comp (T p) hψ.hasFDerivAt
    have h2 : HasFDerivAt ((T ∘ χ.symm) ∘ χ ∘ T.symm) (ContinuousLinearMap.id ℝ ℂ) (T p) := by
      refine (hasFDerivAt_id (T p)).congr_of_eventuallyEq ?_
      filter_upwards [T.open_target.mem_nhds (T.map_source hTp),
        hTs.continuousAt.preimage_mem_nhds (χ.open_source.mem_nhds (by rwa [T.left_inv hTp]))]
        with z hz hzs
      show T (χ.symm (χ (T.symm z))) = z
      rw [χ.left_inv hzs, T.right_inv hz]
    exact LeftInverse.injective fun v => congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h1.unique h2)
  have key : ∀ (c : Circle → X) (u : Circle) (P : ℂ →L[ℝ] ℝ), ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c u →
      c u = p → (∀ᶠ w in 𝓝 u, P (χ (c w)) = 0) → P (D (velocity c u)) = 0 := by
    intro c u P hc hu hk
    have hd := Gluing.hasDerivAt_velocity hc
    rw [hu] at hd
    have hcont : Tendsto (fun θ : ℝ => u * Circle.exp θ) (𝓝 0) (𝓝 u) := by
      simpa using (continuous_const.mul Circle.exp.continuous).tendsto (0 : ℝ) (f := fun θ : ℝ =>
        u * Circle.exp θ)
    have h1 := P.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hψ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd (by simp [hu, T]))
    refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hcont.eventually hk,
      (hc.continuousAt.tendsto.comp hcont).eventually (T.open_source.mem_nhds (hu ▸ hTp))]
      with θ hθ hθs
    show P (χ (T.symm (T (c (u * Circle.exp θ))))) = 0
    rw [T.left_inv (show c (u * Circle.exp θ) ∈ T.source from hθs), hθ]
  have h1 : (D (velocity a s)).im = 0 := key a s Complex.imCLM (ha.contMDiff s) rfl hA
  have h2 : (D (velocity b t)).re = 0 := key b t Complex.reCLM (hb.contMDiff t) h.symm hB
  intro h0
  set va := velocity a s
  set vb := velocity b t
  have hva : va ≠ 0 := velocity_ne_zero ha s
  obtain ⟨r, hr⟩ : ∃ r : ℝ, vb = r • va := by
    refine ⟨(vb / va).re, ?_⟩
    have : (vb / va).im = 0 := by
      rw [Complex.div_im, ← sub_div, div_eq_zero_iff]
      refine Or.inl ?_
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0
      linarith
    rw [Complex.real_smul, show (((vb / va).re : ℝ) : ℂ) = vb / va from
      Complex.ext rfl this.symm, div_mul_cancel₀ _ hva]
  refine velocity_ne_zero hb t (hinj (?_ : D vb = D 0))
  rw [map_zero]
  refine Complex.ext h2 ?_
  rw [hr, map_smul, Complex.smul_im, h1, smul_zero, Complex.zero_im]

end FloerTheory.BorderedUniqueness
