/-
The velocities of a curve mapped into another curve.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.GraphTurns
import Canon.Lemmas.FurtherNotions.TriangleChern.EulerNumberRegular

/-!
# Curves mapped into curves

A closed curve that runs in a simple regular closed curve is tangent to it, and a map carries the
velocity of a curve to that of its image.  A closed loop of numbers that are not real does not
turn.

## Main results

* `FurtherNotions.TriangleChern.winds_zero_of_im_ne_zero`: loops off the real line do not turn.
* `FurtherNotions.TriangleChern.im_velocity_eq_zero`: curves in a curve are tangent to it.
* `FurtherNotions.TriangleChern.velocity_comp`: the velocity of an image.
* `FurtherNotions.TriangleChern.continuous_image_div`: images of vectors along a curve are continuous.
-/

noncomputable section

namespace FurtherNotions.TriangleChern

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.TransverseField FloerAnalysis.SpinClass PoleDegree Asymptotics
open scoped Manifold ContDiff Real ComplexConjugate

/-- A closed loop of numbers that are not real does not turn. -/
theorem winds_zero_of_im_ne_zero {g : ℝ → ℂ} (hg : Continuous g) (h : ∀ θ, (g θ).im ≠ 0)
    (hp : g (2 * π) = g 0) : Winds g 0 := by
  obtain ⟨σ, hσ0, hσ⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ θ, 0 < σ * (g θ).im := by
    by_cases h0 : ∀ θ, 0 < (g θ).im
    · exact ⟨1, one_ne_zero, by simpa using h0⟩
    · push Not at h0
      obtain ⟨a, ha⟩ := h0
      refine ⟨-1, by norm_num, fun θ => ?_⟩
      by_contra hθ
      obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge (Complex.continuous_im.comp hg)
        ⟨a, ha⟩ ⟨θ, show 0 ≤ (g θ).im by linarith⟩
      exact h c hc
  have hI : (σ : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hσ0) Complex.I_ne_zero
  have h1 := winds_const_mul (inv_ne_zero (neg_ne_zero.2 hI)) (winds_of_re_pos
    (g := fun θ => -(σ * Complex.I) * g θ) (continuous_const.mul hg)
    (fun θ => by simpa using hσ θ) (by simp only [hp]))
  refine (congrArg (Winds · 0) (funext fun θ => ?_)).mp h1
  rw [inv_mul_cancel_left₀ (neg_ne_zero.2 hI)]

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]

/-- **Curves in a curve are tangent to it.** -/
theorem im_velocity_eq_zero {γ δ : Circle → S}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => γ (Circle.exp θ)) (hγi : Injective γ)
    (hδ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => δ (Circle.exp θ)) (h : range δ ⊆ range γ)
    {s t : Circle} (hv : velocity γ s ≠ 0) (hst : γ s = δ t) :
    (conj (velocity γ s) * velocity δ t).im = 0 := by
  obtain ⟨σ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
  -- the angle of the second curve along the first
  have hγc : Continuous γ := isQuotientMap_exp.continuous_iff.2 hγ.continuous
  choose κ hκ using fun τ : ℝ => h (mem_range_self (Circle.exp τ))
  have hκc : Continuous κ := (hγc.isClosedEmbedding hγi).isInducing.continuous_iff.2
    (hδ.continuous.congr fun τ => (hκ τ).symm)
  have hκθ : κ θ = Circle.exp σ := hγi ((hκ θ).trans hst.symm)
  set ϑ : ℝ → ℝ := fun τ => σ + Complex.arg (κ τ / Circle.exp σ : Circle)
  have hϑ : ∀ τ, Circle.exp (ϑ τ) = κ τ := fun τ => by
    rw [Circle.exp_add, Circle.exp_arg, mul_div_cancel]
  have hϑt : Tendsto ϑ (𝓝 θ) (𝓝 σ) := by
    have h1 : ContinuousAt ϑ θ := by
      refine continuousAt_const.add (ContinuousAt.comp (g := Complex.arg)
        (Complex.continuousAt_arg ?_) (continuous_subtype_val.comp
          (hκc.div' continuous_const)).continuousAt)
      simp [hκθ]
    simpa [ContinuousAt, ϑ, hκθ] using h1
  -- the curves in the chart
  have hc := hasDerivAt_velocity hγ σ
  have hf := hasDerivAt_velocity hδ θ
  rw [← hst] at hf
  set u := velocity γ (Circle.exp σ)
  set w := velocity δ (Circle.exp θ)
  set c : ℝ → ℂ := fun φ => chartAt ℂ (γ (Circle.exp σ)) (γ (Circle.exp φ)) with hcdef
  set f : ℝ → ℂ := fun φ => chartAt ℂ (γ (Circle.exp σ)) (δ (Circle.exp φ)) with hfdef
  have hfc : ∀ τ, c (ϑ τ) = f τ := fun τ => by simp only [hcdef, hfdef, hϑ, hκ]
  have hfσ : c σ = f θ := by simp only [hcdef, hfdef, hst]
  set P : ℂ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj u)) with hP
  have hPu : P u = 0 := by
    simp only [hP, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      Complex.imCLM_apply, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im]
  have h1 : (fun φ => P (c φ - c σ)) =o[𝓝 σ] fun φ => φ - σ := by
    have := hasDerivAt_iff_isLittleO.1 (P.hasFDerivAt.comp_hasDerivAt σ hc)
    simpa [hPu] using this
  have h2 : (fun τ => P (f τ - f θ)) =o[𝓝 θ] fun τ => τ - θ := by
    have := (h1.trans_isBigO ((hc.isTheta_sub hv).isBigO_symm.comp_tendsto
      (tendsto_id.prodMk tendsto_const_pure))).comp_tendsto hϑt
    simp only [Function.comp_def, id, hfc, hfσ] at this
    exact this.trans_isBigO hf.isBigO_sub
  have h3 : HasDerivAt (fun τ => P (f τ)) 0 θ := hasDerivAt_iff_isLittleO.2 (by simpa using h2)
  exact (P.hasFDerivAt.comp_hasDerivAt θ hf).unique h3

/-- **The velocity of an image.**  The derivative of a map, read in the charts at the points,
carries the velocity of a curve to that of its image. -/
theorem velocity_comp {Φ : T → S} {e : Circle → T}
    (he : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => e (Circle.exp θ))
    (hΦe : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => Φ (e (Circle.exp θ))) {t : Circle}
    {A : ℂ →L[ℝ] ℂ} (hA : HasFDerivAt (fun z => chartAt ℂ (Φ (e t)) (Φ ((chartAt ℂ (e t)).symm z)))
      A (chartAt ℂ (e t) (e t))) : velocity (Φ ∘ e) t = A (velocity e t) := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
  refine (hasDerivAt_velocity (c := Φ ∘ e) hΦe θ).unique
    ((hA.comp_hasDerivAt θ (hasDerivAt_velocity he θ)).congr_of_eventuallyEq ?_)
  filter_upwards [he.continuous.continuousAt.eventually
    ((chartAt ℂ (e (Circle.exp θ))).open_source.eventually_mem (mem_chart_source ℂ _))] with τ hτ
  simp only [Function.comp_apply, (chartAt ℂ (e (Circle.exp θ))).left_inv hτ]

/-- **The derivative in other charts.**  Derivatives of a map read in different charts agree on
tangent vectors. -/
theorem component_apply_eq {Φ : T → S} {x : T} (hΦ : ContinuousAt Φ x) {A B : ℂ →L[ℝ] ℂ}
    (hA : HasFDerivAt (fun z => chartAt ℂ (Φ x) (Φ ((chartAt ℂ x).symm z))) A (chartAt ℂ x x))
    {φ : OpenPartialHomeomorph T ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T)
    (hx : x ∈ φ.source) {ψ : OpenPartialHomeomorph S ℂ}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hΦx : Φ x ∈ ψ.source)
    (hB : HasFDerivAt (fun z => ψ (Φ (φ.symm z))) B (φ x)) (u : ℂ) :
    component (fun _ => A u) ψ (Φ x) = B (component (fun _ => u) φ x) := by
  have hxx := mem_chart_source ℂ x
  have hinv := (chartAt ℂ x).left_inv hxx
  have h1 := (ChartChange.hasStrictDerivAt (IsManifold.chart_mem_maximalAtlas (Φ x)) hψ
    (mem_chart_source ℂ _) hΦx).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h2 := (ChartChange.hasStrictDerivAt (IsManifold.chart_mem_maximalAtlas x) hφ hxx
    hx).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h3 := HasFDerivAt.comp (f := fun z => chartAt ℂ (Φ x) (Φ ((chartAt ℂ x).symm z)))
    (chartAt ℂ x x) (by simpa only [hinv] using h1) hA
  have h4 := HasFDerivAt.comp (g := fun z => ψ (Φ (φ.symm z))) (f := φ ∘ (chartAt ℂ x).symm)
    (chartAt ℂ x x) (by simpa only [comp_apply, hinv] using hB) h2
  have hcont := (chartAt ℂ x).continuousAt_symm ((chartAt ℂ x).map_source hxx)
  rw [ContinuousAt, hinv] at hcont
  have h5 := DFunLike.congr_fun (h3.unique (h4.congr_of_eventuallyEq ?_)) u
  · simpa [component, mul_comm] using h5
  · filter_upwards [hcont.eventually (φ.open_source.eventually_mem hx),
      hcont.eventually (hΦ.eventually ((chartAt ℂ (Φ x)).open_source.eventually_mem
        (mem_chart_source ℂ _)))] with z h1 h2
    simp only [comp_apply, φ.left_inv h1, (chartAt ℂ (Φ x)).left_inv h2]

/-- Against a field, the image of a multiple of the velocity of a curve is continuous. -/
theorem continuous_image_div {Φ : T → S} {e : Circle → T}
    (he : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => e (Circle.exp θ))
    (hΦ : ∀ t, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ (e t)) {A : Circle → ℂ →L[ℝ] ℂ}
    (hA : ∀ t, HasFDerivAt (fun z => chartAt ℂ (Φ (e t)) (Φ ((chartAt ℂ (e t)).symm z))) (A t)
      (chartAt ℂ (e t) (e t))) {W : S → ℂ} (hW : IsContinuousField W)
    (hW0 : ∀ t, W (Φ (e t)) ≠ 0) (c : ℂ) :
    Continuous fun θ : ℝ => A (Circle.exp θ) (c * velocity e (Circle.exp θ)) /
      W (Φ (e (Circle.exp θ))) := by
  refine continuous_iff_continuousAt.2 fun θ₀ => ?_
  set x₀ := e (Circle.exp θ₀)
  set φ := chartAt ℂ x₀
  set ψ := chartAt ℂ (Φ x₀)
  have hat := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x₀
  have hat' := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (Φ x₀)
  have hxφ := mem_chart_source ℂ x₀
  have hxψ := mem_chart_source ℂ (Φ x₀)
  set G : ℂ → ℂ := fun z => ψ (Φ (φ.symm z))
  have hGd : ContDiffAt ℝ 1 G (φ x₀) := by
    have h1 := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := 1)
      (IsManifold.chart_mem_maximalAtlas x₀) (φ.map_source hxφ)
    have h2 := contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := 1)
      (IsManifold.chart_mem_maximalAtlas (Φ x₀)) hxψ
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (φ x₀) (g := ψ) ?_
      (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (φ x₀) (g := Φ) ?_ h1))
    · rwa [φ.left_inv hxφ]
    · rw [φ.left_inv hxφ]
      exact hΦ _
  have hec := he.continuous.continuousAt (x := θ₀)
  have hΦe : ContinuousAt (fun θ : ℝ => Φ (e (Circle.exp θ))) θ₀ :=
    ContinuousAt.comp (f := fun θ : ℝ => e (Circle.exp θ)) (hΦ _).continuousAt hec
  have hφe : ContinuousAt (fun θ : ℝ => φ (e (Circle.exp θ))) θ₀ :=
    ContinuousAt.comp (f := fun θ : ℝ => e (Circle.exp θ)) (φ.continuousAt hxφ) hec
  have hWe : ContinuousAt (fun θ : ℝ => component W ψ (Φ (e (Circle.exp θ)))) θ₀ :=
    ContinuousAt.comp (g := component W ψ) (f := fun θ : ℝ => Φ (e (Circle.exp θ)))
      ((hW ψ hat').continuousAt (ψ.open_source.mem_nhds hxψ)) hΦe
  refine ContinuousAt.congr (f := fun θ => fderiv ℝ G (φ (e (Circle.exp θ)))
    (c * coordVelocity e x₀ (Circle.exp θ)) / component W ψ (Φ (e (Circle.exp θ))))
    (ContinuousAt.div (ContinuousAt.clm_apply (ContinuousAt.comp (g := fderiv ℝ G)
      (f := fun θ : ℝ => φ (e (Circle.exp θ))) (hGd.continuousAt_fderiv one_ne_zero) hφe)
        (continuousAt_const.mul (ContinuousAt.comp (continuousAt_coordVelocity he hxφ)
          Circle.exp.continuous.continuousAt))) hWe
            fun h => hW0 _ ((component_eq_zero_iff hat' W hxψ).1 h)) ?_
  filter_upwards [hec.eventually (φ.open_source.eventually_mem hxφ),
    hΦe.eventually (ψ.open_source.eventually_mem hxψ),
    hφe.eventually (hGd.eventually (by simp))] with θ h1 h2 h3
  have h4 := component_apply_eq (hΦ _).continuousAt (hA (Circle.exp θ)) hat h1 hat' h2
    (h3.differentiableAt one_ne_zero).hasFDerivAt (c * velocity e (Circle.exp θ))
  rw [coordVelocity_eq he h1, component, mul_left_comm]
  exact (congrArg (· / _) h4).symm.trans (mul_div_mul_left _ _
    (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _) hat' (mem_chart_source ℂ _)
      h2))

end FurtherNotions.TriangleChern
