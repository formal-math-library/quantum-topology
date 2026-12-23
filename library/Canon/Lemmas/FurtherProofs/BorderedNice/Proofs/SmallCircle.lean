/-
Small circles across a curve on a surface.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Velocity
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Charts
import Canon.Lemmas.FloerAnalysis.MOV.RadialIsotopy

/-!
# Small circles across a curve

Each neighbourhood of a point of a smoothly embedded circle on a surface holds a smoothly embedded
circle that meets the first one, transversely wherever it does: a round circle about the point in
coordinates in which the first circle is a line.

## Main results

* `FurtherProofs.BorderedNice.exists_smallCircle`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Metric Function HeegaardFloer BorderedFloer

noncomputable section

namespace FurtherProofs.BorderedNice

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- A smooth function along a curve has as derivative the image of the velocity under one linear
map, which depends on the point only. -/
theorem exists_hasDerivAt_comp {g : S → ℂ} {p : S} (hg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g p) :
    ∃ D : ℂ →L[ℝ] ℂ, ∀ (c : Circle → S) (s : Circle), c s = p → ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c s →
      HasDerivAt (fun θ : ℝ => g (c (s * Circle.exp θ))) (D (velocity c s)) 0 := by
  set φ := chartAt ℂ p
  have hp : p ∈ φ.source := mem_chart_source ℂ p
  have hG : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (g ∘ φ.symm) (φ p) := by
    refine ContMDiffAt.comp (φ p) (by rwa [φ.left_inv hp]) ?_
    exact (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas p)).contMDiffAt (φ.open_target.mem_nhds (φ.map_source hp))
  refine ⟨fderiv ℝ (g ∘ φ.symm) (φ p), fun c s hs hc => ?_⟩
  subst hs
  have hd := ((hG.contDiffAt.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq
    (0 : ℝ) (Gluing.hasDerivAt_velocity hc) (by simp [φ])
  refine hd.congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (fun θ : ℝ => c (s * Circle.exp θ)) 0 :=
    ContinuousAt.comp (g := c) (by simpa using hc.continuousAt)
      (continuous_const.mul Circle.exp.continuous).continuousAt
  filter_upwards [hcont.eventually_mem (φ.open_source.mem_nhds (by simpa using hp))] with θ hθ
  exact congrArg g (φ.left_inv hθ).symm

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- **A small circle across a curve.** -/
theorem exists_smallCircle [RiemannSurface S] {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (s : Circle) {U : Set S}
    (hU : U ∈ 𝓝 (c s)) :
    ∃ e : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ e ∧ range e ⊆ U ∧
      (∃ t u, c t = e u) ∧
      ∀ t u, c t = e u → (conj (velocity c t) * velocity e u).im ≠ 0 := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨h, hh, h0, hhU, hline⟩ := FloerTheory.BorderedUniqueness.exists_lineChart
    hc.isEmbedding.continuous hc.isEmbedding.injective
    (Eventually.of_forall fun u => hc.contMDiff u) (DomainFiniteness.velocity_ne_zero hc s) hU
  have hmem : ∀ u : Circle, ((1 / 2 : ℝ) : ℂ) * u ∈ ball (0 : ℂ) 1 := fun u => by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, Complex.norm_real]
    norm_num
  have he : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun u : Circle =>
      h (((1 / 2 : ℝ) : ℂ) * u) := by
    refine FloerAnalysis.isSmoothEmbedding_roundCircle isOpen_ball (by norm_num)
      (sphere_subset_ball (by norm_num)) hh.1 hh.2.2
      (hh.2.1.mono (sphere_subset_ball (by norm_num)))
  set e : Circle → S := fun u => h (((1 / 2 : ℝ) : ℂ) * u) with hedef
  refine ⟨e, he, ?_, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact hhU (mem_image_of_mem h (hmem u))
  · have : e 1 ∈ range c ∩ h '' ball 0 1 := by
      rw [hline]
      exact ⟨_, ⟨hmem 1, by simp⟩, rfl⟩
    obtain ⟨⟨t, ht⟩, -⟩ := this
    exact ⟨t, 1, ht⟩
  intro t u htu him
  have hg : ∀ z ∈ ball (0 : ℂ) 1, invFunOn h (ball 0 1) (h z) = z := fun z hz =>
    hh.2.1.leftInvOn_invFunOn hz
  obtain ⟨D, hD⟩ := exists_hasDerivAt_comp (hh.contMDiffAt_inv (hmem u))
  -- along the curve the coordinate is real
  have hreal : (D (velocity c t)).im = 0 := by
    have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hD c t htu (hc.contMDiff t))
    have hcont : ContinuousAt (fun θ : ℝ => c (t * Circle.exp θ)) 0 :=
      (hc.isEmbedding.continuous.comp (continuous_const.mul Circle.exp.continuous)).continuousAt
    refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hcont.eventually_mem ((hh.isOpen_image isOpen_ball Subset.rfl).mem_nhds
      (show c (t * Circle.exp 0) ∈ _ by
        rw [Circle.exp_zero, mul_one, htu]; exact mem_image_of_mem h (hmem u)))] with θ hθ
    obtain ⟨z, ⟨hz, hzim⟩, hzc⟩ := hline.subset ⟨mem_range_self (t * Circle.exp θ), hθ⟩
    simp [← hzc, hg z hz, show z.im = 0 from hzim]
  have hu : (u : ℂ).im = 0 := by
    obtain ⟨z, ⟨hz, hzim⟩, hzc⟩ := hline.subset ⟨⟨t, htu⟩, mem_image_of_mem h (hmem u)⟩
    have := congrArg Complex.im (hh.2.1 hz (hmem u) hzc)
    rw [show z.im = 0 from hzim, Complex.im_ofReal_mul] at this
    linarith
  have hcircle : D (velocity e u) = ((1 / 2 : ℝ) : ℂ) * u * Complex.I := by
    have hval : (fun θ : ℝ => invFunOn h (ball 0 1) (e (u * Circle.exp θ))) =
        fun θ : ℝ => ((1 / 2 : ℝ) : ℂ) * u * Complex.exp ((θ : ℂ) * Complex.I) := funext fun θ => by
      rw [hedef]
      refine (hg _ (hmem _)).trans ?_
      show ((1 / 2 : ℝ) : ℂ) * ((u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = _
      rw [mul_assoc]
    have h2 : HasDerivAt (fun θ : ℝ => ((1 / 2 : ℝ) : ℂ) * u * Complex.exp ((θ : ℂ) * Complex.I))
        (((1 / 2 : ℝ) : ℂ) * u * (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (1 * Complex.I))) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).const_mul _
    have h1 := hD e u rfl (he.contMDiff u)
    rw [hval] at h1
    refine (h1.unique h2).trans ?_
    simp
  -- so the velocities are independent
  have hv := DomainFiniteness.velocity_ne_zero hc t
  have hsq : velocity e u = (((conj (velocity c t) * velocity e u).re /
      Complex.normSq (velocity c t) : ℝ) : ℂ) * velocity c t := by
    have h3 : conj (velocity c t) * velocity e u =
        ((conj (velocity c t) * velocity e u).re : ℂ) := Complex.ext rfl (by simpa using him)
    have hn : (Complex.normSq (velocity c t) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Complex.normSq_pos.2 hv).ne'
    rw [Complex.ofReal_div, ← h3, div_mul_eq_mul_div, eq_div_iff hn, mul_right_comm,
      ← Complex.normSq_eq_conj_mul_self, mul_comm]
  have h4 := congrArg Complex.im hcircle
  rw [hsq, ← Complex.real_smul, D.map_smul, Complex.real_smul, Complex.im_ofReal_mul, hreal,
    mul_zero, mul_assoc, Complex.im_ofReal_mul, Complex.mul_I_im] at h4
  have h5 := Circle.norm_coe u
  have h6 : (u : ℂ) = 0 := Complex.ext (by simpa using h4.symm) hu
  rw [h6, norm_zero] at h5
  exact zero_ne_one h5

end FurtherProofs.BorderedNice

end
