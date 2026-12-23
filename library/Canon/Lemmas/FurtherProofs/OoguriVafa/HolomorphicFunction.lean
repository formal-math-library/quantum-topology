/-
Functions on Riemann surfaces with boundary that satisfy the Cauchy–Riemann equation.
-/
import Canon.Lemmas.Complex.InverseHolomorphic
import Canon.Lemmas.SkeinCount.DiscModel
import Canon.Lemmas.SkeinCount.Invariance.Isomorphism

/-!
# Holomorphic functions and diffeomorphisms of Riemann surfaces with boundary

## Main results

* `FurtherProofs.OoguriVafa.differentiableAt_comp_symm`: a function that satisfies the
  Cauchy–Riemann equation is holomorphic in all charts.
* `FurtherProofs.OoguriVafa.isBiholomorphism_of_isHolomorphic`: a holomorphic diffeomorphism is a
  biholomorphism.
-/

open EuclideanHalfSpace Filter Set Topology
open SkeinsOnBranes.Disc (planeEquiv planeEquiv_apply)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.OoguriVafa

section Function

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {a : S → ℂ}
  {p : S}

/-- The derivative of a holomorphic function is multiplication by a complex number. -/
theorem mvfderiv_eq_mul (hh : mvfderiv (𝓡∂ 2) a p (EuclideanSpace.single 0 (1 : ℝ)) =
      Complex.I * mvfderiv (𝓡∂ 2) a p (EuclideanSpace.single 1 (1 : ℝ)))
    (v : EuclideanSpace ℝ (Fin 2)) : mvfderiv (𝓡∂ 2) a p v =
      mvfderiv (𝓡∂ 2) a p (EuclideanSpace.single 1 (1 : ℝ)) * planeEquiv v := by
  have hv : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  have h1 : mvfderiv (𝓡∂ 2) a p v = v 0 • mvfderiv (𝓡∂ 2) a p (EuclideanSpace.single 0 (1 : ℝ)) +
      v 1 • mvfderiv (𝓡∂ 2) a p (EuclideanSpace.single 1 (1 : ℝ)) := by
    conv_lhs => rw [hv]
    exact ((mvfderiv (𝓡∂ 2) a p).map_add _ _).trans (congrArg₂ (· + ·)
      ((mvfderiv (𝓡∂ 2) a p).map_smul _ _) ((mvfderiv (𝓡∂ 2) a p).map_smul _ _))
  have h2 : planeEquiv v = v 1 + v 0 * Complex.I := by
    rw [planeEquiv_apply, Canon.Models.CayleyDisc.planeCoord_apply]
    apply Complex.ext <;> simp
  rw [h1, hh, h2, Complex.real_smul, Complex.real_smul]
  ring

/-- At an interior point a function satisfying the Cauchy–Riemann equation has a complex derivative
in the chart. -/
theorem hasDerivAt_chartAt (hp : p ∈ (𝓡∂ 2).interior S)
    (ha : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) a p)
    (hh : mvfderiv (𝓡∂ 2) a p (EuclideanSpace.single 0 (1 : ℝ)) =
      Complex.I * mvfderiv (𝓡∂ 2) a p (EuclideanSpace.single 1 (1 : ℝ))) :
    HasDerivAt (a ∘ (chartAt (EuclideanHalfSpace 2) p).symm ∘ ofComplex)
      (mvfderiv (𝓡∂ 2) a p (EuclideanSpace.single 1 (1 : ℝ)))
      (toComplex (chartAt (EuclideanHalfSpace 2) p p)) := by
  have h1 : HasFDerivAt (a ∘ (extChartAt (𝓡∂ 2) p).symm)
      (show EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ from mvfderiv (𝓡∂ 2) a p) (extChartAt (𝓡∂ 2) p p) :=
    ha.hasMFDerivAt.2.hasFDerivAt (mem_interior_iff_mem_nhds.1 hp)
  have h2 : planeEquiv.symm (toComplex (chartAt (EuclideanHalfSpace 2) p p)) =
      extChartAt (𝓡∂ 2) p p := by
    rw [ContinuousLinearEquiv.symm_apply_eq, planeEquiv_apply,
      Canon.Models.CayleyDisc.planeCoord_apply]
    rfl
  rw [← h2] at h1
  refine hasDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_of_restrictScalars ℝ
    (h1.comp _ planeEquiv.symm.hasFDerivAt) (ContinuousLinearMap.ext fun z => ?_))
  exact ((mul_comm _ _).trans (congrArg _ (planeEquiv.apply_symm_apply z).symm)).trans
    (mvfderiv_eq_mul hh _).symm

variable [BorderedRiemannSurface S]

/-- In any chart a function satisfying the Cauchy–Riemann equation is holomorphic inside. -/
theorem differentiableAt_comp_symm {e : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) S) {z : ℂ} (hz : 0 < z.im) (hze : ofComplex z ∈ e.target)
    (ha : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) a (e.symm (ofComplex z)))
    (hh : mvfderiv (𝓡∂ 2) a (e.symm (ofComplex z)) (EuclideanSpace.single 0 (1 : ℝ)) =
      Complex.I * mvfderiv (𝓡∂ 2) a (e.symm (ofComplex z)) (EuclideanSpace.single 1 (1 : ℝ))) :
    DifferentiableAt ℂ (a ∘ e.symm ∘ ofComplex) z := by
  have h1 := hasDerivAt_chartAt (BorderedRiemannSurface.symm_ofComplex_mem_interior he hz hze) ha hh
  set c := chartAt (EuclideanHalfSpace 2) (e.symm (ofComplex z))
  have ho : IsOpen {z | 0 < z.im ∧ ofComplex z ∈ (e.symm ≫ₕ c).source} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      ((e.symm ≫ₕ c).open_source.preimage continuous_ofComplex)
  have hm := ho.mem_nhds (x := z) ⟨hz, hze, mem_chart_source _ _⟩
  refine (h1.differentiableAt.comp z ((BorderedRiemannSurface.isHolomorphicInside e he c
    (chart_mem_atlas _ _)).differentiableAt hm)).congr_of_eventuallyEq ?_
  filter_upwards [hm] with w hw
  simp only [Function.comp_apply, ofComplex_toComplex]
  exact (congrArg a (c.left_inv hw.2.2)).symm

end Function

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T]

/-- A diffeomorphism in charts, and its inverse. -/
theorem diffeomorph_chart (e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T)
    {c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)} (hc : c ∈ atlas (EuclideanHalfSpace 2) S)
    {c' : OpenPartialHomeomorph T (EuclideanHalfSpace 2)}
    (hc' : c' ∈ atlas (EuclideanHalfSpace 2) T) {z : ℂ}
    (hz : 0 < z.im ∧ ofComplex z ∈ c.target ∩ c.symm ⁻¹' (e ⁻¹' c'.source)) :
    (0 < (toComplex (c' (e (c.symm (ofComplex z))))).im ∧
      ofComplex (toComplex (c' (e (c.symm (ofComplex z))))) ∈
        c'.target ∩ c'.symm ⁻¹' (e.symm ⁻¹' c.source)) ∧
      toComplex (c (e.symm (c'.symm (ofComplex (toComplex (c' (e (c.symm (ofComplex z))))))))) =
        z := by
  obtain ⟨hz0, hzc, hze⟩ := hz
  have h1 : e.symm (c'.symm (c' (e (c.symm (ofComplex z))))) = c.symm (ofComplex z) := by
    rw [c'.left_inv hze, e.symm_apply_apply]
  refine ⟨⟨BorderedRiemannSurface.toComplex_chart_im_pos hc' hze
    ((BorderedRiemannSurface.apply_mem_interior_iff e _).2
      (BorderedRiemannSurface.symm_ofComplex_mem_interior hc hz0 hzc)), ?_⟩, ?_⟩
  · rw [ofComplex_toComplex]
    refine ⟨c'.map_source hze, ?_⟩
    rw [mem_preimage, mem_preimage, h1]
    exact c.map_target hzc
  · rw [ofComplex_toComplex, h1, c.right_inv hzc, toComplex_ofComplex hz0.le]

/-- **A holomorphic diffeomorphism is a biholomorphism.** -/
theorem isBiholomorphism_of_isHolomorphic {e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T}
    (he : BorderedRiemannSurface.IsHolomorphic e) : BorderedRiemannSurface.IsBiholomorphism e := by
  refine ⟨he, e.symm.continuous, fun c' hc' c hc => ?_⟩
  have ho : ∀ {V : Set (EuclideanHalfSpace 2)}, IsOpen V → IsOpen {u : ℂ | 0 < u.im ∧
      ofComplex u ∈ V} := fun hV =>
    (isOpen_lt continuous_const Complex.continuous_im).inter (hV.preimage continuous_ofComplex)
  have hU := ho (c.symm.isOpen_inter_preimage (c'.open_source.preimage e.continuous))
  have hV := ho (c'.symm.isOpen_inter_preimage (c.open_source.preimage e.symm.continuous))
  have h1 := fun z hz => diffeomorph_chart e hc hc' (z := z) hz
  have h2 := fun z hz => diffeomorph_chart e.symm hc' hc (z := z) hz
  have hinv : InvOn (toComplex ∘ (c ∘ e.symm ∘ c'.symm) ∘ ofComplex)
      (toComplex ∘ (c' ∘ e ∘ c.symm) ∘ ofComplex) _ _ :=
    ⟨fun z hz => (h1 z hz).2, fun z hz => (h2 z hz).2⟩
  refine Complex.differentiableOn_of_bijOn_of_invOn hU hV (he.2 c hc c' hc')
    (hinv.bijOn (fun z hz => (h1 z hz).1) fun z hz => (h2 z hz).1) hinv ?_
  have hc1 : ContinuousOn (c ∘ e.symm ∘ c'.symm)
      (c'.target ∩ c'.symm ⁻¹' (e.symm ⁻¹' c.source)) := c.continuousOn.comp
    (e.symm.continuous.comp_continuousOn (c'.continuousOn_symm.mono inter_subset_left))
      inter_subset_right
  exact Canon.Models.CayleyDisc.continuous_toComplex.comp_continuousOn
    (hc1.comp continuous_ofComplex.continuousOn fun _ hz => hz.2)

end FurtherProofs.OoguriVafa
