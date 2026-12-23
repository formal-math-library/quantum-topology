/-
Derivatives of injective holomorphic functions on a Riemann surface.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Sign
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicDerivative
import Canon.Lemmas.RiemannSurface.BorderedInterior
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Mathlib.Analysis.Complex.Conformal

/-!
# Injective holomorphic functions on Riemann surfaces

## Main results

* `FurtherProofs.OoguriVafa.injective_mvfderiv_of_mem_interior`: the derivative of an injective
  holomorphic function is injective.
-/

open EuclideanHalfSpace Filter Function Set SkeinCount Topology
open SkeinsOnBranes.Disc (planeEquiv planeEquiv_apply)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.OoguriVafa

/-- A quarter turn of the plane is multiplication by `i`. -/
theorem planeEquiv_turn (w : EuclideanSpace ℝ (Fin 2)) :
    planeEquiv (turn w) = Complex.I * planeEquiv w := by
  rw [← BorderedRiemannSurface.planeEquiv_turned]
  congr 1
  ext i
  fin_cases i <;> simp [turn]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : S → V} {N : Set S} {p : S}

/-- At an interior point of a surface the derivative of a function is that in the chart. -/
theorem hasFDerivAt_comp_extChartAt {q : S} (hq : q ∈ (𝓡∂ 2).interior S)
    (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, V) f q) :
    HasFDerivAt (f ∘ (extChartAt (𝓡∂ 2) q).symm)
      (show EuclideanSpace ℝ (Fin 2) →L[ℝ] V from mvfderiv (𝓡∂ 2) f q)
      (extChartAt (𝓡∂ 2) q q) :=
  hf.hasMFDerivAt.2.hasFDerivAt (mem_interior_iff_mem_nhds.1 hq)

variable [BorderedRiemannSurface S]

/-- The derivative in a chart of a function on a surface is at the interior points its derivative on
the surface, after multiplication by a complex number. -/
theorem exists_hasFDerivAt_comp_symm
    {c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)} (hc : c ∈ atlas (EuclideanHalfSpace 2) S)
    {z : ℂ} (hz : 0 < z.im) (hzc : ofComplex z ∈ c.target) :
    ∃ a : ℂ, ∀ f : S → V, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, V) f (c.symm (ofComplex z)) →
      HasFDerivAt (fun z => f (c.symm (ofComplex z)))
        ((show EuclideanSpace ℝ (Fin 2) →L[ℝ] V from
          mvfderiv (𝓡∂ 2) f (c.symm (ofComplex z))).comp
          ((planeEquiv.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
            (a • ContinuousLinearMap.id ℝ ℂ))) z := by
  set q := c.symm (ofComplex z) with hq
  set c' := chartAt (EuclideanHalfSpace 2) q with hc'
  let H : ℂ → ℂ := toComplex ∘ (c' ∘ c.symm) ∘ ofComplex
  have ho : IsOpen {z | 0 < z.im ∧ ofComplex z ∈ (c.symm ≫ₕ c').source} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      ((c.symm ≫ₕ c').open_source.preimage continuous_ofComplex)
  have hm : z ∈ {z | 0 < z.im ∧ ofComplex z ∈ (c.symm ≫ₕ c').source} :=
    ⟨hz, hzc, mem_chart_source _ q⟩
  have hH : DifferentiableAt ℂ H z := (BorderedRiemannSurface.isHolomorphicInside c hc c'
    (chart_mem_atlas _ _)).differentiableAt (ho.mem_nhds hm)
  have hHz : planeEquiv.symm (H z) = extChartAt (𝓡∂ 2) q q := by
    rw [ContinuousLinearEquiv.symm_apply_eq, planeEquiv_apply,
      Canon.Models.CayleyDisc.planeCoord_apply]
    rfl
  refine ⟨deriv H z, fun f hf => ?_⟩
  have h1 := hasFDerivAt_comp_extChartAt (q := q)
    (BorderedRiemannSurface.insideParam_mem_interior hc ⟨hz, hzc⟩) hf
  rw [← hHz] at h1
  have h2 : HasFDerivAt H (deriv H z • ContinuousLinearMap.id ℝ ℂ) z := by
    convert! hH.hasDerivAt.hasFDerivAt.restrictScalars ℝ using 1
    ext
    simp [mul_comm]
  refine (h1.comp z (planeEquiv.symm.hasFDerivAt.comp z h2)).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hm] with w hw
  refine congrArg f ?_
  have h3 : planeEquiv.symm (H w) = extChartAt (𝓡∂ 2) q (c.symm (ofComplex w)) := by
    rw [ContinuousLinearEquiv.symm_apply_eq, planeEquiv_apply,
      Canon.Models.CayleyDisc.planeCoord_apply]
    rfl
  exact ((congrArg (extChartAt (𝓡∂ 2) q).symm h3).trans
    ((extChartAt (𝓡∂ 2) q).left_inv (by rw [extChartAt_source]; exact hw.2.2))).symm

/-- A function on a surface whose derivatives are complex linear is holomorphic in each chart, at
the interior points. -/
theorem differentiableAt_comp_symm_of_turn
    {c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)} (hc : c ∈ atlas (EuclideanHalfSpace 2) S)
    {z : ℂ} (hz : 0 < z.im) (hzc : ofComplex z ∈ c.target) {f : S → ℂ}
    (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) f (c.symm (ofComplex z)))
    (hfi : ∀ v, mvfderiv (𝓡∂ 2) f (c.symm (ofComplex z)) (turn v) =
      Complex.I * mvfderiv (𝓡∂ 2) f (c.symm (ofComplex z)) v) :
    DifferentiableAt ℂ (fun z => f (c.symm (ofComplex z))) z := by
  obtain ⟨a, ha⟩ := exists_hasFDerivAt_comp_symm (V := ℂ) hc hz hzc
  have h1 := ha f hf
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h1.differentiableAt, ?_⟩
  have h2 : planeEquiv.symm (a * Complex.I) = turn (planeEquiv.symm (a * 1)) := by
    rw [ContinuousLinearEquiv.symm_apply_eq, planeEquiv_turn,
      ContinuousLinearEquiv.apply_symm_apply]
    ring
  rw [h1.fderiv]
  exact (congrArg (mvfderiv (𝓡∂ 2) f (c.symm (ofComplex z))) h2).trans (hfi _)

/-- The derivative of an injective holomorphic function is injective inside. -/
theorem injective_mvfderiv_of_mem_interior {f : S → ℂ} {N : Set S} (hN : IsOpen N) {p : S}
    (hpi : p ∈ (𝓡∂ 2).interior S) (hp : p ∈ N)
    (hf : ∀ q ∈ N, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) f q)
    (hfi : ∀ q ∈ N, ∀ v, mvfderiv (𝓡∂ 2) f q (turn v) = Complex.I * mvfderiv (𝓡∂ 2) f q v)
    (hinj : InjOn f N) : Injective (mvfderiv (𝓡∂ 2) f p) := by
  set c := chartAt (EuclideanHalfSpace 2) p
  have hpc : p ∈ c.source := mem_chart_source _ p
  let U : Set ℂ := {z | 0 < z.im ∧ ofComplex z ∈ c.target ∩ c.symm ⁻¹' N}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_im).inter
    ((c.symm.isOpen_inter_preimage hN).preimage continuous_ofComplex)
  have hz : toComplex (c p) ∈ U := by
    refine ⟨?_, ?_⟩
    · have h1 : extChartAt (𝓡∂ 2) p p ∈ interior (range (𝓡∂ 2)) := hpi
      rw [range_modelWithCornersEuclideanHalfSpace, interior_halfSpace] at h1
      exact h1
    · rw [ofComplex_toComplex]
      exact ⟨c.map_source hpc, by rwa [mem_preimage, c.left_inv hpc]⟩
  have hF : ∀ z ∈ U, DifferentiableAt ℂ (fun z => f (c.symm (ofComplex z))) z := fun z hz =>
    differentiableAt_comp_symm_of_turn (chart_mem_atlas _ p) hz.1 hz.2.1 (hf _ hz.2.2)
      (hfi _ hz.2.2)
  have h0 := StableMappingClass.Moduli.deriv_ne_zero_of_injOn hU
    (fun z hz => (hF z hz).differentiableWithinAt) (fun z hz w hw h => ?_) hz
  · obtain ⟨a, ha⟩ := exists_hasFDerivAt_comp_symm (V := ℂ) (chart_mem_atlas _ p) hz.1 hz.2.1
    have h1 := ha f (hf _ hz.2.2)
    have hq : c.symm (ofComplex (toComplex (c p))) = p := by
      rw [ofComplex_toComplex, c.left_inv hpc]
    rw [hq] at h1
    set d := deriv (fun z => f (c.symm (ofComplex z))) (toComplex (c p))
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ := (mvfderiv (𝓡∂ 2) f p).toLinearMap
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) (by simp)).2
      fun y => ⟨planeEquiv.symm (a * (y / d)), ?_⟩
    refine (DFunLike.congr_fun (h1.unique
      ((hF _ hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ)) (y / d)).trans ?_
    simp [d, div_mul_cancel₀ _ h0]
  · have h1 := c.symm.injOn hz.2.1 hw.2.1 (hinj hz.2.2 hw.2.2 h)
    rw [← toComplex_ofComplex hz.1.le, h1, toComplex_ofComplex hw.1.le]

/-- The derivative of an injective holomorphic function on a closed surface is injective. -/
theorem injective_mvfderiv_of_injOn (hS : (𝓡∂ 2).boundary S = ∅) {f : S → ℂ} {N : Set S}
    (hN : IsOpen N) {p : S} (hp : p ∈ N) (hf : ∀ q ∈ N, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) f q)
    (hfi : ∀ q ∈ N, ∀ v, mvfderiv (𝓡∂ 2) f q (turn v) = Complex.I * mvfderiv (𝓡∂ 2) f q v)
    (hinj : InjOn f N) : Injective (mvfderiv (𝓡∂ 2) f p) :=
  injective_mvfderiv_of_mem_interior hN (by
    rw [← ModelWithCorners.compl_boundary, hS]
    exact notMem_empty p) hp hf hfi hinj

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
