/-
The critical points of a map that is a graph over a holomorphic curve.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs.Solutions

/-!
# Critical points of graphs

A map near a holomorphic curve has derivative zero at the critical points of the curve.  So has the
same map after a change of coordinates that moves the points near them by multiples of their
distance.

## Main definitions

* `FarFloer.Taubes.ambientDifference ι v w`: the difference of a map and the curve.

## Main results

* `FarFloer.Taubes.isBigO_of_isClose`: the solutions of the equation of a graph are such changes of
  coordinates.
* `FarFloer.Taubes.IsNear.curveDeriv_eq_zero`: the critical points.
-/

universe u

open Asymptotics Complex EmbeddedContact Filter HeegaardFloer Manifold Manifold3 Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

section Surface

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] {n : ℕ}
  {j : D → EuclideanSpace ℝ (Fin n)} {Z : Finset D} {p : D} {χ : D → D}

/-- Points that are close near a point `p` of the finite set are moved by at most a multiple of
their distance from `p`. -/
theorem isBigO_of_isClose (hj : IsClosedEmbedding j)
    (hp : (fun q : ℂ × ℂ => j ((chartAt ℂ p).symm q.1) - j ((chartAt ℂ p).symm q.2)) =Θ[
      𝓝 (chartAt ℂ p p, chartAt ℂ p p)] fun q => q.1 - q.2) (hpZ : p ∈ Z) (hχ : χ p = p) {r : ℝ}
    (h : ∀ᶠ z in 𝓝[≠] p, IsClose j Z r z (χ z)) : ContinuousAt χ p ∧
      (fun z => chartAt ℂ p (χ z) - chartAt ℂ p p) =O[𝓝 p] fun z =>
        chartAt ℂ p z - chartAt ℂ p p := by
  have hφ : ContinuousAt (chartAt ℂ p) p := (chartAt ℂ p).continuousAt (mem_chart_source ℂ p)
  have h1 : (fun z => j (χ z) - j z) =O[𝓝 p] fun z => chartAt ℂ p z - chartAt ℂ p p := by
    refine IsBigO.trans (g := fun z => ∏ p ∈ Z, ‖j z - j p‖) (.of_bound |r| ?_)
      (isTheta_prod_norm hj.continuous hj.injective hp (iff_of_true hpZ rfl)).1.of_norm_right
    filter_upwards [eventually_nhdsWithin_iff.1 h] with z hz
    by_cases hzp : z = p
    · rw [hzp, hχ, sub_self, norm_zero]
      positivity
    · refine (hz hzp).le.trans ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (le_abs_self r)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have h2 {ψ : D → D} (hψ : Tendsto ψ (𝓝 p) (𝓝 p)) :
      (fun z => j (ψ z) - j p) =Θ[𝓝 p] fun z => chartAt ℂ p (ψ z) - chartAt ℂ p p := by
    have h3 := (hφ.tendsto.comp hψ).prodMk_nhds (tendsto_const_nhds (x := chartAt ℂ p p))
    have h4 : (fun z => j ((chartAt ℂ p).symm (chartAt ℂ p (ψ z))) -
        j ((chartAt ℂ p).symm (chartAt ℂ p p))) =ᶠ[𝓝 p] fun z => j (ψ z) - j p := by
      filter_upwards [hψ.eventually ((chartAt ℂ p).eventually_left_inverse
        (mem_chart_source ℂ p))] with z hz
      rw [hz, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
    exact ⟨(hp.1.comp_tendsto h3).congr' h4 .rfl, (hp.2.comp_tendsto h3).congr' .rfl h4⟩
  have h5 : (fun z => j (χ z) - j p) =O[𝓝 p] fun z => chartAt ℂ p z - chartAt ℂ p p := by
    simpa using h1.add (h2 tendsto_id).1
  have h6 : Tendsto χ (𝓝 p) (𝓝 p) := by
    refine hj.isInducing.tendsto_nhds_iff.2 (tendsto_sub_nhds_zero_iff.1 ?_)
    refine h5.trans_tendsto (tendsto_sub_nhds_zero_iff.2 hφ)
  refine ⟨?_, (h2 h6).2.trans h5⟩
  rw [ContinuousAt, hχ]
  exact h6

/-- A map whose derivative at `p` is zero, composed with a map that moves the points near `p` by
multiples of their distance. -/
theorem hasMFDerivAt_comp_of_isBigO {V H X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [TopologicalSpace X] [ChartedSpace H X]
    {g : D → X} (hg : HasMFDerivAt 𝓘(ℝ, ℂ) I g p 0) (hχ : ContinuousAt χ p) (hχp : χ p = p)
    (h : (fun z => chartAt ℂ p (χ z) - chartAt ℂ p p) =O[𝓝 p] fun z =>
      chartAt ℂ p z - chartAt ℂ p p) : HasMFDerivAt 𝓘(ℝ, ℂ) I (g ∘ χ) p 0 := by
  have hφ : Tendsto (chartAt ℂ p).symm (𝓝 (chartAt ℂ p p)) (𝓝 p) := by
    have h1 := (chartAt ℂ p).continuousAt_symm (mem_chart_target ℂ p)
    rwa [ContinuousAt, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)] at h1
  refine ⟨ContinuousAt.comp (hχp.symm ▸ hg.1) hχ, ?_⟩
  have h1 : HasFDerivAt (fun y => I (chartAt H (g p) (g ((chartAt ℂ p).symm y))))
      (0 : ℂ →L[ℝ] V) (chartAt ℂ p p) := by
    have h2 := hg.2
    simp only [modelWithCornersSelf_coe, extChartAt, mfld_simps, writtenInExtChartAt] at h2
    exact hasFDerivWithinAt_univ.1 h2
  suffices h0 : HasFDerivAt (fun y => I (chartAt H (g p) (g (χ ((chartAt ℂ p).symm y)))))
      (0 : ℂ →L[ℝ] V) (chartAt ℂ p p) by
    simp only [modelWithCornersSelf_coe, extChartAt, mfld_simps, writtenInExtChartAt, hχp]
    exact hasFDerivWithinAt_univ.2 h0
  rw [hasFDerivAt_iff_isLittleO] at h1 ⊢
  have h2 : Tendsto (fun y => chartAt ℂ p (χ ((chartAt ℂ p).symm y))) (𝓝 (chartAt ℂ p p))
      (𝓝 (chartAt ℂ p p)) := by
    have h3 : Tendsto χ (𝓝 p) (𝓝 p) := by simpa only [ContinuousAt, hχp] using hχ
    exact ((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).tendsto.comp (h3.comp hφ)
  have h3 : (fun y => chartAt ℂ p (χ ((chartAt ℂ p).symm y)) - chartAt ℂ p p) =O[
      𝓝 (chartAt ℂ p p)] fun y => y - chartAt ℂ p p := by
    refine (h.comp_tendsto hφ).congr' .rfl ?_
    filter_upwards [(chartAt ℂ p).eventually_right_inverse (mem_chart_target ℂ p)] with y hy
    rw [Function.comp_apply, hy]
  refine ((h1.comp_tendsto h2).trans_isBigO h3).congr' ?_ .rfl
  have h4 : Tendsto (fun y => χ ((chartAt ℂ p).symm y)) (𝓝 (chartAt ℂ p p)) (𝓝 p) := by
    have h3 : Tendsto χ (𝓝 p) (𝓝 p) := by simpa only [ContinuousAt, hχp] using hχ
    exact h3.comp hφ
  filter_upwards [h4.eventually ((chartAt ℂ p).eventually_left_inverse (mem_chart_source ℂ p))]
    with y hy
  simp [hy, (chartAt ℂ p).left_inv (mem_chart_source ℂ p), hχp]

end Surface

variable {N : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : M → EuclideanSpace ℝ (Fin N)} {v : Parametrisation M}

variable (ι v) in
/-- The difference of a map of the surface and the curve in the Euclidean space. -/
def ambientDifference (w : v.Domain → ℝ × M) (z : v.Domain) : ℝ × EuclideanSpace ℝ (Fin N) :=
  ((w z).1 - (v.map z).1, ι (w z).2 - ι (v.map z).2)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The curve changed by the difference is the map. -/
theorem ambientCurve_add_ambientDifference (w : v.Domain → ℝ × M) (c : ℝ) (z : v.Domain) :
    ambientCurve ι v z + ambientDifference ι v w z + (c, 0) = ((w z).1 + c, ι (w z).2) := by
  refine Prod.ext ?_ ?_ <;> simp [ambientCurve, ambientDifference]

omit [IsManifold (𝓡 3) ∞ M] in
theorem IsNear.isTameAt (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι)
    (hvs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior) (hv : IsOpen v.interior)
    {w : v.Domain → ℝ × M} {b : v.Domain → ℝ} (hw : IsNear ι v w b) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) ∞ (ambientDifference ι v w) v.interior ∧
      ∀ z ∈ v.interior, IsTameAt ι v (ambientDifference ι v w) (b z) z := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) ∞ (ambientDifference ι v w)
      v.interior :=
    (contMDiffOn_ambientCurve (v := { v with map := w }) hι hw.contMDiffOn).sub
      (contMDiffOn_ambientCurve (v := v) hι hvs)
  exact ⟨h1, fun z hz => ⟨(h1.contMDiffAt (hv.mem_nhds hz)).mdifferentiableAt (by simp),
    hw.norm_sub_le z hz, fun a => hw.norm_mfderiv_le z a hz⟩⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- A map near the curve has derivative zero where the curve has. -/
theorem IsNear.hasMFDerivAt_zero (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι)
    (hι2 : ∀ x, Function.Injective (ambientDeriv ι x))
    (hvs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior) (hv : IsOpen v.interior)
    {w : v.Domain → ℝ × M} {b : v.Domain → ℝ} (hw : IsNear ι v w b) {x : v.Domain}
    (hx : x ∈ v.interior) (h0 : curveDeriv v x = 0) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => (w z).1) x 0 ∧
      HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun z => (w z).2) x 0 := by
  have hf := hasMFDerivAt_ambientCurve hι ((hvs.contMDiffAt (hv.mem_nhds hx)).mdifferentiableAt
    (by simp))
  obtain ⟨D, hD, hD'⟩ := ((hw.isTameAt hι hvs hv).2 x hx).exists_hasMFDerivAt hf
  have h1 (a : ℂ) : ambientVector ι (v.map x).2 (curveDeriv v x a) = 0 := by
    rw [h0]
    exact map_zero (ambientVector ι (v.map x).2)
  have hD0 : D = 0 := by
    refine ContinuousLinearMap.ext fun a => norm_le_zero_iff.1 ?_
    have h3 : ‖D a‖ ≤ b x * ‖ambientVector ι (v.map x).2 (curveDeriv v x a)‖ := hD' a
    rwa [h1, norm_zero, mul_zero] at h3
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N))
      (fun z => ((w z).1, ι (w z).2)) x (0 : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N)) := by
    refine ((hf.add hD).congr_of_eventuallyEq (.of_forall fun z => ?_)).congr_mfderiv
      (ContinuousLinearMap.ext fun a => ?_)
    · refine Prod.ext ?_ ?_ <;> simp [ambientCurve, ambientDifference]
    · rw [hD0]
      exact (add_zero _).trans (h1 a)
  have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (fun z => (w z).2) x :=
    (contMDiff_snd.contMDiffAt.comp x (hw.contMDiffOn.contMDiffAt
      (hv.mem_nhds hx))).mdifferentiableAt (by simp)
  have h4 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (fun z => ι (w z).2) x
      (0 : ℂ →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    (hasFDerivAt_snd.hasMFDerivAt.comp x h2).congr_mfderiv (ContinuousLinearMap.ext fun a => rfl)
  refine ⟨(hasFDerivAt_fst.hasMFDerivAt.comp x h2).congr_mfderiv (ContinuousLinearMap.ext fun a =>
    rfl), h3.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext fun a => ?_)⟩
  have h5 := hasMFDerivAt_unique ((hι.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
    h3.hasMFDerivAt) h4
  exact hι2 _ ((DFunLike.congr_fun h5 a).trans (map_zero (ambientDeriv ι (w x).2)).symm)

omit [IsManifold (𝓡 3) ∞ M] in
/-- A map near the curve, reparametrised by a map that moves the points near a critical point by
multiples of their distance, is critical there. -/
theorem IsNear.curveDeriv_eq_zero (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι)
    (hι2 : ∀ x, Function.Injective (ambientDeriv ι x))
    (hvs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior) (hv : IsOpen v.interior)
    {w : v.Domain → ℝ × M} {b : v.Domain → ℝ} (hw : IsNear ι v w b) {x : v.Domain}
    (hx : x ∈ v.interior) (h0 : curveDeriv v x = 0) {χ : v.Domain → v.Domain}
    (hχ : ContinuousAt χ x) (hχx : χ x = x)
    (hO : (fun z => chartAt ℂ x (χ z) - chartAt ℂ x x) =O[𝓝 x] fun z =>
      chartAt ℂ x z - chartAt ℂ x x) {c : ℝ} {μ : v.Domain → ℝ × M}
    (hμ : ∀ᶠ z in 𝓝 x, μ z = ((w (χ z)).1 + c, (w (χ z)).2)) :
    curveDeriv { v with map := μ } x = 0 := by
  obtain ⟨h1, h2⟩ := hw.hasMFDerivAt_zero hι hι2 hvs hv hx h0
  have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => (μ z).1) x (0 : ℂ →L[ℝ] ℝ) := by
    refine (((hasMFDerivAt_comp_of_isBigO h1 hχ hχx hO).add
      (hasMFDerivAt_const c x)).congr_of_eventuallyEq (hμ.mono fun z hz => by rw [hz]; rfl)
        ).congr_mfderiv (ContinuousLinearMap.ext fun a => add_zero _)
  have h4 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun z => (μ z).2) x 0 := by
    refine (hasMFDerivAt_comp_of_isBigO h2 hχ hχx hO).congr_of_eventuallyEq (hμ.mono fun z hz => ?_)
    change (μ z).2 = (w (χ z)).2
    rw [hz]
  refine ContinuousLinearMap.ext fun a => Prod.ext ?_ ?_
  · exact DFunLike.congr_fun h3.mfderiv a
  · exact DFunLike.congr_fun h4.mfderiv a

end FarFloer.Taubes
