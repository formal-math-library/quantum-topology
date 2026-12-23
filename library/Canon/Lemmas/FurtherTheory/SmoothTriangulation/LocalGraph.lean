/-
An embedded manifold is locally a graph over a ball.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Local graphs of embedded manifolds

Let `e` be a smooth map of a manifold without boundary to a vector space whose differential at
`x` is injective.  A linear map `π` of the vector space to `ℝⁿ` composed with `e` is a chart near
`x`; so a topological embedding shows its image near `e x` as the graph of a `C¹` section of `π`.

## Main results

* `FurtherTheory.SmoothTriangulation.exists_linear_chart`: the linear map and the chart.
* `FurtherTheory.SmoothTriangulation.exists_graph`: the graph.
-/

open Set Filter Manifold Topology
open scoped ContDiff

namespace FurtherTheory.SmoothTriangulation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Near a point where a smooth map `e` to a vector space has an injective differential, a linear
map composed with `e` is a chart: seen in the chart of the manifold at the point, it is a
diffeomorphism of open sets. -/
theorem exists_linear_chart {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e) (x : M)
    (hx : Function.Injective (mfderiv I 𝓘(ℝ, F) e x)) :
    ∃ (π : F →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ))
      (ι : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] F)
      (Ψ : OpenPartialHomeomorph E (Fin (Module.finrank ℝ E) → ℝ)),
      (∀ y, π (ι y) = y) ∧ extChartAt I x x ∈ Ψ.source ∧ Ψ.source ⊆ (extChartAt I x).target ∧
        (∀ z, Ψ z = π (e ((extChartAt I x).symm z))) ∧ ContDiffOn ℝ 1 Ψ.symm Ψ.target := by
  set φ := extChartAt I x
  have hφ : IsOpen φ.target := isOpen_extChartAt_target x
  have hφx : φ x ∈ φ.target := mem_extChartAt_target x
  let f : E → F := fun z => e (φ.symm z)
  have hf : ContDiffOn ℝ ∞ f φ.target :=
    (he.comp_contMDiffOn (contMDiffOn_extChartAt_symm (n := ∞) x)).contDiffOn
  have hfx : ContDiffAt ℝ ∞ f (φ x) := hf.contDiffAt (hφ.mem_nhds hφx)
  -- the differential of `e` in the chart
  obtain ⟨D, hD, hinj⟩ : ∃ D : E →L[ℝ] F, HasFDerivAt f D (φ x) ∧ Function.Injective D := by
    have hA := isInvertible_mfderivWithin_extChartAt_symm (I := I) hφx
    have hxx : φ.symm (φ x) = x := extChartAt_to_inv x
    have he' := ((he.mdifferentiable (by simp)) (φ.symm (φ x))).hasMFDerivAt
    have h := he'.comp_hasMFDerivWithinAt (φ x)
      (mdifferentiableWithinAt_extChartAt_symm hφx).hasMFDerivWithinAt
    rw [I.range_eq_univ, hasMFDerivWithinAt_univ, hasMFDerivAt_iff_hasFDerivAt] at h
    refine ⟨_, h, ?_⟩
    rw [I.range_eq_univ] at hA
    have h1 : Function.Injective (mfderiv I 𝓘(ℝ, F) e (φ.symm (φ x))) := by rwa [hxx]
    exact h1.comp hA.injective
  let b : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFunL
  obtain ⟨p, hp⟩ := (D : E →ₗ[ℝ] F).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  have hpD : ∀ z, p (D z) = z := fun z => LinearMap.congr_fun hp z
  let π : F →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (b : E →L[ℝ] _).comp p.toContinuousLinearMap
  let ψ : E → (Fin (Module.finrank ℝ E) → ℝ) := fun z => π (f z)
  have hψ : ContDiffAt ℝ 1 ψ (φ x) := π.contDiff.contDiffAt.comp _ (hfx.of_le (by simp))
  have hψ' : HasFDerivAt ψ (b : E →L[ℝ] _) (φ x) := by
    have h := π.hasFDerivAt.comp (φ x) hD
    have hb : π.comp D = (b : E →L[ℝ] _) := ContinuousLinearMap.ext fun z => by
      simp [π, hpD]
    rwa [hb] at h
  let Ψ₀ := hψ.toOpenPartialHomeomorph ψ hψ' one_ne_zero
  have hx₀ : φ x ∈ Ψ₀.source := hψ.mem_toOpenPartialHomeomorph_source hψ' one_ne_zero
  obtain ⟨u, hu, huo, hxu⟩ := eventually_nhds_iff.1
    ((hψ.to_localInverse hψ' one_ne_zero).eventually (by simp))
  have hs : IsOpen (φ.target ∩ (Ψ₀.source ∩ Ψ₀ ⁻¹' u)) := hφ.inter (Ψ₀.isOpen_inter_preimage huo)
  refine ⟨π, D.comp (b.symm : _ →L[ℝ] E), Ψ₀.restrOpen _ hs, fun y => ?_, ⟨hx₀, hφx, hx₀, hxu⟩,
    fun z hz => hz.2.1, fun z => rfl, fun y hy => ?_⟩
  · simp [π, hpD]
  · have h : Ψ₀.symm y ∈ Ψ₀.source ∩ (φ.target ∩ (Ψ₀.source ∩ Ψ₀ ⁻¹' u)) :=
      (Ψ₀.restrOpen _ hs).map_target hy
    have hy' : y ∈ u := by
      have := h.2.2.2
      rwa [mem_preimage, Ψ₀.right_inv hy.1] at this
    exact (hu y hy').contDiffWithinAt

/-- **An embedded manifold is locally a graph.**  Near each of its points the image of an
embedding with injective differentials is the image of a ball under a `C¹` section of a linear
map, which is defined on the whole space `ℝⁿ`. -/
theorem exists_graph {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e) (hemb : IsInducing e) (x : M)
    (hx : Function.Injective (mfderiv I 𝓘(ℝ, F) e x)) :
    ∃ (π : F →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)) (g : (Fin (Module.finrank ℝ E) → ℝ) → F)
      (y₀ : Fin (Module.finrank ℝ E) → ℝ) (r : ℝ) (V : Set F),
      0 < r ∧ ContDiff ℝ 1 g ∧ (∀ y, π (g y) = y) ∧ g y₀ = e x ∧ IsOpen V ∧
        range e ∩ V = g '' Metric.ball y₀ r := by
  obtain ⟨π, ι, Ψ, hι, hxΨ, hΨ, hΨe, hsymm⟩ := exists_linear_chart he x hx
  set φ := extChartAt I x
  let f : E → F := fun z => e (φ.symm z)
  have hf : ContDiffOn ℝ ∞ f φ.target :=
    (he.comp_contMDiffOn (contMDiffOn_extChartAt_symm (n := ∞) x)).contDiffOn
  let g₀ : (Fin (Module.finrank ℝ E) → ℝ) → F := fun y => f (Ψ.symm y)
  have hg₀ : ContDiffOn ℝ 1 g₀ Ψ.target :=
    (hf.of_le (by simp)).comp hsymm fun y hy => hΨ (Ψ.map_target hy)
  have hπg₀ : ∀ y ∈ Ψ.target, π (g₀ y) = y := fun y hy => by
    rw [← hΨe, Ψ.right_inv hy]
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 Ψ.open_target _ (Ψ.map_source hxΨ)
  set y₀ := Ψ (φ x)
  let χ : ContDiffBump y₀ := ⟨R / 3, R / 2, by positivity, by linarith⟩
  have hχ : ∀ y, y ∉ Ψ.target → ∀ᶠ z in 𝓝 y, χ z = 0 := fun y hy => by
    have h : R / 2 < dist y y₀ := by
      by_contra h
      exact hy (hball (Metric.mem_ball.2 (by linarith)))
    filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds h]
      with z hz using χ.zero_of_le_dist hz.le
  let g : (Fin (Module.finrank ℝ E) → ℝ) → F := fun y => ι y + χ y • (g₀ y - ι y)
  have hgg₀ : ∀ y ∈ Metric.ball y₀ (R / 3), g y = g₀ y := fun y hy => by
    simp only [g, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_smul,
      add_sub_cancel]
  have htarget : Metric.ball y₀ (R / 3) ⊆ Ψ.target :=
    (Metric.ball_subset_ball (by linarith)).trans hball
  -- the part of the manifold over the ball is open
  let U : Set M := φ.source ∩ φ ⁻¹' (Ψ.source ∩ Ψ ⁻¹' Metric.ball y₀ (R / 3))
  have hU : IsOpen U := (continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) (Ψ.isOpen_inter_preimage Metric.isOpen_ball)
  obtain ⟨V, hV, hVU⟩ := hemb.isOpen_iff.1 hU
  refine ⟨π, g, y₀, R / 3, V, by positivity, ?_, fun y => ?_, ?_, hV, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun y => ι.contDiff.contDiffAt.add ?_
    by_cases hy : y ∈ Ψ.target
    · exact χ.contDiff.contDiffAt.smul
        ((hg₀.contDiffAt (Ψ.open_target.mem_nhds hy)).sub ι.contDiff.contDiffAt)
    · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [hχ y hy] with z hz using by rw [hz, zero_smul]
  · by_cases hy : y ∈ Ψ.target
    · simp only [g, map_add, map_smul, map_sub, hι, hπg₀ y hy, sub_self, smul_zero, add_zero]
    · simp only [g, (hχ y hy).self_of_nhds, zero_smul, add_zero, hι]
  · rw [hgg₀ _ (Metric.mem_ball_self (by positivity))]
    change e (φ.symm (Ψ.symm (Ψ (φ x)))) = e x
    rw [Ψ.left_inv hxΨ, extChartAt_to_inv]
  · ext q
    constructor
    · rintro ⟨⟨m, rfl⟩, hm⟩
      have hmU : m ∈ U := hVU ▸ hm
      refine ⟨Ψ (φ m), hmU.2.2, ?_⟩
      rw [hgg₀ _ hmU.2.2]
      change e (φ.symm (Ψ.symm (Ψ (φ m)))) = e m
      rw [Ψ.left_inv hmU.2.1, φ.left_inv hmU.1]
    · rintro ⟨y, hy, rfl⟩
      have hs := Ψ.map_target (htarget hy)
      have hm : φ.symm (Ψ.symm y) ∈ U := by
        refine ⟨φ.map_target (hΨ hs), ?_⟩
        rw [mem_preimage, φ.right_inv (hΨ hs)]
        exact ⟨hs, by rwa [mem_preimage, Ψ.right_inv (htarget hy)]⟩
      rw [hgg₀ y hy]
      exact ⟨mem_range_self _, (hVU ▸ hm : _ ∈ e ⁻¹' V)⟩

end FurtherTheory.SmoothTriangulation
