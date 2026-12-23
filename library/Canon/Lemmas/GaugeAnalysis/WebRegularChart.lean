/-
The charts of a bifold atlas at regular points are local diffeomorphisms with smooth inverses.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Canon.InstantonFloer.Webs.Bifold
import Canon.Lemmas.GaugeAnalysis.BifoldSigns

/-!
# Bifold charts at regular points

At a free point of the domain a chart of a bifold atlas has a smooth inverse on an open set of the
manifold.  So maps into the regular part lift smoothly, two changes of charts with one value at a
regular point agree near it, and their Jacobians are invertible.

## Main results

* `GaugeAnalysis.isOpen_isRegularPoint`: the regular points of a chart form an open set.
* `GaugeAnalysis.exists_chartInverse`: the smooth local inverse of a chart.
* `GaugeAnalysis.exists_lift_regular`: changes of charts between regular points.
* `GaugeAnalysis.lift_eventuallyEq`, `GaugeAnalysis.det_jacobian_lift_ne_zero`: their uniqueness and
  their Jacobians.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- The regular points of a chart form an open set. -/
theorem isOpen_isRegularPoint (A : BifoldAtlas n I M S) (i : A.Index) :
    IsOpen {x | A.IsRegularPoint i x} :=
  (A.isOpen_domain i).inter (isOpen_setOf_isFree _)

/-- A point of a chart is regular exactly when it lies over a point off the singular set. -/
theorem isRegularPoint_iff {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) :
    A.IsRegularPoint i x ↔ A.chart i x ∉ S := by
  rw [A.chart_mem_iff i x hx, not_not]
  exact ⟨And.right, fun h => ⟨hx, h⟩⟩

/-- A point of a chart over the image of a regular point is regular. -/
theorem isRegularPoint_of_chart_eq {i j : A.Index} {x y : Coord n} (hx : A.IsRegularPoint i x)
    (hy : y ∈ A.domain j) (h : A.chart i x = A.chart j y) : A.IsRegularPoint j y := by
  rw [isRegularPoint_iff hy, ← h]
  exact (isRegularPoint_iff hx.1).1 hx

/-- Over every point off the singular set lies a regular point of some chart. -/
theorem exists_isRegularPoint (A : BifoldAtlas n I M S) {m : M} (hm : m ∉ S) :
    ∃ i x, A.IsRegularPoint i x ∧ A.chart i x = m := by
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart m
  exact ⟨i, x, (isRegularPoint_iff hx).2 hm, rfl⟩

variable [IsManifold I ∞ M]

/-- **The inverse of a chart near a regular point.**  A regular point has an open neighbourhood of
regular points with open image on which the chart has a smooth inverse. -/
theorem exists_chartInverse (A : BifoldAtlas n I M S) {i : A.Index} {x : Coord n}
    (hx : A.IsRegularPoint i x) :
    ∃ (V : Set (Coord n)) (τ : M → Coord n), IsOpen V ∧ x ∈ V ∧
      V ⊆ {r | A.IsRegularPoint i r} ∧ IsOpen (A.chart i '' V) ∧
      (∀ r ∈ V, τ (A.chart i r) = r) ∧
      ContMDiffOn I 𝓘(ℝ, Coord n) ∞ τ (A.chart i '' V) := by
  set p := A.chart i x with hp
  set O : Set (Coord n) := {r | A.IsRegularPoint i r} ∩ A.chart i ⁻¹' (extChartAt I p).source
    with hO
  have hcont : ContinuousOn (A.chart i) {r | A.IsRegularPoint i r} :=
    (A.continuousOn_chart i).mono fun r hr => hr.1
  have hOo : IsOpen O :=
    hcont.isOpen_inter_preimage (isOpen_isRegularPoint A i) (isOpen_extChartAt_source p)
  have hxO : x ∈ O := ⟨hx, mem_extChartAt_source p⟩
  have hbij : Function.Bijective
      (fderiv ℝ (extChartAt I p ∘ A.chart i) x : Coord n → E) := by
    have h1 := (A.contMDiffAt_chart i x hx.1 hx.2).mdifferentiableAt (n := ∞) (by simp)
    have h2 := h1.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, id, ModelWithCorners.range_eq_univ] at h2
    let G : Coord n →L[ℝ] E := mfderiv 𝓘(ℝ, Coord n) I (A.chart i) x
    have h3 : HasFDerivAt (extChartAt I p ∘ A.chart i) G x := h2.hasFDerivAt univ_mem
    rw [h3.fderiv]
    exact A.bijective_mfderiv i x hx.1 hx.2
  set D : Coord n ≃L[ℝ] E :=
    { LinearEquiv.ofBijective (fderiv ℝ (extChartAt I p ∘ A.chart i) x : Coord n →ₗ[ℝ] E) hbij with
      continuous_toFun := (fderiv ℝ (extChartAt I p ∘ A.chart i) x).continuous
      continuous_invFun := by
        have : FiniteDimensional ℝ E :=
          (LinearEquiv.ofBijective (fderiv ℝ (extChartAt I p ∘ A.chart i) x : Coord n →ₗ[ℝ] E)
            hbij).finiteDimensional
        exact LinearMap.continuous_of_finiteDimensional
          (LinearEquiv.ofBijective (fderiv ℝ (extChartAt I p ∘ A.chart i) x : Coord n →ₗ[ℝ] E)
            hbij).symm.toLinearMap } with hD
  set g : Coord n → Coord n := fun r => D.symm (extChartAt I p (A.chart i r)) with hg
  have hgd : ∀ r ∈ O, ContDiffAt ℝ ∞ g r := fun r hr => by
    refine D.symm.contDiff.contDiffAt.comp r ?_
    refine contMDiffAt_iff_contDiffAt.1 ?_
    refine ContMDiffAt.comp (I' := I) r ?_ (A.contMDiffAt_chart i r hr.1.1 hr.1.2)
    exact contMDiffAt_extChartAt' (by rw [← extChartAt_source I p]; exact hr.2)
  have hge : fderiv ℝ g x = ContinuousLinearMap.id ℝ (Coord n) := by
    rw [hg, show (fun r => D.symm (extChartAt I p (A.chart i r))) =
      D.symm ∘ (extChartAt I p ∘ A.chart i) from rfl, D.symm.comp_fderiv]
    ext v : 1
    exact D.symm_apply_apply v
  have hf' : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ (Coord n) : Coord n ≃L[ℝ] Coord n) :
      Coord n →L[ℝ] Coord n) x := by
    have := ((hgd x hxO).differentiableAt (by simp)).hasFDerivAt
    rwa [hge] at this
  set P := (hgd x hxO).toOpenPartialHomeomorph g hf' (by simp) with hP
  have hdetc : ContinuousOn (fun r => (fderiv ℝ g r).det) O := fun r hr =>
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hgd r hr).continuousAt_fderiv (by simp))).continuousWithinAt
  set V : Set (Coord n) := P.source ∩ {r ∈ O | (fderiv ℝ g r).det ≠ 0} with hV
  have hVo : IsOpen V :=
    P.open_source.inter (hdetc.isOpen_inter_preimage hOo isOpen_ne)
  refine ⟨V, fun m => P.symm (D.symm (extChartAt I p m)), hVo,
    ⟨(hgd x hxO).mem_toOpenPartialHomeomorph_source hf' (by simp), hxO, by rw [hge]; simp [ContinuousLinearMap.det]⟩,
    fun r hr => hr.2.1.1, A.isOpen_image i V hVo fun r hr => hr.2.1.1.1,
    fun r hr => P.left_inv hr.1, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hT : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I p) (A.chart i r) :=
    contMDiffAt_extChartAt' (by rw [← extChartAt_source I p]; exact hr.2.1.2)
  refine ContDiffAt.comp_contMDiffAt (g := fun e => P.symm (D.symm e)) ?_ hT
  refine ContDiffAt.comp _ ?_ D.symm.contDiff.contDiffAt
  have hinj : Function.Injective (fderiv ℝ g r : Coord n →ₗ[ℝ] Coord n) :=
    LinearMap.ker_eq_bot.1 (by_contra fun h =>
      hr.2.2 (LinearMap.det_eq_zero_iff_ker_ne_bot.2 h))
  refine P.contDiffAt_symm (P.map_source hr.1)
    (f₀' := (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv) ?_ ?_
  · rw [show D.symm (extChartAt I p (A.chart i r)) = P r from rfl, P.left_inv hr.1]
    exact ((hgd r hr.2.1).differentiableAt (by simp)).hasFDerivAt
  · rw [show D.symm (extChartAt I p (A.chart i r)) = P r from rfl, P.left_inv hr.1]
    exact hgd r hr.2.1

omit [IsManifold I ∞ M] in
/-- Two regular points over one point are matched by a change of charts between regular points. -/
theorem exists_lift_regular {i j : A.Index} {x y : Coord n} (hx : A.IsRegularPoint i x)
    (hy : y ∈ A.domain j) (h : A.chart i x = A.chart j y) :
    ∃ U ψ, A.IsLift i j U ψ ∧ x ∈ U ∧ ψ x = y ∧
      ∀ r ∈ U, A.IsRegularPoint i r ∧ A.IsRegularPoint j (ψ r) := by
  obtain ⟨U, ψ, hU, hxU, hUd, hψx, hmaps, hψ, hlift⟩ := A.exists_lift i j x hx.1 y hy h
  refine ⟨U ∩ {r | A.IsRegularPoint i r}, ψ,
    ⟨hU.inter (isOpen_isRegularPoint A i), fun r hr => hUd hr.1, fun r hr => hmaps hr.1,
      hψ.mono inter_subset_left, fun r hr => hlift r hr.1⟩, ⟨hxU, hx⟩, hψx, fun r hr =>
      ⟨hr.2, isRegularPoint_of_chart_eq hr.2 (hmaps hr.1) (hlift r hr.1).symm⟩⟩

/-- Changes of charts with one value at a regular point agree near it. -/
theorem lift_eventuallyEq {i j : A.Index} {U U' : Set (Coord n)} {ψ ψ' : Coord n → Coord n}
    {x : Coord n} (h : A.IsLift i j U ψ) (h' : A.IsLift i j U' ψ') (hx : A.IsRegularPoint i x)
    (hU : x ∈ U) (hU' : x ∈ U') (he : ψ x = ψ' x) : ψ =ᶠ[𝓝 x] ψ' := by
  obtain ⟨V, τ, hVo, hyV, -, -, hτ, -⟩ := exists_chartInverse A
    (isRegularPoint_of_chart_eq hx (h.2.2.1 hU) (h.2.2.2.2 x hU).symm)
  filter_upwards [h.1.mem_nhds hU, h'.1.mem_nhds hU',
    (h.2.2.2.1.continuousOn.continuousAt (h.1.mem_nhds hU)).preimage_mem_nhds (hVo.mem_nhds hyV),
    (h'.2.2.2.1.continuousOn.continuousAt (h'.1.mem_nhds hU')).preimage_mem_nhds
      (hVo.mem_nhds (he ▸ hyV))] with r hr hr' hrV hrV'
  rw [← hτ _ hrV, ← hτ _ hrV', h.2.2.2.2 r hr, h'.2.2.2.2 r hr']

omit [IsManifold I ∞ M] in
/-- The Jacobian of a change of charts at a regular point is invertible. -/
theorem det_jacobian_lift_ne_zero {i j : A.Index} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (h : A.IsLift i j U ψ) {x : Coord n} (hU : x ∈ U) (hx : A.IsRegularPoint i x) :
    (jacobian ψ x).det ≠ 0 := by
  have hψ := (h.2.2.2.1.contDiffAt (h.1.mem_nhds hU)).differentiableAt (by simp)
  have hy := isRegularPoint_of_chart_eq hx (h.2.2.1 hU) (h.2.2.2.2 x hU).symm
  have hev : A.chart i =ᶠ[𝓝 x] A.chart j ∘ ψ := by
    filter_upwards [h.1.mem_nhds hU] with r hr
    exact (h.2.2.2.2 r hr).symm
  have hinj : Function.Injective (fderiv ℝ ψ x) := by
    have hc : MDifferentiableAt 𝓘(ℝ, Coord n) I (A.chart j) (ψ x) :=
      (A.contMDiffAt_chart j _ hy.1 hy.2).mdifferentiableAt (by simp)
    have hb := (A.bijective_mfderiv i x hx.1 hx.2).1
    rw [hev.mfderiv_eq, mfderiv_comp x hc hψ.mdifferentiableAt, mfderiv_eq_fderiv] at hb
    exact fun v w hvw => hb (congrArg (mfderiv 𝓘(ℝ, Coord n) I (A.chart j) (ψ x)) hvw)
  have hJ : jacobian ψ x = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ ψ x : Coord n →ₗ[ℝ] Coord n) := by
    ext ν μ
    simp [jacobian, LinearMap.toMatrix_apply]
  rw [hJ, LinearMap.det_toMatrix]
  exact fun h0 => LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0 (LinearMap.ker_eq_bot.2 hinj)

end GaugeAnalysis

end
