/-
The singular part of a local propagator kernel.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Forms
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.SectionChange
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.ChartPairForm
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.KernelOn
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.ParametrixPolar
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.SmoothCover
import Canon.Lemmas.Gauge.AxelrodSinger.ParallelSection

/-!
# The singular part of a local kernel

A two-form on pairs of coordinates in one chart, cut off in the second point and multiplied by a
bilinear form on the Lie algebra, is read along a section and extended equivariantly.  It is
smooth off the diagonal over first points in the chart, and where the cut-off is one it has the
polar extension of the form, the value on the face multiplied by the bilinear form.

## Main definitions

* `Gauge.AxelrodSinger.singularValues`: the values along the section.
* `Gauge.AxelrodSinger.singularKernel`: the kernel.

## Main results

* `Gauge.AxelrodSinger.contDiffOn_singularKernel`: the smoothness.
* `Gauge.AxelrodSinger.hasPolarExtensionOn_singularKernel`: the polar extension.
* `Gauge.AxelrodSinger.contDiffOn_parametrixForm`,
  `Gauge.AxelrodSinger.hasPolarExtensionOn_singularKernel_parametrixForm`: the parametrix.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cut-off two-form of the chart at `c`, times a bilinear form on the Lie algebra. -/
def singularValues [IsManifold (𝓡 3) ∞ M] (c : M) (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Bc : E →L[ℝ] E →L[ℝ] ℝ)
    (Ω : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
    (x y : M) : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.toSpanSingleton ℝ Bc).compContinuousAlternatingMap
    (show (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ from
      (extChartAt (𝓡 3) c).source.indicator (fun y => χ (extChartAt (𝓡 3) c y)) y •
        chartPairForm c Ω (x, y))

variable [IsManifold (𝓡 3) ∞ M] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle G M}

variable (I) in
/-- The equivariant kernel with the cut-off two-form as values along the section `σ`. -/
def singularKernel (σ : M → P.E) (c : M) (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Bc : E →L[ℝ] E →L[ℝ] ℝ)
    (Ω : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ) :
    P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ) :=
  equivariantKernel I σ σ (singularValues c χ Bc Ω)

variable {σ : M → P.E} {c : M} {χ : E₃ → ℝ} {Bc : E →L[ℝ] E →L[ℝ] ℝ}
  {Ω : E₃ × E₃ → (E₃ × E₃) [⋀^Fin 2]→L[ℝ] ℝ}

/-- **The kernel is equivariant.** -/
theorem singularKernel_equivariant (hσ : ∀ x, P.proj (σ x) = x) (a b : G) (p q : P.E)
    (v : Fin 2 → E₃ × E₃) (ξ ζ : E) :
    singularKernel I σ c χ Bc Ω (op a • p) (op b • q) v ξ ζ =
      singularKernel I σ c χ Bc Ω p q v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ) :=
  equivariantKernel_equivariant hσ hσ _ a b p q v ξ ζ

/-- **The values of the kernel** on two translates of the section. -/
theorem singularKernel_apply (hσ : ∀ x, P.proj (σ x) = x) (x y : M) (a b : G)
    (v : Fin 2 → E₃ × E₃) (ξ ζ : E) :
    singularKernel I σ c χ Bc Ω (op a • σ x) (op b • σ y) v ξ ζ =
      singularValues c χ Bc Ω x y v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ) :=
  equivariantKernel_apply hσ hσ _ x y a b v ξ ζ

/-- The kernel on the section itself. -/
theorem singularKernel_section (hσ : ∀ x, P.proj (σ x) = x) (x y : M) :
    singularKernel I σ c χ Bc Ω (σ x) (σ y) = singularValues c χ Bc Ω x y := by
  refine ContinuousAlternatingMap.ext fun v => ContinuousLinearMap.ext fun ξ =>
    ContinuousLinearMap.ext fun ζ => ?_
  have h := singularKernel_apply (I := I) (c := c) (χ := χ) (Bc := Bc) (Ω := Ω) hσ x y 1 1 v ξ ζ
  rw [op_one, one_smul, one_smul] at h
  refine h.trans (congrArg₂ (fun a b => singularValues c χ Bc Ω x y v a b) ?_ ?_) <;>
    exact adjointMap_one_apply I _

omit [FiniteDimensional ℝ E] in
/-- The values vanish where the cut-off does. -/
theorem singularValues_eq_zero {x y : M}
    (h : y ∈ (extChartAt (𝓡 3) c).source → χ (extChartAt (𝓡 3) c y) = 0) :
    singularValues c χ Bc Ω x y = 0 := by
  have h0 : (extChartAt (𝓡 3) c).source.indicator (fun y => χ (extChartAt (𝓡 3) c y)) y = 0 :=
    indicator_apply_eq_zero.2 h
  simp only [singularValues, h0, zero_smul]
  exact ContinuousAlternatingMap.ext fun v => map_zero (ContinuousLinearMap.toSpanSingleton ℝ Bc)

omit [FiniteDimensional ℝ E] in
/-- The reading of the values in the chart. -/
theorem singularValues_eq_chartPairForm {x y : M} (hy : y ∈ (extChartAt (𝓡 3) c).source) :
    singularValues c χ Bc Ω x y =
      (ContinuousLinearMap.toSpanSingleton ℝ Bc).compContinuousAlternatingMap
      (show (E₃ × E₃) [⋀^Fin 2]→L[ℝ] ℝ from chartPairForm c (fun w => χ w.2 • Ω w) (x, y)) := by
  refine ContinuousAlternatingMap.ext fun v =>
    congrArg (ContinuousLinearMap.toSpanSingleton ℝ Bc) ?_
  show (extChartAt (𝓡 3) c).source.indicator (fun y => χ (extChartAt (𝓡 3) c y)) y *
    chartPairForm c Ω (x, y) v = chartPairForm c (fun w => χ w.2 • Ω w) (x, y) v
  rw [indicator_of_mem hy, chartPairForm, chartPairForm]
  refine (congrArg (χ (extChartAt (𝓡 3) c y) * ·) (Manifold.pullback_apply _ _ _ _)).trans ?_
  refine (?_ : _ = _).trans (Manifold.pullback_apply _ _ _ _).symm
  rw [extChartAt_prod]
  rfl

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {U V : Set M} {s : M → P.E}

/-- The reading of a component along a section that agrees with `σ` at the two points. -/
theorem formInChartB_kernelComponent (hσ : ∀ x, P.proj (σ x) = x) {ξ ζ : E} {w : E₃ × E₃}
    (h1 : w.1 ∈ (extChartAt (𝓡 3) c).target) (h2 : w.2 ∈ (extChartAt (𝓡 3) c).target)
    (hs1 : σ ((extChartAt (𝓡 3) c).symm w.1) = s ((extChartAt (𝓡 3) c).symm w.1))
    (hs2 : σ ((extChartAt (𝓡 3) c).symm w.2) = s ((extChartAt (𝓡 3) c).symm w.2)) :
    Manifold.formInChartB ((𝓡 3).prod (𝓡 3)) (c, c)
      (kernelComponent (singularKernel I σ c χ Bc Ω) s ξ ζ) w = (Bc ξ ζ * χ w.2) • Ω w := by
  rw [mul_smul, ← formInChartB_chartPairForm c (fun w => χ w.2 • Ω w) (w := w) h1 h2]
  refine ContinuousAlternatingMap.ext fun v => ?_
  have key : ∀ (z : M × M) (u : Fin 2 → E₃ × E₃),
      z = ((extChartAt (𝓡 3) c).symm w.1, (extChartAt (𝓡 3) c).symm w.2) →
      kernelComponent (singularKernel I σ c χ Bc Ω) s ξ ζ z u =
        Bc ξ ζ * chartPairForm c (fun w => χ w.2 • Ω w) z u := by
    intro z u hz
    subst hz
    show singularKernel I σ c χ Bc Ω (s ((extChartAt (𝓡 3) c).symm w.1))
      (s ((extChartAt (𝓡 3) c).symm w.2)) u ξ ζ = _
    rw [← hs1, ← hs2, singularKernel_section hσ,
      singularValues_eq_chartPairForm ((extChartAt (𝓡 3) c).map_target h2)]
    exact mul_comm _ _
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  refine (Manifold.formInChart_apply (c, c) _ w v).trans ((key _ _ ?_).trans
    (congrArg (Bc ξ ζ * ·) (Manifold.formInChart_apply (c, c) _ w v).symm))
  rw [extChartAt_prod]
  rfl

/-- **The polar extension**: where the cut-off is one it is that of the two-form, times the
bilinear form. -/
theorem hasPolarExtensionOn_singularKernel {B : LinearMap.BilinForm ℝ E}
    {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) univ}
    (hσ : ∀ x, P.proj (σ x) = x) (hsU : ∀ x ∈ U, σ x = s x) (hB : ∀ ξ ζ, Bc ξ ζ = B ξ ζ)
    (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ x ∈ V, χ (extChartAt (𝓡 3) c x) = 1)
    {F₀ : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] ℝ}
    (hF : ContDiffOn ℝ ∞ F₀ {q | q.1 ∈ (extChartAt (𝓡 3) c).target ∧
      (Manifold.polarMap q).2 ∈ (extChartAt (𝓡 3) c).target ∧ q.2.2 ≠ 0})
    (hoff : ∀ q : PolarSpace, q.1 ∈ (extChartAt (𝓡 3) c).target →
      (Manifold.polarMap q).2 ∈ (extChartAt (𝓡 3) c).target → q.2.2 ≠ 0 → 0 < q.2.1 →
      F₀ q = (Ω (Manifold.polarMap q)).compContinuousLinearMap (fderiv ℝ Manifold.polarMap q))
    (hface : ∀ q : PolarSpace, q.1 ∈ (extChartAt (𝓡 3) c).target → q.2.2 ≠ 0 → q.2.1 = 0 →
      ∀ a b : PolarSpace, a.2.1 = 0 → b.2.1 = 0 → b.1 = 0 →
        F₀ q ![a, b] = -angularForm (fun q => Manifold.framedDirection c τ (q.1, q.2.2))
          (polarConnection hτ c) q ![a, b]) :
    HasPolarExtensionOn B hτ c U V s (singularKernel I σ c χ Bc Ω) := by
  intro ξ ζ
  refine ⟨fun q => (Bc ξ ζ * χ (Manifold.polarMap q).2) • F₀ q, ?_, fun q hq hV hr => ?_,
    fun q hq hV h0 a b ha hb hb1 => ?_⟩
  · exact ((contDiff_const.mul (hχ.comp (contDiff_snd.comp contDiff_polarMap))).contDiffOn.smul
      hF).mono fun q hq => ⟨hq.1.1, hq.1.2.1, hq.1.2.2.2.2⟩
  · obtain ⟨h1, h2, hU1, hU2, hu⟩ := hq
    rw [pullback_chartPair_eq h1 h2]
    show (Bc ξ ζ * χ (Manifold.polarMap q).2) • F₀ q = _
    rw [hoff q h1 h2 hu hr]
    rw [formInChartB_kernelComponent hσ (w := Manifold.polarMap q) h1 h2 (hsU _ hU1) (hsU _ hU2)]
    rfl
  · obtain ⟨h1, h2, hU1, hU2, hu⟩ := hq
    show (Bc ξ ζ * χ (Manifold.polarMap q).2) * F₀ q ![a, b] = _
    have hy : (Manifold.polarMap q).2 = q.1 := by simp [Manifold.polarMap, h0]
    have h := hχ1 _ hV
    rw [show (chartPair c q).1 = (extChartAt (𝓡 3) c).symm q.1 from rfl,
      (extChartAt (𝓡 3) c).right_inv h1] at h
    rw [hy, h, mul_one, hface q h1 hu h0 a b ha hb hb1, hB, mul_neg]

omit [FiniteDimensional ℝ E] in
/-- The cut-off two-form is smooth off the diagonal in every chart, at pairs in the chart. -/
theorem contDiffWithinAt_singularValues (hχ : ContDiff ℝ ∞ χ)
    (hΩ : ContDiffOn ℝ ∞ Ω {w | w.1 ∈ (extChartAt (𝓡 3) c).target ∧
      w.2 ∈ (extChartAt (𝓡 3) c).target ∧ w.1 ≠ w.2})
    {z : M × M} (h1 : z.1 ∈ (extChartAt (𝓡 3) c).source)
    (h2 : z.2 ∈ (extChartAt (𝓡 3) c).source) (hne : z.1 ≠ z.2)
    {η : (z : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) z [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    (hη : ∀ᶠ m in 𝓝 z, η m = singularValues c χ Bc Ω m.1 m.2) :
    ContDiffWithinAt ℝ ∞
      (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) ((𝓡 3).prod (𝓡 3)) z η)
      (range ((𝓡 3).prod (𝓡 3))) (extChartAt ((𝓡 3).prod (𝓡 3)) z z) := by
  set φ := extChartAt (𝓡 3) c with hφ
  set O : Set (E₃ × E₃) := {w | w.1 ∈ φ.target ∧ w.2 ∈ φ.target ∧ w.1 ≠ w.2} with hOdef
  have hO : IsOpen O := ((isOpen_extChartAt_target c).preimage continuous_fst).inter
    (((isOpen_extChartAt_target c).preimage continuous_snd).inter
      (isOpen_ne_fun continuous_fst continuous_snd))
  set η₀ := chartPairForm c (fun w => χ w.2 • Ω w) with hη₀
  have h : ContDiffOn ℝ ∞ (Manifold.formInChartB ((𝓡 3).prod (𝓡 3)) (c, c) η₀) O :=
    (((hχ.comp contDiff_snd).contDiffOn.smul hΩ).congr fun w hw =>
      formInChartB_chartPairForm c _ hw.1 hw.2.1)
  have hz : z ∈ (extChartAt ((𝓡 3).prod (𝓡 3)) (c, c)).source ∧
      extChartAt ((𝓡 3).prod (𝓡 3)) (c, c) z ∈ O := by
    rw [extChartAt_prod]
    exact ⟨⟨h1, h2⟩, φ.map_source h1, φ.map_source h2, φ.injOn.ne h1 h2 hne⟩
  have hsm : ContDiffWithinAt ℝ ∞ (Manifold.formInChartB ((𝓡 3).prod (𝓡 3)) z η₀)
      (range ((𝓡 3).prod (𝓡 3))) (extChartAt ((𝓡 3).prod (𝓡 3)) z z) := by
    set e := extChartAt ((𝓡 3).prod (𝓡 3)) (c, c)
    set S : Set (M × M) := e.source ∩ e ⁻¹' O
    have hSo : IsOpen S := (continuousOn_extChartAt (c, c)).isOpen_inter_preimage
      (isOpen_extChartAt_source (c, c)) hO
    have hon := contDiffOn_formInChartB_of_chart (c, c) hO h z (S := S) fun m hm => hm
    have hmem : extChartAt ((𝓡 3).prod (𝓡 3)) z z ∈ (extChartAt ((𝓡 3).prod (𝓡 3)) z).target ∩
        (extChartAt ((𝓡 3).prod (𝓡 3)) z).symm ⁻¹' S :=
      ⟨mem_extChartAt_target z, by rw [mem_preimage, extChartAt_to_inv]; exact hz⟩
    exact ((hon _ hmem).contDiffAt (((continuousOn_extChartAt_symm z).isOpen_inter_preimage
      (isOpen_extChartAt_target z) hSo).mem_nhds hmem)).contDiffWithinAt
  have h3 := (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (E₃ × E₃) ℝ
    (E →L[ℝ] E →L[ℝ] ℝ) (Fin 2)
      (ContinuousLinearMap.toSpanSingleton ℝ Bc)).contDiff.comp_contDiffWithinAt hsm
  have hev := Manifold.formInChart_eventuallyEq_of_eventuallyEq (η := η)
    (η' := fun m => (ContinuousLinearMap.toSpanSingleton ℝ Bc).compContinuousAlternatingMap (η₀ m))
    z (mem_extChartAt_target z) (by
      rw [extChartAt_to_inv]
      filter_upwards [hη, (continuous_snd.tendsto z).eventually
        ((isOpen_extChartAt_source c).mem_nhds h2)] with m hm hm2
      exact hm.trans (singularValues_eq_chartPairForm hm2))
  rw [Manifold.formInChartB_comp_continuousLinearMap] at hev
  exact h3.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin (mem_range_self _))

/-- **The kernel is smooth off the diagonal** over first points in the domain of the chart and of
the section. -/
theorem contDiffOn_singularKernel [T2Space M]
    (hex : ∀ y : M, ∃ (W : Set M) (t : M → P.E), IsParallelSection Θ W t ∧ y ∈ W)
    (hσ : ∀ x, P.proj (σ x) = x) (hs : IsParallelSection Θ U s) (hsU : ∀ x ∈ U, σ x = s x)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ (extChartAt (𝓡 3) c).target ∩ (extChartAt (𝓡 3) c).symm ⁻¹' U)
    (hV : V ⊆ U ∩ (extChartAt (𝓡 3) c).source)
    (hΩ : ContDiffOn ℝ ∞ Ω {w | w.1 ∈ (extChartAt (𝓡 3) c).target ∧
      w.2 ∈ (extChartAt (𝓡 3) c).target ∧ w.1 ≠ w.2})
    (U' W' : Set M) (s' t' : M → P.E) (hs' : IsParallelSection Θ U' s')
    (ht' : IsParallelSection Θ W' t') (hU' : U' ⊆ V) (p₀ : M × M) :
    ContDiffOn ℝ ∞
      (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) ((𝓡 3).prod (𝓡 3)) p₀
        (kernelSectionForm (singularKernel I σ c χ Bc Ω) s' t'))
      ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target ∩ (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm ⁻¹'
        {z | z.1 ∈ U' ∧ z.2 ∈ W' ∧ z.1 ≠ z.2}) := by
  refine contDiffOn_kernelSectionForm_of_cover
    (fun a b p q _ v ξ ζ => singularKernel_equivariant hσ a b p q v ξ ζ) (fun x hx y hxy => ?_)
    hs' ht' hU' p₀
  set φ := extChartAt (𝓡 3) c with hφ
  set C : Set M := φ.symm '' tsupport χ with hCdef
  have hC : IsClosed C := (hχc.image_of_continuousOn
    ((continuousOn_extChartAt_symm c).mono fun w hw => (hχU hw).1)).isClosed
  by_cases hy : y ∈ C
  · obtain ⟨w, hw, rfl⟩ := hy
    refine ⟨U, s, U, s, hs, hs, (hV hx).1, (hχU hw).2, ?_⟩
    refine contDiffWithinAt_singularValues (Bc := Bc) (z := (x, φ.symm w)) hχ hΩ (hV hx).2
      (φ.map_target (hχU hw).1) hxy ?_
    filter_upwards [(continuous_fst.tendsto (x, φ.symm w)).eventually (hs.1.mem_nhds (hV hx).1),
      (continuous_snd.tendsto (x, φ.symm w)).eventually (hs.1.mem_nhds (hχU hw).2)] with m hm1 hm2
    show singularKernel I σ c χ Bc Ω (s m.1) (s m.2) = _
    rw [← hsU _ hm1, ← hsU _ hm2, singularKernel_section hσ]
  · obtain ⟨W, t, ht, hyW⟩ := hex y
    refine ⟨U, s, W, t, hs, ht, (hV hx).1, hyW, ?_⟩
    have hev := Manifold.formInChart_eventuallyEq_of_eventuallyEq
      (I := (𝓡 3).prod (𝓡 3))
      (η := kernelSectionForm (singularKernel I σ c χ Bc Ω) s t) (η' := 0)
      (x, y) (mem_extChartAt_target (x, y)) (by
        rw [extChartAt_to_inv]
        filter_upwards [(continuous_snd.tendsto (x, y)).eventually
          ((ht.1.inter hC.isOpen_compl).mem_nhds ⟨hyW, hy⟩)] with m hm
        show singularKernel I σ c χ Bc Ω (s m.1) (t m.2) = 0
        rw [singularKernel, equivariantKernel, (ht.2.2 _ hm.1).1, singularValues_eq_zero]
        · exact ContinuousAlternatingMap.ext fun v => map_zero
            (bilinearPrecomp (adjointMap (G := G) I _) (adjointMap I _))
        · exact fun hm2 => by_contra fun h => hm.2
            ⟨φ m.2, subset_tsupport χ h, φ.left_inv hm2⟩)
    rw [Manifold.formInChart_zero] at hev
    exact (contDiffWithinAt_const (c := 0)).congr_of_eventuallyEq hev
      (hev.self_of_nhdsWithin (mem_range_self _))

/-- **The two-form of the parametrix is smooth off the diagonal.** -/
theorem contDiffOn_parametrixForm
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)}
    {o : Manifold.Orientation (𝓡 3) M}
    {K R : E₃ → E₃ → FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3}
    {P₀ : E₃ × ℝ × E₃ → FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3}
    (h : Parametrix.IsHodgeParametrix g o c K R P₀) :
    ContDiffOn ℝ ∞ (parametrixForm g o c K) {w | w.1 ∈ (extChartAt (𝓡 3) c).target ∧
      w.2 ∈ (extChartAt (𝓡 3) c).target ∧ w.1 ≠ w.2} := by
  obtain ⟨hρs, hρp⟩ := Parametrix.contDiffOn_hodgeDensity (g := g) (o := o) (c := c)
  have hJ : ContDiffOn ℝ ∞ (fun y => (Manifold.positiveFrameInChart g o c y).inverse)
      (extChartAt (𝓡 3) c).target := fun y hy =>
    (Manifold.isInvertible_positiveFrameInChart hy).contDiffAt_map_inverse
      |>.comp_contDiffWithinAt y (Manifold.contDiffOn_positiveFrameInChart c y hy)
  refine Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
    ((FormCoeff.pairForm.contDiff.comp_contDiffOn ?_).prodMk
      ((ContinuousLinearMap.prodMapL ℝ E₃ E₃ E₃ E₃).contDiff.comp_contDiffOn
        ((hJ.comp contDiff_fst.contDiffOn fun w hw => hw.1).prodMk
          (hJ.comp contDiff_snd.contDiffOn fun w hw => hw.2.1))))
  exact ((hρs.comp contDiff_fst.contDiffOn fun w hw => hw.1).inv fun w hw => (hρp _ hw.1).ne').smul
    (h.smooth.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_fst)).contDiffOn
      fun w hw => ⟨hw.1, sub_ne_zero.2 hw.2.2.symm⟩)

/-- **The polar extension of the kernel of the parametrix.** -/
theorem hasPolarExtensionOn_singularKernel_parametrixForm {B : LinearMap.BilinForm ℝ E}
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)}
    {o : Manifold.Orientation (𝓡 3) M}
    {K R : E₃ → E₃ → FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3}
    {P₀ : E₃ × ℝ × E₃ → FormCoeff.Coeff 3 →L[ℝ] FormCoeff.Coeff 3}
    (h : Parametrix.IsHodgeParametrix g o c K R P₀)
    {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (hτ : IsOrthonormalFraming g o τ)
    (hσ : ∀ x, P.proj (σ x) = x) (hsU : ∀ x ∈ U, σ x = s x) (hB : ∀ ξ ζ, Bc ξ ζ = B ξ ζ)
    (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ x ∈ V, χ (extChartAt (𝓡 3) c x) = 1) :
    HasPolarExtensionOn B hτ.smooth c U V s
      (singularKernel I σ c χ Bc (parametrixForm g o c K)) :=
  let ⟨_, hF, hoff, hface⟩ := exists_polar_parametrixForm_angular h hτ
  hasPolarExtensionOn_singularKernel hσ hsU hB hχ hχ1 hF hoff hface

end Gauge.AxelrodSinger

end
