/-
Smoothness of a kernel read in one pair of parallel sections near each pair of points.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.EquivariantKernel
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Smoothness of an equivariant kernel from one reading at each pair

An equivariant kernel is smooth along every pair of parallel sections as soon as near each pair of
distinct points its reading in one pair of parallel sections is.

## Main results

* `Gauge.AxelrodSinger.contDiffWithinAt_kernelSectionForm_of_section`: change of the sections.
* `Gauge.AxelrodSinger.contDiffOn_kernelSectionForm_of_cover`.
-/

open MulOpposite Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}

/-- **The reading in one pair of parallel sections gives that in any other** at a common pair
of points. -/
theorem contDiffWithinAt_kernelSectionForm_of_section {V : Set M}
    (hL : ∀ (a b : G) (p q : P.E), P.proj p ∈ V →
      ∀ (v : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
        L (op a • p) (op b • q) v ξ ζ =
          L p q v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ))
    {U₀ W₀ U W : Set M} {s₀ t₀ s t : M → P.E} (hs₀ : IsParallelSection Θ U₀ s₀)
    (ht₀ : IsParallelSection Θ W₀ t₀) (hs : IsParallelSection Θ U s)
    (ht : IsParallelSection Θ W t) (hUV : U ⊆ V) {w : M × M} (hx₀ : w.1 ∈ U₀) (hy₀ : w.2 ∈ W₀)
    (hxU : w.1 ∈ U) (hyW : w.2 ∈ W)
    (hsm : ContDiffWithinAt ℝ ∞
      (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) ((𝓡 3).prod (𝓡 3)) w
        (kernelSectionForm L s₀ t₀))
      (range ((𝓡 3).prod (𝓡 3))) (extChartAt ((𝓡 3).prod (𝓡 3)) w w)) :
    ContDiffWithinAt ℝ ∞
      (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) ((𝓡 3).prod (𝓡 3)) w
        (kernelSectionForm L s t))
      (range ((𝓡 3).prod (𝓡 3))) (extChartAt ((𝓡 3).prod (𝓡 3)) w w) := by
  obtain ⟨a, ha⟩ := hs₀.eventually_eq_smul hs hx₀ hxU
  obtain ⟨b, hb⟩ := ht₀.eventually_eq_smul ht hy₀ hyW
  set T := bilinearPrecomp (adjointMap (G := G) I a) (adjointMap I b)
  have hev : ∀ᶠ m in 𝓝 w, kernelSectionForm L s t m =
      T.compContinuousAlternatingMap (kernelSectionForm L s₀ t₀ m) := by
    filter_upwards [(continuous_fst.tendsto w).eventually ha,
      (continuous_snd.tendsto w).eventually hb] with m hm hm'
    refine ContinuousAlternatingMap.ext fun v => ContinuousLinearMap.ext fun ξ =>
      ContinuousLinearMap.ext fun ζ => ?_
    show L (s m.1) (t m.2) v ξ ζ = _
    rw [hm.2.2, hm'.2.2]
    exact hL a b (s₀ m.1) (t₀ m.2) (by rw [(hs₀.2.2 _ hm.1).1]; exact hUV hm.2.1) v ξ ζ
  have h2 := (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (E →L[ℝ] E →L[ℝ] ℝ)
    (E →L[ℝ] E →L[ℝ] ℝ) (Fin 2) T).contDiff.comp_contDiffWithinAt hsm
  have hev' := Manifold.formInChart_eventuallyEq_of_eventuallyEq
    (η := kernelSectionForm L s t)
    (η' := fun m => T.compContinuousAlternatingMap (kernelSectionForm L s₀ t₀ m))
    w (mem_extChartAt_target w) (by rwa [extChartAt_to_inv])
  rw [Manifold.formInChartB_comp_continuousLinearMap] at hev'
  exact h2.congr_of_eventuallyEq hev' (hev'.self_of_nhdsWithin (mem_range_self _))

/-- **Smoothness from one reading near each pair of distinct points.** -/
theorem contDiffOn_kernelSectionForm_of_cover {V : Set M}
    (hL : ∀ (a b : G) (p q : P.E), P.proj p ∈ V →
      ∀ (v : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
        L (op a • p) (op b • q) v ξ ζ =
          L p q v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ))
    (h : ∀ x ∈ V, ∀ y : M, x ≠ y → ∃ (U : Set M) (s : M → P.E) (W : Set M) (t : M → P.E),
      IsParallelSection Θ U s ∧ IsParallelSection Θ W t ∧ x ∈ U ∧ y ∈ W ∧
        ContDiffWithinAt ℝ ∞
          (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) ((𝓡 3).prod (𝓡 3)) (x, y)
            (kernelSectionForm L s t))
          (range ((𝓡 3).prod (𝓡 3))) (extChartAt ((𝓡 3).prod (𝓡 3)) (x, y) (x, y)))
    {U W : Set M} {s t : M → P.E} (hs : IsParallelSection Θ U s) (ht : IsParallelSection Θ W t)
    (hUV : U ⊆ V) (p₀ : M × M) :
    ContDiffOn ℝ ∞
      (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) ((𝓡 3).prod (𝓡 3)) p₀
        (kernelSectionForm L s t))
      ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target ∩ (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm ⁻¹'
        {z | z.1 ∈ U ∧ z.2 ∈ W ∧ z.1 ≠ z.2}) := by
  intro z hz
  set w := (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm z with hw
  obtain ⟨hxU, hyW, hne⟩ : w.1 ∈ U ∧ w.2 ∈ W ∧ w.1 ≠ w.2 := hz.2
  obtain ⟨U₀, s₀, W₀, t₀, hs₀, ht₀, hx₀, hy₀, hsm⟩ := h w.1 (hUV hxU) w.2 hne
  have h1 := contDiffWithinAt_kernelSectionForm_of_section hL hs₀ ht₀ hs ht hUV (w := w) hx₀ hy₀
    hxU hyW hsm
  exact (Manifold.contDiffWithinAt_formInChart p₀ hz.1 h1).mono fun z' hz' =>
    extChartAt_target_subset_range p₀ hz'.1

end Gauge.AxelrodSinger

end
