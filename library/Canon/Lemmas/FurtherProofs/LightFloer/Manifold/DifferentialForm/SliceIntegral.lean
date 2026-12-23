/-
Lemmas of `SliceIntegral`, with lighter imports.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Manifold.Orientation.Prod

/-!
# Integrals of the slices of a form

The lemmas of `Manifold.DifferentialForm.SliceIntegral` that the proofs of the Floer groups use.

## Main results

* `Manifold.contMDiffOn_formInChartB_slice'`
* `Manifold.formInChartB_slice'`
-/

open Set Filter

open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {k : ℕ}

variable [IsManifold I ∞ M] [IsManifold J ∞ N]
  {σ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin k]→L[ℝ] ℝ}

/-- A slice of a form, read in a chart, is the form read in a product chart on the vectors of
the first factor. -/
theorem formInChartB_slice' (σ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin k]→L[ℝ] ℝ)
    (x₀ : M) (y₀ : N) {z : E} (hz : z ∈ (extChartAt I x₀).target) {y : N}
    (hy : y ∈ (extChartAt J y₀).source) :
    formInChartB I x₀ (pullback I (I.prod J) (fun x => (x, y)) σ) z =
      (formInChartB (I.prod J) (x₀, y₀) σ (z, extChartAt J y₀ y)).compContinuousLinearMap
        (ContinuousLinearMap.inl ℝ E EN) := by
  set p : M := (extChartAt I x₀).symm z
  have hp : p ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  have hsymm : (extChartAt (I.prod J) (x₀, y₀)).symm (z, extChartAt J y₀ y) = (p, y) := by
    rw [extChartAt_prod]
    exact Prod.ext rfl ((extChartAt J y₀).left_inv hy)
  have hm : ∀ u : E,
      (mfderiv I (I.prod J) (fun x : M => (x, y)) p u : E × EN) = (u, 0) := fun u => by
    rw [mfderiv_prod_left]
    rfl
  have ht : ∀ u : E,
      (tangentCoordChange (I.prod J) (x₀, y₀) (p, y) (p, y) ((u, 0) : E × EN) : E × EN) =
        (tangentCoordChange I x₀ p p u, 0) := fun u => by
    have h := congrArg (fun T : E × EN →L[ℝ] E × EN => T (u, 0))
      (tangentCoordChange_prod (I := I) (J := J) (p := (x₀, y₀)) (q := (p, y)) (z := (p, y))
        ⟨hp, mem_extChartAt_source p⟩ ⟨hy, mem_extChartAt_source y⟩)
    refine h.trans ?_
    simp
  have hc : formInChartB (I.prod J) (x₀, y₀) σ (z, extChartAt J y₀ y) =
      (show (E × EN) [⋀^Fin k]→L[ℝ] ℝ from σ (p, y)).compContinuousLinearMap
        (tangentCoordChange (I.prod J) (x₀, y₀) (p, y) (p, y)) := by
    rw [formInChartB, hsymm]
    rfl
  ext v
  rw [hc]
  exact congrArg (show (E × EN) [⋀^Fin k]→L[ℝ] ℝ from σ (p, y))
    (funext fun i => (hm _).trans (ht (v i)).symm)

variable [I.Boundaryless]

/-- The slices of a smooth form, read in a chart, form a smooth family. -/
theorem contMDiffOn_formInChartB_slice' (hσ : IsSmoothForm (I.prod J) σ) (x₀ : M) :
    ContMDiffOn (𝓘(ℝ, E).prod J) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞
      (fun q : E × N => formInChartB I x₀ (pullback I (I.prod J) (fun x => (x, q.2)) σ) q.1)
      ((extChartAt I x₀).target ×ˢ univ) := by
  intro q hq
  set y₀ : N := q.2
  have hopen : IsOpen ((extChartAt I x₀).target ×ˢ (chartAt HN y₀).source) :=
    (isOpen_extChartAt_target x₀).prod (chartAt HN y₀).open_source
  refine ContMDiffAt.contMDiffWithinAt (ContMDiffOn.contMDiffAt
    (s := (extChartAt I x₀).target ×ˢ (chartAt HN y₀).source) ?_
    (hopen.mem_nhds ⟨hq.1, mem_chart_source HN y₀⟩))
  have hψ : ContMDiffOn (𝓘(ℝ, E).prod J) 𝓘(ℝ, E × EN) ∞
      (fun r : E × N => (r.1, extChartAt J y₀ r.2))
      ((extChartAt I x₀).target ×ˢ (chartAt HN y₀).source) :=
    contMDiff_fst.contMDiffOn.prodMk_space
      (contMDiffOn_extChartAt.comp contMDiff_snd.contMDiffOn fun r hr => hr.2)
  have h : ContDiffOn ℝ ∞ (formInChartB (I.prod J) (x₀, y₀) σ)
      ((extChartAt I x₀).target ×ˢ (extChartAt J y₀).target) := by
    have h := hσ (x₀, y₀)
    rwa [extChartAt_prod, PartialEquiv.prod_target] at h
  set Φ : ((E × EN) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inl ℝ E EN)
  have hF : ContMDiffOn 𝓘(ℝ, E × EN) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) ∞
      (Φ ∘ formInChartB (I.prod J) (x₀, y₀) σ)
      ((extChartAt I x₀).target ×ˢ (extChartAt J y₀).target) :=
    contMDiffOn_iff_contDiffOn.2 (Φ.contDiff.comp_contDiffOn h)
  refine (hF.comp hψ fun r hr => ⟨hr.1, (extChartAt J y₀).map_source ?_⟩).congr fun r hr => ?_
  · rw [extChartAt_source]
    exact hr.2
  · exact formInChartB_slice' σ x₀ y₀ hr.1 (by rw [extChartAt_source]; exact hr.2)

end Manifold
