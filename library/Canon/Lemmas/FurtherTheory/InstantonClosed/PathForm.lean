/-
One-forms with components in a frame that depend on time.
-/
import Canon.Lemmas.Manifold.FrameForm

/-!
# One-forms with components in a frame that depend on time

## Main results

* `InstantonClosedPath.contDiffOn_formInChartB_ofFrame`: components that are smooth in time and
  space together give a one-form which, read in a chart, is smooth in time and space together.
-/

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace InstantonClosedPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}

/-- In a chart the one-form with the components `a` is the sum of the vectors `a k` times the dual
forms of the frame. -/
theorem formInChartB_ofFrame_eq_sum (he : IsLocalFrameOn I E ∞ e univ) (a : ι → M → V) (x₀ : M)
    (z : E) :
    formInChartB I x₀ (ofFrame he a) z =
      ∑ k, (ContinuousLinearMap.toSpanSingleton ℝ
        (a k ((extChartAt I x₀).symm z))).compContinuousAlternatingMap
          (formInChartB I x₀ (ofFrame he fun j _ => if j = k then (1 : ℝ) else 0) z) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0] := funext fun j => by fin_cases j; rfl
  rw [hv, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change he.coeff k _ (tangentCoordChange I x₀ _ _ (v 0)) • a k _ =
    (∑ j, he.coeff j _ (tangentCoordChange I x₀ _ _ (v 0)) • if j = k then (1 : ℝ) else 0) • a k _
  simp

/-- Components that are smooth in time and space together give a form which is so in a chart. -/
theorem contDiffOn_formInChartB_ofFrame [BoundarylessManifold I M]
    (he : IsLocalFrameOn I E ∞ e univ) {a : ι → ℝ → M → V}
    (ha : ∀ k, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ fun p : ℝ × M => a k p.1 p.2) (x₀ : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => formInChartB I x₀ (ofFrame he fun k => a k p.1) p.2)
      (univ ×ˢ (extChartAt I x₀).target) := by
  refine ContDiffOn.congr (ContDiffOn.sum fun k _ => ?_) fun p _ =>
    formInChartB_ofFrame_eq_sum he (fun k => a k p.1) x₀ p.2
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × E => a k p.1 ((extChartAt I x₀).symm p.2))
      (univ ×ˢ (extChartAt I x₀).target) := by
    have h := (ha k).comp_contMDiffOn ((contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, E))
      (M := ℝ) (N := E) (n := ∞)).contMDiffOn.prodMk
        ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀).comp
          (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, E)) (M := ℝ) (N := E)).contMDiffOn
          (fun p (hp : p ∈ univ ×ˢ (extChartAt I x₀).target) => hp.2)))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiffOn_iff_contDiffOn.1 h
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × E =>
      formInChartB I x₀ (ofFrame he fun j _ => if j = k then (1 : ℝ) else 0) p.2)
      (univ ×ˢ (extChartAt I x₀).target) :=
    (isSmoothForm_ofFrame he (fun _ => contMDiff_const) x₀).comp contDiff_snd.contDiffOn
      fun p hp => hp.2
  exact (((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℝ V (Fin 1)).contDiff.comp
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := V)).contDiff).comp_contDiffOn
      h1).clm_apply h2

end InstantonClosedPath

end
