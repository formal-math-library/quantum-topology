/-
Two forms of degree zero of a function, and its two differentials.
-/
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Published2.DifferentialForm.Basic

/-!
# A function as a form of degree zero, and its differential

For a real function `f` on a smooth manifold, the form of degree zero `Manifold.functionForm` is
`Published2.DifferentialForm.ofFunction`.  The differential `Manifold.differential`, defined as the
exterior derivative of this form, is `Published2.DifferentialForm.differential`, defined by the
derivative of `f`.  Both agree for every function: at a point where `f` is not differentiable, both
differentials are zero.

## Main statements

* `Published2.Links.DifferentialForm.functionForm_eq`: the forms of degree zero agree.
* `Published2.Links.DifferentialForm.differential_eq`: the differentials agree.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.DifferentialForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The two forms of degree zero of a real function are equal. -/
theorem functionForm_eq (f : M → ℝ) :
    Manifold.functionForm I f = Published2.DifferentialForm.ofFunction I f :=
  rfl

/-- A function whose expression in the preferred chart at a point is differentiable there is
differentiable at that point. -/
private theorem mdifferentiableAt_of_chart {f : M → ℝ} {x : M}
    (h : DifferentiableWithinAt ℝ (fun z => f ((extChartAt I x).symm z)) (range I)
      (extChartAt I x x)) : MDifferentiableAt I 𝓘(ℝ, ℝ) f x := by
  refine (mdifferentiableAt_iff _ _).2 ⟨?_, h⟩
  have h1 : ContinuousAt (fun y => f ((extChartAt I x).symm (extChartAt I x y))) x := by
    have h2 := h.continuousWithinAt.comp (continuousAt_extChartAt (I := I) x).continuousWithinAt
      (s := univ) fun y _ => ?_
    · exact continuousWithinAt_univ _ _ |>.1 h2
    · exact mem_range_self _
  refine h1.congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
  rw [(extChartAt I x).left_inv hy]

/-- The exterior derivative of the form of degree zero of a real function `f` is the differential
of `f`. -/
theorem differential_eq [IsManifold I ∞ M] (f : M → ℝ) :
    Manifold.differential I f = Published2.DifferentialForm.differential I f := by
  funext x
  have hu : UniqueDiffWithinAt ℝ (range I) (extChartAt I x x) :=
    I.uniqueDiffOn _ (mem_range_self _)
  have he : Manifold.differential I f x =
      ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        (fderivWithin ℝ (fun z => f ((extChartAt I x).symm z)) (range I) (extChartAt I x x)) := by
    rw [Manifold.differential, Manifold.extDeriv]
    exact extDerivWithin_constOfIsEmpty _ hu
  refine he.trans (congrArg (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)) ?_)
  by_cases hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x
  · exact hf.mfderiv.symm
  · exact (fderivWithin_zero_of_not_differentiableWithinAt fun h =>
      hf (mdifferentiableAt_of_chart h)).trans (mfderiv_zero_of_not_mdifferentiableAt hf).symm

end Published2.Links.DifferentialForm
