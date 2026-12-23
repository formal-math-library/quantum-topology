/-
The extended Hessian at connections with constant components.
-/
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation

/-!
# The extended Hessian at a connection with constant components

In a chart with the Euclidean metric and for constant components only the brackets with the
connection are left of the extended Hessian, so its commutator terms can be read off.

## Main results

* `GaugeAnalysis.extendedHessian_fst_of_const`: the sum of the brackets `[B_μ, b_μ]`.
* `GaugeAnalysis.extendedHessian_snd_of_const`: the rotation of the brackets less `[B_μ, γ]`.
* `GaugeAnalysis.extendedHessian_pair_of_const`: on a section only, at `B = X dx₀`, the value is
  `-[X, γ] dx₀`.
-/

open scoped Manifold ContDiff
open Set InstantonWeb

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S} {g : BifoldMetric A}
  {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w))) {i : A.Index}
  (hg : ∀ y, g.gram i y = 1) {B : FrameOneForm A} {u : FramePair A} {b e : Fin 3 → End3}
  {c : End3} (hB : ∀ y, B i y = b) (hu : ∀ y, u.2 i y = e) (hc : ∀ y, u.1 i y = c)

include hg hB hu in
/-- The part on sections is the sum of the brackets `[B_μ, b_μ]`. -/
theorem extendedHessian_fst_of_const (x : Coord 3) :
    (extendedHessian g ([] : Perturbation A U w) L B u).1 i x =
      ∑ μ, (b μ * e μ - e μ * b μ) := by
  have hr : ∀ μ, raised g u.2 i μ = fun _ => e μ := fun μ => by
    funext y
    simp [raised, hg, hu, Matrix.one_apply, FlatModel.zero_smul_end]
  show -covAdjoint g B u.2 i x = _
  simp [covAdjoint, hr, hg, hB, pderiv]

include hg hB hu hc in
/-- The part on 1-forms is the rotation of the brackets of the connection with the 1-form, less
its bracket with the section. -/
theorem extendedHessian_snd_of_const (x : Coord 3) (μ : Fin 3) :
    (extendedHessian g ([] : Perturbation A U w) L B u).2 i x μ =
      (b (μ + 1) * e (μ + 2) - e (μ + 2) * b (μ + 1)) -
        (b (μ + 2) * e (μ + 1) - e (μ + 1) * b (μ + 2)) - (b μ * c - c * b μ) := by
  have hd : Perturbation.gradientDeriv ([] : Perturbation A U w) g L B u.2 = 0 := by
    funext j y ν
    simp [Perturbation.gradientDeriv, FlatModel.gradient_nil_eq]
  show starTwo g (covCurl B u.2) i x μ + _ - covDeriv B u.1 i x μ = _
  simp [hd, starTwo, covCurl, covDeriv, hg, hB, hu, funext hc, pderiv, Matrix.one_apply,
    FlatModel.zero_smul_end]

include hg in
/-- At `B = X dx₀` a constant section `γ` goes to `-[X, γ] dx₀`, which is not zero when `X` and
`γ` do not commute. -/
theorem extendedHessian_pair_of_const {X : End3} (hB : ∀ y μ, B i y μ = if μ = 0 then X else 0)
    (hc : ∀ y, u.1 i y = c) (hu : ∀ y, u.2 i y = 0) (x : Coord 3) :
    (extendedHessian g ([] : Perturbation A U w) L B u).1 i x = 0 ∧
      ∀ μ, (extendedHessian g ([] : Perturbation A U w) L B u).2 i x μ =
        if μ = 0 then -(X * c - c * X) else 0 := by
  have hB' : ∀ y, B i y = fun μ => if μ = 0 then X else 0 := fun y => funext (hB y)
  refine ⟨?_, fun μ => ?_⟩
  · rw [extendedHessian_fst_of_const L hg hB' hu x]
    simp
  · rw [extendedHessian_snd_of_const L hg hB' hu hc x μ]
    fin_cases μ <;> simp

end GaugeAnalysis
