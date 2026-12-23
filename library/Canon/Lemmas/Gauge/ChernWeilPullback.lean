/-
The curvature and the Chern–Weil forms of the pullback of a Lie-algebra valued one-form.
-/
import Canon.Geometry.Manifold.ChernSimons.Form
import Canon.Lemmas.Gauge.FormInChart
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Naturality of curvature and Chern–Weil forms

For a smooth map `f : Z → X` and a one-form `Θ` on `X` with values in the Lie algebra of a Lie
group, the curvature of `f^*Θ` is the pullback of the curvature of `Θ`, and so are the Chern–Weil
forms.

## Main results

* `LieGroup.extDerivWithin_formInChart_comp_mfderiv`: the term `dΘ` of the curvature is natural.
* `LieGroup.chernWeilForm_comp_mfderiv`: `ω(f^*Θ) = f^* ω(Θ)`.
* `LieGroup.pullback_chernWeilForm_eq_of_comp_mfderiv_eq`: two maps that pull `Θ` back to one
  form pull its Chern–Weil forms back to one form.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]
  {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] {HZ : Type*} [TopologicalSpace HZ]
  {K : ModelWithCorners ℝ EZ HZ} {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z]

/-- A one-form with values in a Lie algebra as an alternating form of degree one. -/
def oneForm (Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (x : X) :
    TangentSpace J x [⋀^Fin 1]→L[ℝ] E :=
  .ofSubsingleton ℝ E' E 0 (Θ x : E' →L[ℝ] E)

/-- The chart expression of a one-form with values in a Lie algebra is that of the form as an
alternating form, near the chart point. -/
theorem formInChartB_oneForm_eventuallyEq [IsManifold J ∞ X]
    (Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (x : X) :
    Manifold.formInChartB J x (oneForm Θ) =ᶠ[𝓝[range J] (extChartAt J x x)]
      formInChart I J Θ x := by
  filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
  have hp : (extChartAt J x).symm z ∈ (chartAt H' x).source := by
    rw [← extChartAt_source (I := J)]
    exact (extChartAt J x).map_target hz
  have h := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := J) hp
  rw [(extChartAt J x).right_inv hz] at h
  ext v
  exact (congrArg (fun L : E' →L[ℝ] E' => (Θ ((extChartAt J x).symm z) : E' →L[ℝ] E) (L (v 0)))
    h).symm

/-- The pullback of a form of degree one is the form of the composite with the differential. -/
theorem oneForm_comp_mfderiv (f : Z → X)
    (Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) :
    oneForm (I := I) (J := K) (fun z => Θ (f z) ∘L mfderiv K J f z) =
      Manifold.pullback K J f (oneForm Θ) :=
  rfl

variable [LieGroup I ∞ G]

omit [LieGroup I ∞ G] in
/-- The exterior derivative in the curvature is natural in smooth maps. -/
theorem extDerivWithin_formInChart_comp_mfderiv [IsManifold J ∞ X] [IsManifold K ∞ Z] {f : Z → X}
    (hf : ContMDiff K J ∞ f) {Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G}
    (hΘ : ∀ x, DifferentiableWithinAt ℝ (formInChart I J Θ x) (range J) (extChartAt J x x))
    (z : Z) :
    extDerivWithin (formInChart I K (fun z => Θ (f z) ∘L mfderiv K J f z) z) (range K)
        (extChartAt K z z) =
      (extDerivWithin (formInChart I J Θ (f z)) (range J)
        (extChartAt J (f z) (f z))).compContinuousLinearMap
          (show EZ →L[ℝ] E' from mfderiv K J f z) := by
  have h1 := formInChartB_oneForm_eventuallyEq (fun z => Θ (f z) ∘L mfderiv K J f z) z
  have h2 := formInChartB_oneForm_eventuallyEq Θ (f z)
  rw [← h1.extDerivWithin_eq_of_mem (mem_range_self _),
    ← h2.extDerivWithin_eq_of_mem (mem_range_self _), oneForm_comp_mfderiv]
  exact Manifold.extDeriv_pullback_apply (Eventually.of_forall fun z' => hf z')
    ((hΘ (f z)).congr_of_eventuallyEq h2 (h2.self_of_nhdsWithin (mem_range_self _)))

/-- **Naturality of the Chern–Weil form**: `ω(f^*Θ) = f^* ω(Θ)`. -/
theorem chernWeilForm_comp_mfderiv [FiniteDimensional ℝ E] [IsManifold J ∞ X] [IsManifold K ∞ Z]
    {f : Z → X} (hf : ContMDiff K J ∞ f) {p : ℕ} (pol : invariantForms I G p)
    {Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G}
    (hΘ : ∀ x, DifferentiableWithinAt ℝ (formInChart I J Θ x) (range J) (extChartAt J x x)) :
    invariantForms.chernWeilForm I K pol (fun z => Θ (f z) ∘L mfderiv K J f z) =
      Manifold.pullback K J f (invariantForms.chernWeilForm I J pol Θ) := by
  funext z
  ext v
  show (2 ^ p : ℝ)⁻¹ • MultilinearMap.alternatization
      (chernWeilProduct I K pol (fun z => Θ (f z) ∘L mfderiv K J f z) z).1 v =
    (2 ^ p : ℝ)⁻¹ • MultilinearMap.alternatization (chernWeilProduct I J pol Θ (f z)).1
      (fun i => mfderiv K J f z (v i))
  rw [MultilinearMap.alternatization_apply, MultilinearMap.alternatization_apply]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ (congrArg pol.1 (funext fun i => ?_)))
  exact congrArg (fun a => a + _) (congrArg (fun L : EZ [⋀^Fin 2]→L[ℝ] E => L _)
    (extDerivWithin_formInChart_comp_mfderiv hf hΘ z))

/-- Two smooth maps that pull a one-form back to the same form pull its Chern–Weil forms back to
the same form. -/
theorem pullback_chernWeilForm_eq_of_comp_mfderiv_eq [FiniteDimensional ℝ E] [IsManifold J ∞ X]
    [IsManifold K ∞ Z] {f g : Z → X} (hf : ContMDiff K J ∞ f) (hg : ContMDiff K J ∞ g) {p : ℕ}
    (pol : invariantForms I G p) {Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G}
    (hΘ : ∀ x, DifferentiableWithinAt ℝ (formInChart I J Θ x) (range J) (extChartAt J x x))
    (h : (fun z => Θ (f z) ∘L mfderiv K J f z) = fun z => Θ (g z) ∘L mfderiv K J g z) :
    Manifold.pullback K J f (invariantForms.chernWeilForm I J pol Θ) =
      Manifold.pullback K J g (invariantForms.chernWeilForm I J pol Θ) := by
  rw [← chernWeilForm_comp_mfderiv hf pol hΘ, ← chernWeilForm_comp_mfderiv hg pol hΘ, h]

end LieGroup
