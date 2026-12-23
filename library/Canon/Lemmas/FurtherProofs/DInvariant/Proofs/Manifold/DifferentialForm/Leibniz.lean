import Canon.Manifold.DifferentialForm

/-!
# The Leibniz rule for the product of a function and a form

Let `η` be a differential form on a manifold with values in `V`, and let `L x : V → W` be a
continuous linear map depending differentiably on the point `x`.  The exterior derivative of the
form `L ∘ η` is `dL ∧ η + L ∘ dη`.  In particular, for a continuous bilinear map `T` and a
function `f`, the exterior derivative of `T f η` is `T (df ∧ η) + T f dη`.

## Main results

* `FurtherProofs.DInvariant.Manifold.IsSmoothForm.clm_comp`,
  `FurtherProofs.DInvariant.Manifold.IsSmoothForm.bilinear_comp`: the products are smooth forms.
  -/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {k : ℕ}

/-- The form obtained from a form `η` with values in `V` by applying at each point `x` a
continuous linear map `L x`, read in a chart. -/
theorem formInChart_clm_comp (x₀ : M) (L : M → V →L[ℝ] W)
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :
    formInChartB I x₀ (fun x => (L x).compContinuousAlternatingMap (η x)) = fun z =>
      ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V W (Fin k)
        (L ((extChartAt I x₀).symm z)) (formInChartB I x₀ η z) := by
  funext z
  ext v
  rfl

/-- Applying a continuous linear map depending smoothly on the point to a smooth form gives a
smooth form. -/
theorem IsSmoothForm.clm_comp {L : M → V →L[ℝ] W} (hL : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ L)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} (hη : IsSmoothForm I η) :
    IsSmoothForm I (fun x => (L x).compContinuousAlternatingMap (η x)) := by
  intro x₀
  rw [formInChart_clm_comp]
  have h1 := contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀
  have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] W) ∞ (L ∘ (extChartAt I x₀).symm)
      (extChartAt I x₀).target := hL.comp_contMDiffOn h1
  have h3 : ContDiffOn ℝ ∞ (L ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target :=
    contMDiffOn_iff_contDiffOn.mp h2
  exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V W
    (Fin k)).isBoundedBilinearMap.contDiff.comp_contDiffOn (h3.prodMk (hη x₀))

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Applying a continuous bilinear map to a smooth function and a smooth form gives a smooth
form. -/
theorem IsSmoothForm.bilinear_comp (T : U →L[ℝ] V →L[ℝ] W) {f : M → U}
    (hf : ContMDiff I 𝓘(ℝ, U) ∞ f) {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (hη : IsSmoothForm I η) :
    IsSmoothForm I (fun x => (T (f x)).compContinuousAlternatingMap (η x)) :=
  IsSmoothForm.clm_comp (T.contMDiff.comp hf) hη

end FurtherProofs.DInvariant.Manifold

end
