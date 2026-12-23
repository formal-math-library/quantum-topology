/-
The coefficients in charts of the almost complex structures on the torus.
-/
import Canon.Lemmas.FloerAnalysis.CONT.PathCoefficients
import Canon.Lemmas.HeegaardFloer.TorusDisk

/-!
# Almost complex structures on the torus

The tangent spaces of the torus are the complex plane, and its charts are translations.  So the
coefficients of a family of endomorphisms in the charts are its values, and a smooth path of almost
complex structures depends continuously on the point.

## Main results

* `HeegaardFloer.AngleTorus.coefficients_eq`: the coefficients are the values.
* `HeegaardFloer.AngleTorus.continuous_apply`: continuity in the point.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace HeegaardFloer.AngleTorus

/-- The coefficients of a family on the torus are its values. -/
theorem coefficients_eq (J : EndomorphismPath 𝓘(ℝ, ℂ) AngleTorus) (x₀ : AngleTorus) {p : ℝ × ℂ}
    (hp : p.2 ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).target) :
    PathCoefficients.coefficients J x₀ p =
      (J p.1 ((extChartAt 𝓘(ℝ, ℂ) x₀).symm p.2) : ℂ →L[ℝ] ℂ) := by
  have : IsManifold 𝓘(ℝ, ℂ) 1 AngleTorus := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hsymm : ∀ y : ℂ, (extChartAt 𝓘(ℝ, ℂ) x₀).symm y =
      proj (y + (((x₀.1 : ℂ).arg : ℂ) + ((x₀.2 : ℂ).arg : ℂ) * Complex.I)) := fun y => by
    simp only [extChartAt, OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm,
      Function.comp_apply, id_eq]
    exact chart_symm_eq_proj x₀ y
  have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x₀).symm p.2 =
      ContinuousLinearMap.id ℝ ℂ := by
    refine HasMFDerivAt.mfderiv ?_
    exact (TorusDisk.hasMFDerivAt_proj_comp
      ((hasFDerivAt_id p.2).add_const _)).congr_of_eventuallyEq (Eventually.of_forall hsymm)
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓘(ℝ, ℂ)) hp
  rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at h
  refine ContinuousLinearMap.ext fun v => ?_
  have h2 : ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x₀)
      ((extChartAt 𝓘(ℝ, ℂ) x₀).symm p.2) w = w := fun w => by
    have := ContinuousLinearMap.ext_iff.1 h w
    rw [h1] at this
    exact this
  exact (h2 _).trans (congrArg (fun w => J p.1 _ w) (ContinuousLinearMap.ext_iff.1 h1 v))

/-- A smooth path of almost complex structures on the torus is continuous in the point. -/
theorem continuous_apply {J : EndomorphismPath 𝓘(ℝ, ℂ) AngleTorus}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Continuous (X := AngleTorus) (Y := ℂ →L[ℝ] ℂ) (J s) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hc := ((FloerAnalysis.isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJ).2
    x).continuousOn.comp (f := fun y : AngleTorus => (s, extChartAt 𝓘(ℝ, ℂ) x y))
    (continuousOn_const.prodMk (continuousOn_extChartAt x))
    fun y hy => ⟨hs, (extChartAt 𝓘(ℝ, ℂ) x).map_source hy⟩
  refine (hc.continuousAt (extChartAt_source_mem_nhds x)).congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, ℂ)) x] with y hy
  rw [Function.comp_apply, coefficients_eq J x ((extChartAt 𝓘(ℝ, ℂ) x).map_source hy)]
  exact congrArg (β := ℂ →L[ℝ] ℂ) (J s) ((extChartAt 𝓘(ℝ, ℂ) x).left_inv hy)

end HeegaardFloer.AngleTorus
