/-
The Maurer–Cartan form and the adjoint representation in the chart at the identity.
-/
import Canon.AlgebraicGeometry.CharacterVariety.InvariantFunction
import Canon.Lemmas.Goldman.LieGroup.LieAlgebraLink
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# The Maurer–Cartan form in the chart at the identity

The logarithmic derivative calculus of `LieGroup.ChartCalculus` is linked to derivatives between
manifolds and to the adjoint representation.

## Main results

* `LieGroup.ChartCalculus.mfderiv_inv_mul_comp`: `θ^L ∘ dx` is the logarithmic derivative of `x`.
* `LieGroup.ChartCalculus.maurerCartan_comp_tangentCoordChange`: the same read in a chart.
* `LieGroup.ChartCalculus.chartAd_eq_adjointRep`: the adjoint action in the chart is `Ad`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace LieGroup.ChartCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The left Maurer–Cartan form pulled back by a map `x` is the logarithmic derivative of `x`. -/
theorem mfderiv_inv_mul_comp {x : P → G} {p : P} (hx : MDifferentiableAt 𝓘(ℝ, P) I x p)
    (u : P) :
    (mfderiv I I (fun h : G => (x p)⁻¹ * h) (x p) (mfderiv 𝓘(ℝ, P) I x p u) : E) =
      logDeriv I x p u := by
  have hl : MDifferentiableAt I I (fun h : G => (x p)⁻¹ * h) (x p) :=
    (contMDiff_mul_left (n := (∞ : WithTop ℕ∞))).contMDiffAt.mdifferentiableAt (by simp)
  have h := mfderiv_eq_fderiv_chart I (f := (fun h : G => (x p)⁻¹ * h) ∘ x) (y := 1)
    (hl.comp p hx) (inv_mul_cancel (x p))
  rw [mfderiv_comp p hl hx] at h
  exact DFunLike.congr_fun h u

/-- The adjoint action in the chart at the identity is the adjoint representation. -/
theorem chartAd_eq_adjointRep [I.Boundaryless] (g : G) :
    chartAd I g = (adjointRep I g : E →L[ℝ] E) :=
  (mfderiv_conj_eq_chartAd I g).symm

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]

/-- The left Maurer–Cartan form pulled back by `f : M → G`, read in the chart at `x₀`, is the
logarithmic derivative of the chart expression of `f`. -/
theorem maurerCartan_comp_tangentCoordChange {f : M → G} {x₀ : M} {z : E'}
    (hz : z ∈ (extChartAt J x₀).target)
    (hf : MDifferentiableAt J I f ((extChartAt J x₀).symm z)) (u : E') :
    (mfderiv I I (fun h : G => (f ((extChartAt J x₀).symm z))⁻¹ * h)
        (f ((extChartAt J x₀).symm z)) (mfderiv J I f ((extChartAt J x₀).symm z)
          (tangentCoordChange J x₀ ((extChartAt J x₀).symm z)
            ((extChartAt J x₀).symm z) u)) : E) =
      logDeriv I (f ∘ (extChartAt J x₀).symm) z u := by
  have hp : (extChartAt J x₀).symm z ∈ (chartAt H' x₀).source := by
    rw [← extChartAt_source (I := J)]
    exact (extChartAt J x₀).map_target hz
  have hs : MDifferentiableAt 𝓘(ℝ, E') J (extChartAt J x₀).symm z := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := J) hz
    rwa [J.range_eq_univ, mdifferentiableWithinAt_univ] at h
  have hd : mfderiv 𝓘(ℝ, E') J (extChartAt J x₀).symm z =
      tangentCoordChange J x₀ ((extChartAt J x₀).symm z) ((extChartAt J x₀).symm z) := by
    have h := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := J) hp
    rwa [(extChartAt J x₀).right_inv hz, J.range_eq_univ, mfderivWithin_univ] at h
  rw [← mfderiv_inv_mul_comp I (hf.comp z hs), mfderiv_comp z hf hs, hd]
  rfl

end LieGroup.ChartCalculus
