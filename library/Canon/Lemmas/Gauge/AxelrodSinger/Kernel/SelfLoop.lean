/-
Pairs of points in polar coordinates, and the signs of the structure constants.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Interface
import Canon.Lemmas.Gauge.AxelrodSinger.ParallelSection
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Pairs of points in polar coordinates, and the signs of the structure constants

A kernel on pairs of points is pulled back to polar coordinates at the diagonal along the
differential of the pair of points with given coordinates.  A bilinear form symmetric in the two
indices drops out under the bracket, as the structure constants are odd in their last two indices.

## Main results

* `Gauge.AxelrodSinger.mfderiv_chartPair`: the differential.
* `Gauge.AxelrodSinger.structureConstant_swap`: exchanging the last two indices.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The differential of the pair of points with given polar coordinates. -/
theorem mfderiv_chartPair (x₀ : M) {q : PolarSpace}
    (h1 : q.1 ∈ (extChartAt (𝓡 3) x₀).target)
    (h2 : (Manifold.polarMap q).2 ∈ (extChartAt (𝓡 3) x₀).target) (a : PolarSpace) :
    (mfderiv 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀) q a : E₃ × E₃) =
      (tangentCoordChange (𝓡 3) x₀ (chartPair x₀ q).1 (chartPair x₀ q).1 a.1,
        tangentCoordChange (𝓡 3) x₀ (chartPair x₀ q).2 (chartPair x₀ q).2
          (a.1 + (q.2.1 • a.2.2 + a.2.1 • q.2.2))) := by
  have hsymm : ∀ z ∈ (extChartAt (𝓡 3) x₀).target,
      HasMFDerivAt (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x₀).symm z
        (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
          ((extChartAt (𝓡 3) x₀).symm z)) := by
    intro z hz
    have hp : (extChartAt (𝓡 3) x₀).symm z ∈ (chartAt E₃ x₀).source := by
      have := (extChartAt (𝓡 3) x₀).map_target hz
      rwa [extChartAt_source] at this
    have e := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3) hp
    rw [(extChartAt (𝓡 3) x₀).right_inv hz, ModelWithCorners.range_eq_univ,
      mfderivWithin_univ] at e
    have hd := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 3) hz
    rw [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at hd
    exact e ▸ hd.hasMFDerivAt
  have hs : HasFDerivAt (fun q : PolarSpace => q.2) (ContinuousLinearMap.snd ℝ E₃ (ℝ × E₃)) q :=
    hasFDerivAt_snd
  have hp2 : HasFDerivAt (fun q : PolarSpace => (Manifold.polarMap q).2) _ q :=
    (hasFDerivAt_fst (𝕜 := ℝ)).fun_add (HasFDerivAt.fun_smul hs.fst hs.snd)
  have hQ := (((hsymm q.1 h1).comp q hasFDerivAt_fst.hasMFDerivAt)).prodMk
    ((hsymm _ h2).comp q hp2.hasMFDerivAt)
  erw [hQ.mfderiv]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {B : LinearMap.BilinForm ℝ E}

omit [LieGroup I ∞ G] in
/-- The structure constants are odd in the last two indices. -/
theorem structureConstant_swap [LieGroup I (minSmoothness ℝ 3) G] (b : Basis (Fin (finrank ℝ E)) ℝ E)
    (i j k : Fin (finrank ℝ E)) :
    structureConstant I (G := G) B b i k j = -structureConstant I (G := G) B b i j k := by
  let y : GroupLieAlgebra I G := b j
  let z : GroupLieAlgebra I G := b k
  have h : ⁅z, y⁆ = -⁅y, z⁆ := (lie_skew z y).symm
  exact (congrArg (B (b i)) h).trans (map_neg (B (b i)) _)

end Gauge.AxelrodSinger

end
