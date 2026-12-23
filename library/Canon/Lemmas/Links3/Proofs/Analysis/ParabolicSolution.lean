import Canon.Lemmas.Links3.Analysis.TimeSmoothness
import Canon.Lemmas.Parabolic.Manifold.Existence
import Canon.Published3.Analysis.ParabolicEquation

/-!
# Solutions of linear parabolic equations

A solution on a closed interval in the sense of `Parabolic.IsSolutionOnManifold`, where smoothness
is asked in every chart of the atlas, is an official solution `Published3.IsParabolicSolution`,
where the function is smooth on the product of the interval and the manifold.
-/

namespace Published3.Links.ParabolicSolution

open Set
open scoped Manifold ContDiff

/-- **Solutions on a manifold.** On a smooth manifold the two notions agree for all operators and
all functions, on every closed interval. -/
theorem isSolutionOnManifold_iff {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {L : ℝ → (M → ℝ) → M → ℝ} {a b : ℝ} {u : ℝ → M → ℝ} :
    Parabolic.IsSolutionOnManifold n L a b u ↔ IsParabolicSolution (𝓡 n) L (Icc a b) u :=
  ⟨fun h => ⟨contMDiffOn_time_iff.2 h.contDiffOn, h.equation⟩,
    fun h => ⟨contMDiffOn_time_iff.1 h.1, h.2⟩⟩

end Published3.Links.ParabolicSolution
