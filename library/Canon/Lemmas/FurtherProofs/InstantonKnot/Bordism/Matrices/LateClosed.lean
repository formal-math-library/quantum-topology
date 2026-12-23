/-
The laws of the comparison of data in sets which are closed under late terms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.Laws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.CylindricalData

/-!
# The comparison of data in closed sets

Let a set of data for which the ends of a bordism are products be closed under sums with late terms.
Then data in this set can be compared: paths between them and regular families exist in the set.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.comparisonLaws_of_isLateClosed`: **the laws**.
-/

open scoped Manifold ContDiff
open Set Manifold Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {N : ι → FloerSlice} {N' : κ → FloerSlice} {W : F.Ends (slice N N') (endSign ι κ)}
  {Q : Perturbation F} {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r : ι → ℕ} {r' : κ → ℕ} {R : ℝ}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}

/-- **The laws of the comparison** of data in a closed set. -/
theorem comparisonLaws_of_isLateClosed (σ : SignSystem W Q o₀ r r')
    (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N)) (hE : finrank ℝ E = 4)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (h𝒟 : W.IsLateClosed 𝒟 R) (hR : 0 < R) (hQ : (1, Q.toFun) ∈ W.lateData R) :
    ComparisonLaws σ 𝒟 :=
  comparisonLaws_of_isContinuationClass ho₀ σ hE hM (h𝒟.isContinuationClass hR hM)
    (h𝒟.isPathClosed hQ)

end FurtherProofs.InstantonKnot.Bordism
