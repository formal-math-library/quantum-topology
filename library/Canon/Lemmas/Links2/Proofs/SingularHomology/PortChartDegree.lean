import Canon.Lemmas.Links2.Proofs.SingularHomology.ChartDegree
import Canon.Lemmas.Port.Manifold.Chart.Degree

/-!
# Local degrees in charts, for the proofs about spaces in one universe

The degree in a chart and the degree in an atlas of `Canon.Lemmas.Port` agree with the official
local degrees, up to one sign for each dimension.
-/

open Published2.SingularHomology Published2.Links.SingularHomology

namespace Published2.Links.PortChartDegree

theorem exists_hasChartDegree_iff (m : ℕ) : ∃ ε : ℤˣ, ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1)))) (y : M) (_ : y ∈ φ.source)
    (z : Port.singularChains M (m + 1)) (k : ℤ),
    Port.HasChartDegree φ y z k ↔ HasChartDegree φ y (intEquiv M (m + 1) z) (ε * k) :=
  ChartDegree.exists_hasChartDegree_iff m

theorem exists_atlasDegree_eq (m : ℕ) : ∃ ε : ℤˣ, ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    (A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1)))))
    (_ : Port.ChangesPreserveOrientation A) (y : M) (z : Port.singularChains M (m + 1)),
    Port.atlasDegree A y z = ε * atlasDegree A y (intEquiv M (m + 1) z) :=
  ChartDegree.exists_atlasDegree_eq m

end Published2.Links.PortChartDegree
