/-
The closure of a Seifert map is the preferred one.
-/
import Canon.Lemmas.GaugeAnalysis.PreferredClosure.Exists
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SeifertClosure

/-!
# The closure of a Seifert map is preferred

## Main result

* `InstantonKnot.isPreferredClosure_seifertClosure`
-/

open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z] {oZ : Manifold.Orientation (𝓡 3) Z}
  {K : Knot.Link (𝓡 3) Z 1} {T : Knot.Tube K} {F : Set Z} {δ : ℝ} {θ : Z → ℂ}

/-- The closure of a Seifert map is preferred. -/
theorem isPreferredClosure_seifertClosure (h : IsSeifertMap T F δ θ oZ) :
    GaugeAnalysis.IsPreferredClosure (seifertClosure h) :=
  have : Fact (∃ F, Knot.IsSeifertSurface K F) := ⟨F, h.isSeifertSurface⟩
  GaugeAnalysis.PreferredClosure.isPreferredClosure_of_edges _ rfl inclM_collar_meridianSutures

end FurtherProofs.InstantonKnot
