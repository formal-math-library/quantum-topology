/-
Products in an orbifold for another Riemannian metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Products
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Stretch
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Global

/-!
# Products in an orbifold for another metric

A product of an interval and compact slices is one for each Riemannian metric.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.isProduct_stretch`: the theorem.
* `FurtherProofs.Orbifold.MetricFrame.isProductSystem_stretch`: systems of products.
-/

open scoped Manifold

namespace FurtherProofs.Orbifold.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} (G : T.Stretch)

/-- **Products for another metric.** -/
theorem isProduct_stretch {t : X → ℝ} {N : Set X} {J : Set ℝ} :
    (T.stretch G).IsProduct t N J ↔ T.IsProduct t N J := by
  have h (x : X) : (∃ i, (T.stretch G).frameDeriv i t x ≠ 0) ↔ ∃ i, T.frameDeriv i t x ≠ 0 :=
    InstantonKnot.MetricFrame.exists_frameDeriv_stretch_ne_zero G.cover
  exact ⟨fun h' => { h' with exists_ne_zero := fun x hx => (h x).1 (h'.exists_ne_zero x hx) },
    fun h' => { h' with exists_ne_zero := fun x hx => (h x).2 (h'.exists_ne_zero x hx) }⟩

/-- **Systems of products for another metric.** -/
theorem isProductSystem_stretch {κ : Type*} {Ω : Set X} {t : κ → X → ℝ} {N : κ → Set X}
    {J : κ → Set ℝ} : (T.stretch G).IsProductSystem Ω t N J ↔ T.IsProductSystem Ω t N J :=
  ⟨fun h => { h with isProduct := fun k => (isProduct_stretch G).1 (h.isProduct k) },
    fun h => { h with isProduct := fun k => (isProduct_stretch G).2 (h.isProduct k) }⟩

end FurtherProofs.Orbifold.MetricFrame
