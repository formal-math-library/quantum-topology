/-
Products for another Riemannian metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Stretch
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Global

/-!
# Products for another metric

A product of an interval and compact slices is one for each Riemannian metric.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.isProduct_stretch`: the theorem.
* `FurtherProofs.InstantonKnot.MetricFrame.isProductSystem_stretch`: systems of products.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} (G : T.Stretch)

/-- Functions have the same critical points for all metrics. -/
theorem exists_frameDeriv_stretch_ne_zero {t : M → ℝ} {x : M} :
    (∃ i, frameDeriv (T.stretch G).frame i t x ≠ 0) ↔ ∃ i, frameDeriv T.frame i t x ≠ 0 := by
  refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩ <;> by_contra! h0
  · exact hi ((frameDeriv_stretch G i t x).trans (by simp [h0]))
  · refine hi (congrFun (Matrix.eq_zero_of_mulVec_eq_zero (G.det_pos x).ne'
      (v := fun j => frameDeriv T.frame j t x) (funext fun j => ?_)) i)
    exact (frameDeriv_stretch G j t x).symm.trans (h0 j)

/-- **Products for another metric.** -/
theorem isProduct_stretch {t : M → ℝ} {N : Set M} {J : Set ℝ} :
    (T.stretch G).IsProduct t N J ↔ T.IsProduct t N J :=
  ⟨fun h => { h with exists_ne_zero := fun x hx =>
      (exists_frameDeriv_stretch_ne_zero G).1 (h.exists_ne_zero x hx) },
    fun h => { h with exists_ne_zero := fun x hx =>
      (exists_frameDeriv_stretch_ne_zero G).2 (h.exists_ne_zero x hx) }⟩

/-- **Systems of products for another metric.** -/
theorem isProductSystem_stretch {κ : Type*} {Ω : Set M} {t : κ → M → ℝ} {N : κ → Set M}
    {J : κ → Set ℝ} : (T.stretch G).IsProductSystem Ω t N J ↔ T.IsProductSystem Ω t N J :=
  ⟨fun h => { h with isProduct := fun k => (isProduct_stretch G).1 (h.isProduct k) },
    fun h => { h with isProduct := fun k => (isProduct_stretch G).2 (h.isProduct k) }⟩

end FurtherProofs.InstantonKnot.MetricFrame
