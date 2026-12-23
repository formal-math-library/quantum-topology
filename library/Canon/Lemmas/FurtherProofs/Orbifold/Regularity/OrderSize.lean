/-
Sums, images and measurability of the size of sections over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.OrderSize
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OrderSize

/-!
# Rules for covariant derivatives of all orders over an orbifold

## Main results

* `FurtherProofs.Orbifold.MetricBundle.orderSize_add_le`: sums.
* `FurtherProofs.Orbifold.IsParallel.orderSize_le`: images under parallel maps.
* `FurtherProofs.Orbifold.MetricBundle.measurable_orderSize`: measurability.
-/

open scoped Topology
open Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {f g : X → V}

namespace MetricBundle

omit [I.Boundaryless] in
/-- Sections which agree near a point have the same derivatives there. -/
theorem orderSize_congr_of_eventuallyEq (m : ℕ) {x : X} (h : f =ᶠ[𝓝 x] g) :
    F.orderSize m f x = F.orderSize m g x := by
  induction m generalizing V with
  | zero => rw [orderSize_zero, orderSize_zero, h.eq_of_nhds]
  | succ m ih =>
    rw [orderSize_succ, orderSize_succ, h.eq_of_nhds]
    refine congrArg _ (ih ?_)
    filter_upwards [h.eventuallyEq_nhds] with y hy
    exact PiLp.ext fun i => deriv_congr_of_eventuallyEq hy i

/-- **Sums.** -/
theorem orderSize_add_le (m : ℕ) (hf : F.IsSmooth f) (hg : F.IsSmooth g) (x : X) :
    F.orderSize m (fun y => f y + g y) x ≤ F.orderSize m f x + F.orderSize m g x := by
  rw [(hf.add hg).orderSize_eq, hf.orderSize_eq, hg.orderSize_eq]
  exact InstantonKnot.MetricBundle.orderSize_add_le m hf hg _

/-- **Measurability.** -/
theorem measurable_orderSize [MeasurableSpace X] [BorelSpace X] (m : ℕ) (hf : F.IsSmooth f) :
    Measurable (F.orderSize m f) := by
  rw [show F.orderSize m f = F.cover.orderSize m (f ∘ proj) ∘ lift from funext (hf.orderSize_eq m)]
  exact (InstantonKnot.MetricBundle.measurable_orderSize m hf).comp measurable_lift

end MetricBundle

/-- **Images** under parallel maps which do not increase norms. -/
theorem IsParallel.orderSize_le {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [FiniteDimensional ℝ V'] {F' : MetricBundle T V'} {L : V →ₗ[ℝ] V'} (hL : IsParallel F F' L)
    (h1 : ∀ v, ‖L v‖ ≤ ‖v‖) (m : ℕ) (hf : F.IsSmooth f) (x : X) :
    F'.orderSize m (fun y => L (f y)) x ≤ F.orderSize m f x := by
  rw [(hL.isSmooth hf).orderSize_eq, hf.orderSize_eq]
  exact InstantonKnot.IsParallel.orderSize_le hL h1 m hf _

end FurtherProofs.Orbifold
