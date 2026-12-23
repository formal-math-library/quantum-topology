/-
Three pieces over orbifolds which are joined in two necks, where the second neck becomes longer.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.NeckIntegral
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JoinedData
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LongerFamily
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.RowMetrics

/-!
# Two necks of any lengths over orbifolds

Three pieces are joined in two necks, and a metric and a perturbation are given on the whole.  The
second neck becomes longer, and the perturbation stays the same.  Then the data are still joined
from those of the first piece and of the last two pieces.

## Main results

* `FurtherProofs.Orbifold.LongNeck.IsRow.isHalfAt_right`: **the second neck becomes longer**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (Slab)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The time of the ends is after the time of the neck. -/
theorem IsEndTime.lt_time {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {κ η : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
    {V : F.Ends N ε} {f : η → κ} {v : M → ℝ} (hv : IsEndTime (fun k => (V.toEnd (f k)).toEnd) v)
    {t : ℝ} (ht : 0 ≤ t) {x : M} (hx : t < v x) : t < V.time x := by
  by_contra! h
  exact (hv.lt_of_lt (ht.trans_lt hx) (by linarith)).false

namespace LongNeck

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {M₁₂ : Type*} [TopologicalSpace M₁₂] [OrbifoldSpace I M₁₂] {M₂₃ : Type*} [TopologicalSpace M₂₃]
  [OrbifoldSpace I M₂₃] [MeasurableSpace M₂₃] [BorelSpace M₂₃] {M₁ : Type*} [TopologicalSpace M₁]
  [OrbifoldSpace I M₁] [MeasurableSpace M₁] [BorelSpace M₁] {M₂ : Type*} [TopologicalSpace M₂]
  [OrbifoldSpace I M₂] {M₃ : Type*} [TopologicalSpace M₃] [OrbifoldSpace I M₃]
  {T₁₂ : MetricFrame I M₁₂ 4} {T₂₃ : MetricFrame I M₂₃ 4} {T₁ : MetricFrame I M₁ 4}
  {T₂ : MetricFrame I M₂ 4} {T₃ : MetricFrame I M₃ 4} {F₂₃ : QuaternionBundle T₂₃}
  {F₁ : QuaternionBundle T₁} {u : M₁₂ → ℝ} {v : M₂₃ → ℝ} {s₁ : M₁ → ℝ} {s₂ t₂ : M₂ → ℝ}
  {s₃ : M₃ → ℝ} {a b n t : ℝ} {A : LongNeck T₁₂ u T₃ s₃ T b} {B : LongNeck T₁ s₁ T₂ s₂ T₁₂ a}
  {C : LongNeck T₁ s₁ T₂₃ v T a} {D : LongNeck T₂ t₂ T₃ s₃ T₂₃ b} {S : Slab b} {P Q : Family F Unit}
  {P₂₃ Q₂₃ : Family F₂₃ Unit} {P₁ : Family F₁ Unit}

/-- **If the second neck becomes longer**, then the data are still joined in the first one. -/
theorem IsRow.isHalfAt_right (h : IsRow A B C D) (hn : 0 ≤ n) (ht : 0 ≤ t)
    (hQ : A.IsLengthOf S (P.metric ()) (P.term ()) n Q)
    (hQ₂₃ : D.IsLengthOf S (P₂₃.metric ()) (P₂₃.term ()) n Q₂₃)
    (h₁ : C.IsHalfAt t P () P₁ ()) (h₂₃ : C.swap.IsHalfAt t P () P₂₃ ()) :
    C.IsHalfAt t Q () P₁ () ∧ C.swap.IsHalfAt t Q () Q₂₃ () := by
  refine ⟨⟨fun {x} hx => ?_, fun hZ hY hx hZY => ?_⟩, fun {x} hx => ?_, fun hZ hY hx hZY => ?_⟩
  · rw [hQ.metric_eq]
    exact (congrArg₂ (· * ·) (h.longer_left S hn (C.isNeckHalf_left.source_eq.superset
      (show s₁ x < 2 * a by linarith))) (h₁.metric_eq hx)).trans (one_mul _)
  · rw [hQ.term_eq hZ, h₁.term_eq hZ hY hx hZY]
  · rw [hQ.metric_eq, hQ₂₃.metric_eq]
    exact congrArg₂ (· * ·) (h.longer_right S n (C.isNeckHalf_right.source_eq.superset
      (show v x < 2 * a by linarith))) (h₂₃.metric_eq hx)
  · rw [hQ.term_eq hZ, hQ₂₃.term_eq hY, h₂₃.term_eq hZ hY hx hZY]

end LongNeck

end FurtherProofs.Orbifold
