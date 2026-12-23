/-
Three pieces which are joined in two necks of any lengths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.HoledPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LengthenedData
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LongerFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RowData
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RowMetrics

/-!
# Two necks of any lengths

Three pieces are joined in two necks, and a metric and a perturbation are given on the whole.  Both
necks become longer, independently of each other, and the perturbation stays the same.  Then the
data are still joined from those of the pieces, first in one neck or first in the other one.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsRow.isHalfAt_right`: the second neck becomes longer.
* `FurtherProofs.InstantonKnot.LongNeck.IsRow.isHalfAt_lengthened_left`: **the first piece and the
  rest**.
* `FurtherProofs.InstantonKnot.LongNeck.IsRow.isHalfAt_lengthened_right`: **the last piece and the
  rest**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The time of the ends is after the time of the neck. -/
theorem IsEndTime.lt_time {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ η : Type*} {N : κ → SliceDatum J}
    {ε : κ → ℝ} {V : F.Ends N ε} {f : η → κ} {v : M → ℝ}
    (hv : IsEndTime (fun k => (V.toEnd (f k)).toEnd) v) {t : ℝ} (ht : 0 ≤ t) {x : M}
    (hx : t < v x) : t < V.time x := by
  by_contra! h
  exact (hv.lt_of_lt (ht.trans_lt hx) (by linarith)).false

namespace LongNeck

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {M₁₂ : Type*} [TopologicalSpace M₁₂] [ChartedSpace H M₁₂] [IsManifold I ∞ M₁₂]
  {M₂₃ : Type*} [TopologicalSpace M₂₃] [ChartedSpace H M₂₃] [IsManifold I ∞ M₂₃]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I ∞ M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I ∞ M₂]
  {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace H M₃] [IsManifold I ∞ M₃]
  {T : MetricFrame I M 4} {T₁₂ : MetricFrame I M₁₂ 4} {T₂₃ : MetricFrame I M₂₃ 4}
  {T₁ : MetricFrame I M₁ 4} {T₂ : MetricFrame I M₂ 4} {T₃ : MetricFrame I M₃ 4}
  {F : QuaternionBundle T} {F₁₂ : QuaternionBundle T₁₂} {F₂₃ : QuaternionBundle T₂₃}
  {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂} {F₃ : QuaternionBundle T₃}
  {u : M₁₂ → ℝ} {v : M₂₃ → ℝ} {s₁ : M₁ → ℝ} {s₂ t₂ : M₂ → ℝ} {s₃ : M₃ → ℝ} {a b : ℝ}
  {A : LongNeck T₁₂ u T₃ s₃ T b} {B : LongNeck T₁ s₁ T₂ s₂ T₁₂ a}
  {C : LongNeck T₁ s₁ T₂₃ v T a} {D : LongNeck T₂ t₂ T₃ s₃ T₂₃ b}
  {η η' κ κ' : Type*} {K : η → SliceDatum J} {K' : η' → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}
  {W₁₂ : F₁₂.Ends (Sum.elim K' N) (Sum.elim (fun _ => 1) ε)}
  {W₂₃ : F₂₃.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W₁ : F₁.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W₂ : F₂.Ends (Sum.elim K' K) (Sum.elim (fun _ => 1) fun _ => -1)}
  {W₃ : F₃.Ends (Sum.elim K' N') (Sum.elim (fun _ => -1) ε')}
  (h : IsRow A B C D) {S₁ : Slab a} {S₂ : Slab b} {m n t : ℝ} {P Q : Family F Unit}
include h

/-- **If the second neck becomes longer**, then the data are still joined in the first one. -/
theorem IsRow.isHalfAt_right [MeasurableSpace M₂₃] [BorelSpace M₂₃] [MeasurableSpace M₁]
    [BorelSpace M₁] {P₂₃ Q₂₃ : Family F₂₃ Unit} {P₁ : Family F₁ Unit} (hn : 0 ≤ n) (ht : 0 ≤ t)
    (hQ : A.IsLengthOf S₂ (P.metric ()) (P.term ()) n Q)
    (hQ₂₃ : D.IsLengthOf S₂ (P₂₃.metric ()) (P₂₃.term ()) n Q₂₃)
    (h₁ : C.IsHalfAt t P () P₁ ()) (h₂₃ : C.swap.IsHalfAt t P () P₂₃ ()) :
    C.IsHalfAt t Q () P₁ () ∧ C.swap.IsHalfAt t Q () Q₂₃ () := by
  refine ⟨⟨fun {x} hx => ?_, fun hZ hY hx hZY => ?_⟩, fun {x} hx => ?_, fun hZ hY hx hZY => ?_⟩
  · rw [hQ.metric_eq]
    exact (congrArg₂ (· * ·) (h.longer_left S₂ hn (C.isNeckHalf_left.source_eq.superset
      (show s₁ x < 2 * a by linarith))) (h₁.metric_eq hx)).trans (one_mul _)
  · rw [hQ.term_eq hZ, h₁.term_eq hZ hY hx hZY]
  · rw [hQ.metric_eq, hQ₂₃.metric_eq]
    exact congrArg₂ (· * ·) (h.longer_right S₂ n (C.isNeckHalf_right.source_eq.superset
      (show v x < 2 * a by linarith))) (h₂₃.metric_eq hx)
  · rw [hQ.term_eq hZ, hQ₂₃.term_eq hY, h₂₃.term_eq hZ hY hx hZY]

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] (hm : 0 ≤ m) (hn : 0 ≤ n)
  (ht : 0 ≤ t) (hA : A.JoinsEnds F W₁₂ W₃) (hA' : A.HasOuterEnds W₁₂ W₃ W)
  (hC : C.JoinsEnds F W₁ W₂₃) (hC' : C.HasOuterEnds W₁ W₂₃ W)
  (hQ : C.IsLengthOf S₁ (A.longer S₂ n * P.metric ()) (P.term ()) m Q) {G : Set M}
  (hG : IsCompact G)
include hn ht hA hC hQ

include hA' in
/-- **The first piece and the rest**: the data are joined in the first neck. -/
theorem IsRow.isHalfAt_lengthened_left [MeasurableSpace M₂₃] [BorelSpace M₂₃]
    [SigmaCompactSpace M₂₃] [T2Space M₂₃] [MeasurableSpace M₁] [BorelSpace M₁]
    [SigmaCompactSpace M₁] [T2Space M₁]
    {P₂₃ Q₂₃ : Family F₂₃ Unit} {P₁ : Family F₁ Unit} (hD : D.JoinsEnds F₂₃ W₂ W₃)
    (hD' : D.HasOuterEnds W₂ W₃ W₂₃) (hS : t ≤ S₁.lower) (hS' : S₁.upper ≤ 2 * a - t)
    (hQ₂₃ : D.IsLengthOf S₂ (P₂₃.metric ()) (P₂₃.term ()) n Q₂₃)
    (h₁ : C.IsHalfAt t P () P₁ ()) (h₂₃ : C.swap.IsHalfAt t P () P₂₃ ())
    (metric₁ : ∀ x, t < W₁.time x → (P₁.metric ()).toFun x = 1)
    (metric₂₃ : ∀ x, t < W₂₃.time x → (P₂₃.metric ()).toFun x = 1)
    (term₁ : ∀ k, (W₁.toEnd (.inl k)).IsSliceTermAfter (P₁.term ()) t)
    (term₂₃ : ∀ k, (W₂₃.toEnd (.inl k)).IsSliceTermAfter (P₂₃.term ()) t)
    (hGC : ∀ y ∉ G, (C.longer S₁ m).toFun y = 1) :
    (hC.lengthened S₁ hm).IsHalfAt t (Q.stretch hG hGC) () P₁ () ∧
      (hC.lengthened S₁ hm).swap.IsHalfAt t (Q.stretch hG hGC) () Q₂₃ () := by
  obtain ⟨h1, h2⟩ := h.isHalfAt_right hn ht (Q := hA.longerFamily hA' S₂ hn P) ⟨rfl, fun _ => rfl⟩
    hQ₂₃ h₁ h₂₃
  have h3 (y : M) : (Q.metric ()).toFun y =
      (C.longer S₁ m).toFun y * ((hA.longerFamily hA' S₂ hn P).metric ()).toFun y := by
    rw [hQ.metric_eq]
    rfl
  have h4 (Z) (hZ : F.IsConnection Z) : Q.term () Z = (hA.longerFamily hA' S₂ hn P).term () Z :=
    hQ.term_eq hZ
  refine ⟨h1.lengthened_left hC S₁ hm ht hS hS' h3 h4 hG hGC
      (fun x hx => metric₁ x (hC.isEndTime_left.lt_time ht hx)) term₁,
    h2.lengthened_right hC S₁ hm ht hS hS' h3 h4 hG hGC (fun x hx => ?_) fun k Z hZ y z hy =>
      (congrFun (hQ₂₃.term_eq hZ) _).trans (term₂₃ k Z hZ y z hy)⟩
  have h5 := hC.isEndTime_right.lt_time ht hx
  rw [hQ₂₃.metric_eq]
  exact (congrArg₂ (· * ·) (hD.longer_eq_one_of_time_pos S₂ hn hD' x (ht.trans_lt h5))
    (metric₂₃ x h5)).trans (one_mul _)

include hC' in
/-- **The last piece and the rest**: the data are joined in the second neck. -/
theorem IsRow.isHalfAt_lengthened_right [MeasurableSpace M₁₂] [BorelSpace M₁₂]
    [SigmaCompactSpace M₁₂] [T2Space M₁₂] [MeasurableSpace M₃] [BorelSpace M₃]
    [SigmaCompactSpace M₃] [T2Space M₃]
    {P₁₂ Q₁₂ : Family F₁₂ Unit} {P₃ : Family F₃ Unit} (hm : 0 ≤ m)
    (hB : B.JoinsEnds F₁₂ W₁ W₂.swap) (hB' : B.HasOuterEnds W₁ W₂.swap W₁₂.swap)
    (hS : t ≤ S₂.lower) (hS' : S₂.upper ≤ 2 * b - t)
    (hQ₁₂ : B.IsLengthOf S₁ (P₁₂.metric ()) (P₁₂.term ()) m Q₁₂)
    (h₁₂ : A.IsHalfAt t P () P₁₂ ()) (h₃ : A.swap.IsHalfAt t P () P₃ ())
    (metric₁₂ : ∀ x, t < W₁₂.time x → (P₁₂.metric ()).toFun x = 1)
    (metric₃ : ∀ x, t < W₃.time x → (P₃.metric ()).toFun x = 1)
    (term₁₂ : ∀ k, (W₁₂.toEnd (.inl k)).IsSliceTermAfter (P₁₂.term ()) t)
    (term₃ : ∀ k, (W₃.toEnd (.inl k)).IsSliceTermAfter (P₃.term ()) t)
    (hGA : ∀ y ∉ G, (A.longer S₂ n).toFun y = 1) :
    (hA.lengthened S₂ hn).IsHalfAt t (Q.stretch hG hGA) () Q₁₂ () ∧
      (hA.lengthened S₂ hn).swap.IsHalfAt t (Q.stretch hG hGA) () P₃ () := by
  obtain ⟨h1, h2⟩ := h.isHalfAt_longer S₁ hm (P' := hC.longerFamily hC' S₁ hm P)
    (P₁₂' := Q₁₂) (fun _ => rfl) (fun _ _ => rfl) (fun y => by rw [hQ₁₂.metric_eq]; rfl)
      (fun _ => hQ₁₂.term_eq) ht h₁₂ h₃
  have h3 (y : M) : (Q.metric ()).toFun y =
      (A.longer S₂ n).toFun y * ((hC.longerFamily hC' S₁ hm P).metric ()).toFun y := by
    rw [hQ.metric_eq]
    show (C.longer S₁ m).toFun y * ((A.longer S₂ n).toFun y * (P.metric ()).toFun y) =
      (A.longer S₂ n).toFun y * ((C.longer S₁ m).toFun y * (P.metric ()).toFun y)
    rw [hC.longer_eq S₁ hm, hA.longer_eq S₂ hn, ← mul_assoc, ← mul_assoc]
    refine congrArg (· * _) ?_
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul]
    module
  have h4 (Z) (hZ : F.IsConnection Z) : Q.term () Z = (hC.longerFamily hC' S₁ hm P).term () Z :=
    hQ.term_eq hZ
  refine ⟨h1.lengthened_left hA S₂ hn ht hS hS' h3 h4 hG hGA (fun x hx => ?_)
      fun k Z hZ y z hy => (congrFun (hQ₁₂.term_eq hZ) _).trans (term₁₂ k Z hZ y z hy),
    h2.lengthened_right hA S₂ hn ht hS hS' h3 h4 hG hGA
      (fun x hx => metric₃ x (hA.isEndTime_right.lt_time ht hx)) term₃⟩
  have h5 := hA.isEndTime_left.lt_time ht hx
  rw [hQ₁₂.metric_eq]
  exact (congrArg₂ (· * ·) (hB.longer_eq_one_of_time_pos S₁ hm hB' x (ht.trans_lt h5))
    (metric₁₂ x h5)).trans (one_mul _)

end LongNeck

end FurtherProofs.InstantonKnot
