/-
The halves of the necks between three pieces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ConstantNecks
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LaterHalves
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LongerFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RowMetrics
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.TwoLengths

/-!
# Halves of necks between three pieces

Three pieces are joined in two necks, in two orders.  While the neck of the first step is longer,
the neck of the second step keeps its halves.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsRow.isSliceHalfAt_left`,
  `FurtherProofs.InstantonKnot.LongNeck.IsRow.isSliceHalfAt_right`: **the halves** of the second
  neck.
* `FurtherProofs.InstantonKnot.LongNeck.IsRow.time_lt_left`,
  `FurtherProofs.InstantonKnot.LongNeck.IsRow.time_lt_right`: places before the second neck.
* `FurtherProofs.InstantonKnot.LongNeck.HasOuterEnds.isConstant_glue_swap`: constant limits.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {η η' κ κ' : Type*} {K : η → SliceDatum J} {K' : η' → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}

/-- **Constant limits** for the ends in the other order. -/
theorem QuaternionBundle.Ends.isConstant_swap {b : ∀ k, {B // (Sum.elim K N k).term.IsCritical B}}
    {δ : η → ℝ} {V : F.Ends (Sum.elim K N) (Sum.elim δ ε)} {Z : M → FormSpace} :
    V.swap.IsConstant (Sum.rec (fun k => b (.inr k)) fun k => b (.inl k)) Z ↔ V.IsConstant b Z := by
  refine ⟨fun h => ⟨h.isConnection, ?_⟩, fun h => ⟨h.isConnection, ?_⟩⟩ <;> rintro (k | k) t y ht
  exacts [h.apply_map (.inr k) t y ht, h.apply_map (.inl k) t y ht, h.apply_map (.inr k) t y ht,
    h.apply_map (.inl k) t y ht]

namespace LongNeck

variable
  {M₁₂ : Type*} [TopologicalSpace M₁₂] [ChartedSpace H M₁₂] [IsManifold I ∞ M₁₂]
  {M₂₃ : Type*} [TopologicalSpace M₂₃] [ChartedSpace H M₂₃] [IsManifold I ∞ M₂₃]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I ∞ M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I ∞ M₂]
  {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace H M₃] [IsManifold I ∞ M₃]
  {T₁₂ : MetricFrame I M₁₂ 4} {T₂₃ : MetricFrame I M₂₃ 4}
  {T₁ : MetricFrame I M₁ 4} {T₂ : MetricFrame I M₂ 4} {T₃ : MetricFrame I M₃ 4}
  {F₁₂ : QuaternionBundle T₁₂} {F₂₃ : QuaternionBundle T₂₃}
  {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂} {F₃ : QuaternionBundle T₃}
  {u : M₁₂ → ℝ} {v : M₂₃ → ℝ} {s₁ : M₁ → ℝ} {s₂ t₂ : M₂ → ℝ} {s₃ : M₃ → ℝ} {a b : ℝ}
  {A : LongNeck T₁₂ u T₃ s₃ T b} {B : LongNeck T₁ s₁ T₂ s₂ T₁₂ a}
  {C : LongNeck T₁ s₁ T₂₃ v T a} {D : LongNeck T₂ t₂ T₃ s₃ T₂₃ b}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}
  {W₁₂ : F₁₂.Ends (Sum.elim K' N) (Sum.elim (fun _ => 1) ε)}
  {W₂₃ : F₂₃.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W₁ : F₁.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W₂ : F₂.Ends (Sum.elim K' K) (Sum.elim (fun _ => 1) fun _ => -1)}
  {W₃ : F₃.Ends (Sum.elim K' N') (Sum.elim (fun _ => -1) ε')} {S₁ : Slab a} {S₂ : Slab b} {t : ℝ}

section Constant

variable {b₁ : ∀ k, {B // (Sum.elim K N k).term.IsCritical B}}
  {b₂ : ∀ k, {B // (Sum.elim K' K k).term.IsCritical B}} {Z₁ : M₁ → FormSpace} {Z₂ : M₂ → FormSpace}

/-- **The first two pieces** with constant limits are joined. -/
theorem HasOuterEnds.isConstant_glue_swap (hB' : B.HasOuterEnds W₁ W₂.swap W₁₂.swap)
    (hB : B.JoinsEnds F₁₂ W₁ W₂.swap) (hb : ∀ k, b₁ (.inl k) = b₂ (.inr k))
    (hZ₁ : W₁.IsConstant b₁ Z₁) (hZ₂ : W₂.IsConstant b₂ Z₂) :
    W₁₂.IsConstant (Sum.rec (fun k => b₂ (.inl k)) fun k => b₁ (.inr k)) (B.glue Z₁ Z₂) := by
  refine QuaternionBundle.Ends.isConstant_swap.1 ?_
  convert hB'.isConstant_glue hB hb hZ₁ (QuaternionBundle.Ends.isConstant_swap.2 hZ₂) using 1
  funext k
  rcases k with k | k <;> rfl

end Constant

section Times

variable {K₁ : Set M₁} {K₂ : Set M₂} {K₃ : Set M₃}

omit [FiniteDimensional ℝ E] in
/-- The first two pieces before the neck `A`. -/
theorem IsRow.time_lt_left (h : IsRow A B C D) (hS₂ : 0 < S₂.lower) (k₁ : ∀ x ∈ K₁, s₁ x < a / 2)
    (k₂ : ∀ x ∈ K₂, s₂ x < a / 2) (k₂' : ∀ x ∈ K₂, t₂ x < b / 2 ∧ t₂ x < S₂.lower) :
    ∀ x ∈ B.right '' K₂ ∪ B.left '' K₁, u x < b / 2 ∧ u x < S₂.lower := by
  rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
  · rw [h.time_left x (B.isNeckHalf_right.source_eq.superset
      (show s₂ x < 2 * a by linarith [k₂ x hx, B.pos]))]
    exact k₂' x hx
  · have h7 := (h.left_left x (B.isNeckHalf_left.source_eq.superset
      (show s₁ x < 2 * a by linarith [k₁ x hx, B.pos]))).1
    exact ⟨by linarith [A.pos], by linarith⟩

omit [FiniteDimensional ℝ E] in
/-- The last two pieces after the neck `C`. -/
theorem IsRow.time_lt_right (h : IsRow A B C D) (hS₁ : 0 < 2 * a - S₁.upper)
    (k₃ : ∀ x ∈ K₃, s₃ x < b / 2) (k₂ : ∀ x ∈ K₂, s₂ x < a / 2 ∧ s₂ x < 2 * a - S₁.upper)
    (k₂' : ∀ x ∈ K₂, t₂ x < b / 2) :
    ∀ x ∈ D.right '' K₃ ∪ D.left '' K₂, v x < a / 2 ∧ v x < 2 * a - S₁.upper := by
  rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
  · have h7 := (h.right_right x (D.isNeckHalf_right.source_eq.superset
      (show s₃ x < 2 * b by linarith [k₃ x hx, A.pos]))).1
    exact ⟨by linarith [C.pos], by linarith⟩
  · rw [h.time_right x (D.isNeckHalf_left.source_eq.superset
      (show t₂ x < 2 * b by linarith [k₂' x hx, A.pos]))]
    exact k₂ x hx

end Times

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {P : Family F Unit}
  (h : IsRow A B C D) {n : ℝ} (hn : 0 ≤ n) (ht : 0 ≤ t)
include h hn ht

/-- **The halves of the neck `A`** while the neck `B` is longer. -/
theorem IsRow.isSliceHalfAt_left [MeasurableSpace M₁₂] [BorelSpace M₁₂] [MeasurableSpace M₃]
    [BorelSpace M₃] {P₁₂ : Family F₁₂ Unit} {P₃ : Family F₃ Unit} (hB : B.JoinsEnds F₁₂ W₁ W₂.swap)
    (hB' : B.HasOuterEnds W₁ W₂.swap W₁₂.swap) (hC : C.JoinsEnds F W₁ W₂₃)
    (hC' : C.HasOuterEnds W₁ W₂₃ W) (sA : A.IsSliceHalfAt W₁₂ t P () P₁₂ ())
    (sA₃ : A.swap.IsSliceHalfAt W₃ t P () P₃ ()) :
    A.IsSliceHalfAt W₁₂ t (hC.longerFamily hC' S₁ hn P) () (hB.longerFamily hB' S₁ hn P₁₂) () ∧
      A.swap.IsSliceHalfAt W₃ t (hC.longerFamily hC' S₁ hn P) () P₃ () := by
  obtain ⟨h1, h2⟩ := h.isHalfAt_longer S₁ hn (P' := hC.longerFamily hC' S₁ hn P)
    (P₁₂' := hB.longerFamily hB' S₁ hn P₁₂) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) ht sA.toIsHalfAt sA₃.toIsHalfAt
  exact ⟨⟨h1, fun {x} hx => (congrArg₂ (· * ·) (hB.longer_eq_one_of_time_pos S₁ hn hB' x hx)
    (sA.metric_eq_one hx)).trans (one_mul _), sA.isSliceTermAfter⟩, h2, sA₃.metric_eq_one,
      sA₃.isSliceTermAfter⟩

/-- **The halves of the neck `C`** while the neck `D` is longer. -/
theorem IsRow.isSliceHalfAt_right [MeasurableSpace M₂₃] [BorelSpace M₂₃] [MeasurableSpace M₁]
    [BorelSpace M₁] {P₂₃ : Family F₂₃ Unit} {P₁ : Family F₁ Unit} (hA : A.JoinsEnds F W₁₂ W₃)
    (hA' : A.HasOuterEnds W₁₂ W₃ W)
    (hD : D.JoinsEnds F₂₃ W₂ W₃) (hD' : D.HasOuterEnds W₂ W₃ W₂₃)
    (sC : C.swap.IsSliceHalfAt W₂₃ t P () P₂₃ ()) (sC₁ : C.IsSliceHalfAt W₁ t P () P₁ ()) :
    C.IsSliceHalfAt W₁ t (hA.longerFamily hA' S₂ hn P) () P₁ () ∧
      C.swap.IsSliceHalfAt W₂₃ t (hA.longerFamily hA' S₂ hn P) ()
        (hD.longerFamily hD' S₂ hn P₂₃) () := by
  obtain ⟨h1, h2⟩ := h.isHalfAt_right hn ht (Q := hA.longerFamily hA' S₂ hn P)
    (Q₂₃ := hD.longerFamily hD' S₂ hn P₂₃) ⟨rfl, fun _ => rfl⟩ ⟨rfl, fun _ => rfl⟩ sC₁.toIsHalfAt
      sC.toIsHalfAt
  exact ⟨⟨h1, sC₁.metric_eq_one, sC₁.isSliceTermAfter⟩, h2, fun {x} hx => (congrArg₂ (· * ·)
    (hD.longer_eq_one_of_time_pos S₂ hn hD' x hx) (sC.metric_eq_one hx)).trans (one_mul _),
      sC.isSliceTermAfter⟩

end LongNeck

end FurtherProofs.InstantonKnot
