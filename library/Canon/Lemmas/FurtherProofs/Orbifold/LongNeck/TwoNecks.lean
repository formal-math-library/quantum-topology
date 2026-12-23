/-
Manifolds which are cut at two necks.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.ThreePieces

/-!
# Two necks

A manifold is cut in a neck, and its second half is cut again in a later neck.  If the later neck
belongs to an infinite end, the first half of it is the manifold itself.  Then the manifold can be
cut in the later neck first, and the pieces are the same.

## Main definitions

* `FurtherProofs.Orbifold.LongNeck.IsSelf`: the first half is the manifold itself.
* `FurtherProofs.Orbifold.LongNeck.IsLater`: a neck in the second half of another one.

## Main result

* `FurtherProofs.Orbifold.LongNeck.IsLater.isTwoCuts`: the manifold is cut at both places.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [I₁.Boundaryless] {M₁ : Type*} [TopologicalSpace M₁] [OrbifoldSpace I₁ M₁] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {M₂ : Type*}
  [TopologicalSpace M₂] [OrbifoldSpace I₂ M₂] {E₃ : Type*} [NormedAddCommGroup E₃]
  [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃] {H₃ : Type*} [TopologicalSpace H₃]
  {I₃ : ModelWithCorners ℝ E₃ H₃} [I₃.Boundaryless] {M₃ : Type*} [TopologicalSpace M₃]
  [OrbifoldSpace I₃ M₃] {n : ℕ} {T : MetricFrame I M n} {T₁ : MetricFrame I₁ M₁ n}
  {T₂ : MetricFrame I₂ M₂ n} {T₃ : MetricFrame I₃ M₃ n} {s : M → ℝ} {s₁ : M₁ → ℝ} {s₂ t₂ : M₂ → ℝ}
  {s₃ : M₃ → ℝ} {a b : ℝ}

/-- The first half is a part of the manifold itself. -/
structure IsSelf (X : LongNeck T s T₃ s₃ T b) : Prop where
  left_apply (x : M) : X.left x = x
  left_symm_apply (x : M) : X.left.symm x = x

omit [I.Boundaryless] [I₃.Boundaryless] in
/-- The part of the manifold which is the first half. -/
private theorem IsSelf.mem_source_iff {X : LongNeck T s T₃ s₃ T b} (h : X.IsSelf) (x : M) :
    x ∈ X.left.source ↔ X.time x < b := by
  have h1 : x ∈ X.left.source ↔ x ∈ X.left.target :=
    ⟨fun hx => h.left_apply x ▸ X.left.map_source hx,
      fun hx => h.left_symm_apply x ▸ X.left.map_target hx⟩
  rw [h1, X.isNeckHalf_left.target_eq]
  rfl

/-- The manifold `M` has two necks `X` and `Y`.  The neck `X` lies in the second half of `Y`, where
it is called `D`. -/
structure IsLater (X : LongNeck T s T₃ s₃ T b) (Y : LongNeck T₁ s₁ T₂ s₂ T a)
    (D : LongNeck T₂ t₂ T₃ s₃ T₂ b) : Prop where
  isSelf : X.IsSelf
  isSelf' : D.IsSelf
  eq_one (y : M) : neckLeft (Y.time y / a) ≠ 0 → neckLeft (X.time y / b) = 1
  time_right (x : M₂) : x ∈ Y.right.source → X.time (Y.right x) = D.time x
  right_right (x : M₃) : neckLeft (s₃ x / b - 1) ≠ 0 →
    D.right x ∈ Y.right.source ∧ Y.right (D.right x) = X.right x

omit [I₁.Boundaryless] [I.Boundaryless] [I₂.Boundaryless] [I₃.Boundaryless] in
/-- The manifold consists of the first half of `Y`, the part between the necks and the end. -/
theorem IsLater.isThreePieces {X : LongNeck T s T₃ s₃ T b} {Y : LongNeck T₁ s₁ T₂ s₂ T a}
    {D : LongNeck T₂ t₂ T₃ s₃ T₂ b} (h : IsLater X Y D) : IsThreePieces X Y Y D where
  eq_one := h.eq_one
  left_left x hx := by
    have h1 : x ∈ Y.left.source := not_not.1 fun h1 => hx (Y.isSharedCutoff.eq_zero h1)
    refine ⟨(h.isSelf.mem_source_iff _).2 (not_le.1 fun h2 => ?_), h.isSelf.left_apply _⟩
    have h3 := h.eq_one (Y.left x) (by rwa [Y.isSharedCutoff.apply_eq x h1])
    rw [neckLeft_eq_zero ((one_half_lt_one.le).trans ((one_le_div X.pos).2 h2))] at h3
    exact zero_ne_one h3
  right_right := h.right_right
  mem_left x hx := by
    rw [h.isSelf.mem_source_iff, h.time_right x hx, h.isSelf'.mem_source_iff]
  mem_right x _ := by rw [h.isSelf'.left_apply]
  left_right x _ _ := by rw [h.isSelf.left_apply, h.isSelf'.left_apply]
  time_left x _ := by rw [h.isSelf.left_apply]
  time_right := h.time_right

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [T2Space M] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace M₁] [BorelSpace M₁]
  [SigmaCompactSpace M₁] [T2Space M₁] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace M₂]
  [BorelSpace M₂] [SigmaCompactSpace M₂] [T2Space M₂] [MeasurableSpace E₃] [BorelSpace E₃]
  [MeasurableSpace M₃] [BorelSpace M₃] [SigmaCompactSpace M₃] [T2Space M₃] {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {F₁ : MetricBundle T₁ V} {F₂ : MetricBundle T₂ V} {F₃ : MetricBundle T₃ V}

omit [SigmaCompactSpace M] [SigmaCompactSpace M₁] [SigmaCompactSpace M₂] [SigmaCompactSpace M₃] in
/-- **The manifold is cut at two places.** -/
theorem IsLater.isTwoCuts (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X : LongNeck T s T₃ s₃ T b} {Y : LongNeck T₁ s₁ T₂ s₂ T a} {D : LongNeck T₂ t₂ T₃ s₃ T₂ b}
    (h : IsLater X Y D) (hF : F.IsIdentification F X.left) (hF₃ : F₃.IsIdentification F X.right)
    (hF₁ : F₁.IsIdentification F Y.left) (hF₂ : F₂.IsIdentification F Y.right)
    (hD : F₂.IsIdentification F₂ D.left) (hD₃ : F₃.IsIdentification F₂ D.right) :
    InstantonKnot.Pieces.IsTwoCuts (X.pieces W hF hF₃) (Y.pieces W hF₁ hF₂) (Y.pieces W hF₁ hF₂)
      (D.pieces W hD hD₃) :=
  h.isThreePieces.isTwoCuts W hF hF₃ hF₁ hF₂ hF₁ hF₂ hD hD₃

end FurtherProofs.Orbifold.LongNeck
