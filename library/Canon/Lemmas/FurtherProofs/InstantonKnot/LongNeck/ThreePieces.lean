/-
Manifolds which consist of three pieces, joined in two long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PieceWeak
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CutTwice
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Pieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TwoCuts

/-!
# Three pieces

A manifold consists of three pieces which are joined in two long necks.  One may join the first two
pieces and then the third one, or the last two pieces and then the first one.  A section is cut into
the same three parts in both ways.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.IsThreePieces A B C D`: four necks which fit together.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.isThreePieces`: necks which fit together.
* `FurtherProofs.InstantonKnot.LongNeck.IsThreePieces.isTwoCuts`: **the manifold is cut at two
  places.**
* `FurtherProofs.InstantonKnot.LongNeck.pieces_swap`: the halves in the other order.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

private theorem mul_eq {p q : ℝ} (h : p ≠ 0 → q = 1) : p * q = p :=
  mul_right_eq_self₀.2 (or_iff_not_imp_right.2 h)

private theorem mul_eq_zero_of {p q : ℝ} (h : p ≠ 0 → q = 0) : p * q = 0 :=
  mul_eq_zero.2 (or_iff_not_imp_left.2 h)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E₁₂ : Type*} [NormedAddCommGroup E₁₂] [NormedSpace ℝ E₁₂] {H₁₂ : Type*} [TopologicalSpace H₁₂]
  {I₁₂ : ModelWithCorners ℝ E₁₂ H₁₂} {M₁₂ : Type*} [TopologicalSpace M₁₂] [ChartedSpace H₁₂ M₁₂]
  [IsManifold I₁₂ ∞ M₁₂]
  {E₂₃ : Type*} [NormedAddCommGroup E₂₃] [NormedSpace ℝ E₂₃] {H₂₃ : Type*} [TopologicalSpace H₂₃]
  {I₂₃ : ModelWithCorners ℝ E₂₃ H₂₃} {M₂₃ : Type*} [TopologicalSpace M₂₃] [ChartedSpace H₂₃ M₂₃]
  [IsManifold I₂₃ ∞ M₂₃]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂]
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] {H₃ : Type*} [TopologicalSpace H₃]
  {I₃ : ModelWithCorners ℝ E₃ H₃} {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
  [IsManifold I₃ ∞ M₃] {n : ℕ} {T : MetricFrame I M n} {T₁₂ : MetricFrame I₁₂ M₁₂ n}
  {T₂₃ : MetricFrame I₂₃ M₂₃ n} {T₁ : MetricFrame I₁ M₁ n} {T₂ : MetricFrame I₂ M₂ n}
  {T₃ : MetricFrame I₃ M₃ n} {u : M₁₂ → ℝ} {v : M₂₃ → ℝ} {s₁ : M₁ → ℝ} {s₂ t₂ : M₂ → ℝ}
  {s₃ : M₃ → ℝ} {a b : ℝ}

theorem neckLeft_nonneg (t : ℝ) : 0 ≤ neckLeft t := by
  have h := Real.pi_pos
  have h1 := Real.smoothTransition.nonneg (t + 1 / 2)
  have h2 := Real.smoothTransition.le_one (t + 1 / 2)
  refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_ <;> rw [neckAngle] <;> nlinarith

namespace LongNeck

/-- The manifold `M` consists of the pieces `M₁`, `M₂` and `M₃`.  The neck `B` joins the first two
pieces, and `A` joins the third one to them.  The neck `D` joins the last two pieces, and `C` joins
the first one to them. -/
structure IsThreePieces (A : LongNeck T₁₂ u T₃ s₃ T b) (B : LongNeck T₁ s₁ T₂ s₂ T₁₂ a)
    (C : LongNeck T₁ s₁ T₂₃ v T a) (D : LongNeck T₂ t₂ T₃ s₃ T₂₃ b) : Prop where
  eq_one (y : M) : neckLeft (C.time y / a) ≠ 0 → neckLeft (A.time y / b) = 1
  left_left (x : M₁) : neckLeft (s₁ x / a - 1) ≠ 0 →
    B.left x ∈ A.left.source ∧ A.left (B.left x) = C.left x
  right_right (x : M₃) : neckLeft (s₃ x / b - 1) ≠ 0 →
    D.right x ∈ C.right.source ∧ C.right (D.right x) = A.right x
  mem_left (x : M₂) : x ∈ B.right.source → (B.right x ∈ A.left.source ↔ x ∈ D.left.source)
  mem_right (x : M₂) : x ∈ D.left.source → (D.left x ∈ C.right.source ↔ x ∈ B.right.source)
  left_right (x : M₂) : x ∈ B.right.source → x ∈ D.left.source →
    A.left (B.right x) = C.right (D.left x)
  time_left (x : M₁₂) : x ∈ A.left.source → C.time (A.left x) = B.time x
  time_right (x : M₂₃) : x ∈ C.right.source → A.time (C.right x) = D.time x

/-- The times on the earlier neck. -/
private theorem time_eq {A : LongNeck T₁₂ u T₃ s₃ T b} {B : LongNeck T₁ s₁ T₂ s₂ T₁₂ a}
    {C : LongNeck T₁ s₁ T₂₃ v T a} {D : LongNeck T₂ t₂ T₃ s₃ T₂₃ b}
    (h₁ : ∀ x ∈ B.left.source, A.left (B.left x) = C.left x)
    (hu : ∀ x ∈ B.right.source, u (B.right x) = t₂ x)
    (hv : ∀ x ∈ D.left.source, v (D.left x) = s₂ x)
    (h₂ : ∀ x ∈ B.right.source, x ∈ D.left.source → A.left (B.right x) = C.right (D.left x))
    {x : M₁₂} (hx : x ∈ A.left.source) : C.time (A.left x) = B.time x := by
  rcases lt_or_ge (B.time x) a with h | h
  · have h1 : x ∈ B.left.target := B.isNeckHalf_left.target_eq.superset h
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ B.left.source, B.left z = x :=
      ⟨_, B.left.map_target h1, B.left.right_inv h1⟩
    have h2 := B.isNeckHalf_left.source_eq.subset hz
    rw [h₁ z hz, C.isNeckHalf_left.apply_eq z h2, B.isNeckHalf_left.apply_eq z h2]
  · have h1 : x ∈ B.right.target :=
      B.isNeckHalf_right.target_eq.superset (show -B.time x < a by linarith [B.pos])
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ B.right.source, B.right z = x :=
      ⟨_, B.right.map_target h1, B.right.right_inv h1⟩
    have h2 := B.isNeckHalf_right.source_eq.subset hz
    have h3 : z ∈ D.left.source := D.isNeckHalf_left.source_eq.superset
      (show t₂ z < 2 * b from hu z hz ▸ A.isNeckHalf_left.source_eq.subset hx)
    have h4 := C.isNeckHalf_right.apply_eq (D.left z) (by rwa [hv z h3])
    rw [h₂ z hz h3]
    linarith [B.isNeckHalf_right.apply_eq z h2, hv z h3]

/-- **Three pieces** which are joined in two necks: on the middle piece the times are the same. -/
theorem isThreePieces {A : LongNeck T₁₂ u T₃ s₃ T b} {B : LongNeck T₁ s₁ T₂ s₂ T₁₂ a}
    {C : LongNeck T₁ s₁ T₂₃ v T a} {D : LongNeck T₂ t₂ T₃ s₃ T₂₃ b}
    (h₁ : ∀ x ∈ B.left.source, u (B.left x) ≤ 0 ∧ A.left (B.left x) = C.left x)
    (h₃ : ∀ x ∈ D.right.source, v (D.right x) ≤ 0 ∧ C.right (D.right x) = A.right x)
    (hu : ∀ x ∈ B.right.source, u (B.right x) = t₂ x)
    (hv : ∀ x ∈ D.left.source, v (D.left x) = s₂ x)
    (h₂ : ∀ x ∈ B.right.source, x ∈ D.left.source → A.left (B.right x) = C.right (D.left x)) :
    IsThreePieces A B C D := by
  have ha := B.pos
  have hb := A.pos
  have mA (x : M₁₂) : x ∈ A.left.source ↔ u x < 2 * b := Set.ext_iff.1 A.isNeckHalf_left.source_eq x
  have mC (x : M₂₃) : x ∈ C.right.source ↔ v x < 2 * a :=
    Set.ext_iff.1 C.isNeckHalf_right.source_eq x
  have hBC (x : M₁) : x ∈ B.left.source ↔ x ∈ C.left.source := by
    rw [B.isNeckHalf_left.source_eq, C.isNeckHalf_left.source_eq]
  have hAD (x : M₃) : x ∈ A.right.source ↔ x ∈ D.right.source := by
    rw [A.isNeckHalf_right.source_eq, D.isNeckHalf_right.source_eq]
  refine ⟨fun y hy => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, h₂,
    fun x => time_eq (fun x hx => (h₁ x hx).2) hu hv h₂, fun x hx => ?_⟩
  · have h : y ∈ C.left.target := not_not.1 fun h => hy (C.isSharedCutoff.symm.eq_zero h)
    obtain ⟨h1, h2⟩ := h₁ _ ((hBC _).2 (C.left.map_target h))
    rw [C.left.right_inv h] at h2
    rw [← h2, A.isNeckHalf_left.apply_eq _ (by linarith)]
    exact neckLeft_eq_one (by rw [div_le_iff₀ hb]; linarith)
  · have h := (hBC _).2 (not_not.1 fun h => hx (C.isSharedCutoff.eq_zero h))
    exact ⟨(mA _).2 (by linarith [(h₁ x h).1]), (h₁ x h).2⟩
  · have h := (hAD _).1 (not_not.1 fun h => hx (A.swap.isSharedCutoff.eq_zero h))
    exact ⟨(mC _).2 (by linarith [(h₃ x h).1]), (h₃ x h).2⟩
  · rw [mA, D.isNeckHalf_left.source_eq, hu x hx]
    rfl
  · rw [mC, B.isNeckHalf_right.source_eq, hv x hx]
    rfl
  · exact neg_injective (time_eq (A := C.swap) (B := D.swap) (C := A.swap) (D := B.swap)
      (fun x hx => (h₃ x hx).2) hv hu (fun x hx hx' => (h₂ x hx' hx).symm) hx)

namespace IsThreePieces

variable {A : LongNeck T₁₂ u T₃ s₃ T b} {B : LongNeck T₁ s₁ T₂ s₂ T₁₂ a}
  {C : LongNeck T₁ s₁ T₂₃ v T a} {D : LongNeck T₂ t₂ T₃ s₃ T₂₃ b} (h : IsThreePieces A B C D)
include h

/-- The three pieces in the other order. -/
theorem swap : IsThreePieces C.swap D.swap A.swap B.swap where
  eq_one y hy := by
    have h1 : neckLeft (C.time y / a) = 0 := by
      by_contra h1
      have h2 := A.neckLeft_sq_add y
      rw [h.eq_one y h1, one_pow, add_eq_left, sq_eq_zero_iff] at h2
      exact hy h2
    have h2 := C.neckLeft_sq_add y
    rwa [h1, sq, zero_mul, zero_add, pow_eq_one_iff_of_nonneg (neckLeft_nonneg _) two_ne_zero] at h2
  left_left := h.right_right
  right_right := h.left_left
  mem_left := h.mem_right
  mem_right := h.mem_left
  left_right x hx hx' := (h.left_right x hx' hx).symm
  time_left x hx := congrArg Neg.neg (h.time_right x hx)
  time_right x hx := congrArg Neg.neg (h.time_left x hx)

end IsThreePieces

/-- The cut-off of the first half on this half. -/
private theorem left_time (X : LongNeck T₁ s₁ T₃ s₃ T b) {x : M₁}
    (hx : neckLeft (s₁ x / b - 1) ≠ 0) :
    x ∈ X.left.source ∧ neckLeft (X.time (X.left x) / b) = neckLeft (s₁ x / b - 1) := by
  have h : x ∈ X.left.source := not_not.1 fun h => hx (X.isSharedCutoff.eq_zero h)
  exact ⟨h, X.isSharedCutoff.apply_eq x h⟩

/-- The cut-off of the first half on the manifold. -/
private theorem exists_left (X : LongNeck T₁ s₁ T₃ s₃ T b) {y : M}
    (hy : neckLeft (X.time y / b) ≠ 0) :
    ∃ x ∈ X.left.source, X.left x = y ∧ neckLeft (s₁ x / b - 1) = neckLeft (X.time y / b) := by
  have h : y ∈ X.left.target := not_not.1 fun h => hy (X.isSharedCutoff.symm.eq_zero h)
  exact ⟨_, X.left.map_target h, X.left.right_inv h, X.isSharedCutoff.symm.apply_eq y h⟩

namespace IsThreePieces

variable {A : LongNeck T₁₂ u T₃ s₃ T b} {B : LongNeck T₁ s₁ T₂ s₂ T₁₂ a}
  {C : LongNeck T₁ s₁ T₂₃ v T a} {D : LongNeck T₂ t₂ T₃ s₃ T₂₃ b} (h : IsThreePieces A B C D)
include h

/-- On the first piece the manifold is not cut at the later neck. -/
private theorem first {x : M₁} (hx : neckLeft (s₁ x / a - 1) ≠ 0) :
    neckLeft (A.time (C.left x) / b) = 1 ∧ neckLeft (A.swap.time (C.left x) / b) = 0 ∧
      neckLeft (u (B.left x) / b - 1) = 1 := by
  have h1 : neckLeft (A.time (C.left x) / b) = 1 := h.eq_one _ (by rwa [(C.left_time hx).2])
  have h2 := A.neckLeft_sq_add (C.left x)
  rw [h1, one_pow, add_eq_left, sq_eq_zero_iff] at h2
  obtain ⟨h3, h4⟩ := h.left_left x hx
  exact ⟨h1, h2, (A.isSharedCutoff.apply_eq _ h3).symm.trans (by rw [h4, h1])⟩

/-- The first part of the first two pieces. -/
private theorem first_left (x : M₁₂) :
    neckLeft (u x / b - 1) * neckLeft (C.time (A.left x) / a) = neckLeft (B.time x / a) ∧
      (neckLeft (B.time x / a) ≠ 0 → C.left.symm (A.left x) = B.left.symm x) := by
  have h1 : neckLeft (B.time x / a) ≠ 0 → x ∈ A.left.source ∧ neckLeft (u x / b - 1) = 1 ∧
      C.left.symm (A.left x) = B.left.symm x := fun hx => by
    obtain ⟨x, hx1, rfl, hx2⟩ := B.exists_left hx
    rw [← hx2] at hx
    obtain ⟨h2, h3⟩ := h.left_left x hx
    refine ⟨h2, (h.first hx).2.2, ?_⟩
    rw [h3, C.left.left_inv (C.left_time hx).1, B.left.left_inv hx1]
  refine ⟨?_, fun hx => (h1 hx).2.2⟩
  by_cases hx : x ∈ A.left.source
  · rw [h.time_left x hx, mul_comm]
    exact mul_eq fun hx => (h1 hx).2.1
  · have h2 : neckLeft (u x / b - 1) = 0 := A.isSharedCutoff.eq_zero hx
    rw [h2, zero_mul]
    exact (not_not.1 fun h3 => hx (h1 h3).1).symm

/-- The second part of the first two pieces. -/
private theorem second_left (x : M₁₂) :
    neckLeft (u x / b - 1) * neckLeft (C.swap.time (A.left x) / a) =
      neckLeft (B.swap.time x / a) * neckLeft (t₂ (B.right.symm x) / b - 1) ∧
      (neckLeft (u x / b - 1) * neckLeft (C.swap.time (A.left x) / a) ≠ 0 →
        C.right.symm (A.left x) = D.left (B.right.symm x)) := by
  by_cases h1 : x ∈ B.right.target
  · obtain ⟨x, hx, rfl⟩ : ∃ z ∈ B.right.source, B.right z = x :=
      ⟨_, B.right.map_target h1, B.right.right_inv h1⟩
    rw [B.right.left_inv hx]
    by_cases h2 : x ∈ D.left.source
    · have h3 := (h.mem_left x hx).2 h2
      have h4 := (h.mem_right x h2).2 hx
      have h5 := h.left_right x hx h2
      have h6 := A.isSharedCutoff.apply_eq _ h3
      have h7 := D.isSharedCutoff.apply_eq _ h2
      rw [← h.time_right _ h4, ← h5] at h7
      refine ⟨?_, fun _ => by rw [h5, C.right.left_inv h4]⟩
      rw [← h6, ← h7, swap_time, swap_time, h.time_left _ h3, mul_comm]
    · have h3 : neckLeft (u (B.right x) / b - 1) = 0 :=
        A.isSharedCutoff.eq_zero fun h3 => h2 ((h.mem_left x hx).1 h3)
      have h4 : neckLeft (t₂ x / b - 1) = 0 := D.isSharedCutoff.eq_zero h2
      simp [h3, h4]
  · have h2 : neckLeft (B.swap.time x / a) = 0 := B.swap.isSharedCutoff.symm.eq_zero h1
    have h3 : neckLeft (u x / b - 1) * neckLeft (C.swap.time (A.left x) / a) = 0 := by
      refine mul_eq_zero_of fun h3 => ?_
      have h4 : x ∈ A.left.source := not_not.1 fun h4 => h3 (A.isSharedCutoff.eq_zero h4)
      rw [swap_time, h.time_left x h4]
      exact h2
    exact ⟨by rw [h3, h2, zero_mul], fun h4 => (h4 h3).elim⟩

/-- The middle piece is cut in both necks. -/
private theorem middle (x : M₂) : neckLeft (t₂ x / b - 1) * neckLeft (v (D.left x) / a - 1) =
    neckLeft (s₂ x / a - 1) * neckLeft (u (B.right x) / b - 1) ∧
      (neckLeft (t₂ x / b - 1) * neckLeft (v (D.left x) / a - 1) ≠ 0 →
        C.right (D.left x) = A.left (B.right x)) := by
  by_cases h1 : x ∈ B.right.source <;> by_cases h2 : x ∈ D.left.source
  · have h3 := (h.mem_left x h1).2 h2
    have h4 := (h.mem_right x h2).2 h1
    have h5 := h.left_right x h1 h2
    refine ⟨?_, fun _ => h5.symm⟩
    have e1 := A.isSharedCutoff.apply_eq _ h3
    have e2 := B.swap.isSharedCutoff.apply_eq x h1
    have e3 := C.swap.isSharedCutoff.apply_eq _ h4
    have e4 := D.isSharedCutoff.apply_eq x h2
    rw [← h.time_right _ h4, ← h5] at e4
    have e5 : neckLeft (C.swap.time (C.swap.left (D.left x)) / a) =
        neckLeft (B.swap.time (B.swap.left x) / a) := by
      rw [swap_time, swap_time, swap_left, swap_left, ← h5, h.time_left _ h3]
    rw [← e1, ← e2, ← e3, ← e4, e5, mul_comm]
  · have e1 : neckLeft (t₂ x / b - 1) = 0 := D.isSharedCutoff.eq_zero h2
    have e2 : neckLeft (u (B.right x) / b - 1) = 0 :=
      A.isSharedCutoff.eq_zero fun h3 => h2 ((h.mem_left x h1).1 h3)
    simp [e1, e2]
  · have e1 : neckLeft (s₂ x / a - 1) = 0 := B.swap.isSharedCutoff.eq_zero h1
    have e2 : neckLeft (v (D.left x) / a - 1) = 0 :=
      C.swap.isSharedCutoff.eq_zero fun h3 => h1 ((h.mem_right x h2).1 h3)
    simp [e1, e2]
  · have e1 : neckLeft (s₂ x / a - 1) = 0 := B.swap.isSharedCutoff.eq_zero h1
    have e2 : neckLeft (t₂ x / b - 1) = 0 := D.isSharedCutoff.eq_zero h2
    simp [e1, e2]

/-- The first piece on the manifold. -/
private theorem first_symm (y : M) :
    neckLeft (A.time y / b) * neckLeft (B.time (A.left.symm y) / a) = neckLeft (C.time y / a) ∧
      (neckLeft (C.time y / a) ≠ 0 → B.left.symm (A.left.symm y) = C.left.symm y) := by
  have h1 : neckLeft (C.time y / a) ≠ 0 → y ∈ A.left.target ∧
      B.left.symm (A.left.symm y) = C.left.symm y := fun hy => by
    obtain ⟨x, hx1, rfl, hx2⟩ := C.exists_left hy
    rw [← hx2] at hy
    obtain ⟨h2, h3⟩ := h.left_left x hy
    rw [← h3, A.left.left_inv h2, B.left.left_inv (B.left_time hy).1, h3, C.left.left_inv hx1]
    exact ⟨h3 ▸ A.left.map_source h2, rfl⟩
  refine ⟨?_, fun hy => (h1 hy).2⟩
  by_cases hy : y ∈ A.left.target
  · rw [← h.time_left _ (A.left.map_target hy), A.left.right_inv hy, mul_comm]
    exact mul_eq (h.eq_one y)
  · have h2 : neckLeft (A.time y / b) = 0 := A.isSharedCutoff.symm.eq_zero hy
    rw [h2, zero_mul]
    exact (not_not.1 fun h3 => hy (h1 h3).1).symm

/-- The middle piece on the manifold. -/
private theorem middle_symm (y : M) :
    neckLeft (A.time y / b) * neckLeft (B.swap.time (A.left.symm y) / a) =
      neckLeft (C.swap.time y / a) * neckLeft (D.time (C.right.symm y) / b) ∧
      (neckLeft (A.time y / b) * neckLeft (B.swap.time (A.left.symm y) / a) ≠ 0 →
        B.right.symm (A.left.symm y) = D.left.symm (C.right.symm y)) := by
  have e1 (hy : y ∈ A.left.target) : B.time (A.left.symm y) = C.time y := by
    rw [← h.time_left _ (A.left.map_target hy), A.left.right_inv hy]
  have e2 (hy : y ∈ C.right.target) : D.time (C.right.symm y) = A.time y := by
    rw [← h.time_right _ (C.right.map_target hy), C.right.right_inv hy]
  have e3 : neckLeft (A.time y / b) * neckLeft (B.swap.time (A.left.symm y) / a) ≠ 0 →
      y ∈ A.left.target := fun hy => not_not.1 fun h1 =>
    hy (mul_eq_zero_of_left (A.isSharedCutoff.symm.eq_zero h1) _)
  refine ⟨?_, fun hy => ?_⟩
  · by_cases h1 : y ∈ A.left.target <;> by_cases h2 : y ∈ C.right.target
    · rw [swap_time, swap_time, e1 h1, e2 h2, mul_comm]
    · have h3 : neckLeft (C.swap.time y / a) = 0 := C.swap.isSharedCutoff.symm.eq_zero h2
      rw [h3, swap_time, e1 h1, zero_mul, mul_eq_zero]
      exact .inr h3
    · have h3 : neckLeft (A.time y / b) = 0 := A.isSharedCutoff.symm.eq_zero h1
      rw [e2 h2, h3, zero_mul, mul_zero]
    · have h3 : neckLeft (A.time y / b) = 0 := A.isSharedCutoff.symm.eq_zero h1
      have h4 : neckLeft (C.swap.time y / a) = 0 := C.swap.isSharedCutoff.symm.eq_zero h2
      rw [h3, h4, zero_mul, zero_mul]
  · have h1 := e3 hy
    obtain ⟨x, hx, h2, -⟩ := B.swap.exists_left (right_ne_zero_of_mul hy)
    have h2 : B.right x = A.left.symm y := h2
    have h3 : B.right x ∈ A.left.source := h2 ▸ A.left.map_target h1
    have h4 := (h.mem_left x hx).1 h3
    have h5 : C.right (D.left x) = y := by
      rw [← h.left_right x hx h4, h2, A.left.right_inv h1]
    rw [← h2, B.right.left_inv hx, ← h5, C.right.left_inv ((h.mem_right x h4).2 hx),
      D.left.left_inv h4]

end IsThreePieces

end LongNeck

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]
  [FiniteDimensional ℝ E₁₂] [MeasurableSpace E₁₂] [BorelSpace E₁₂] [MeasurableSpace M₁₂]
  [BorelSpace M₁₂] [BoundarylessManifold I₁₂ M₁₂] [SigmaCompactSpace M₁₂]
  [FiniteDimensional ℝ E₂₃] [MeasurableSpace E₂₃] [BorelSpace E₂₃] [MeasurableSpace M₂₃]
  [BorelSpace M₂₃] [BoundarylessManifold I₂₃ M₂₃] [SigmaCompactSpace M₂₃]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace M₁]
  [BorelSpace M₁] [BoundarylessManifold I₁ M₁] [SigmaCompactSpace M₁]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace M₂]
  [BorelSpace M₂] [BoundarylessManifold I₂ M₂] [SigmaCompactSpace M₂]
  [FiniteDimensional ℝ E₃] [MeasurableSpace E₃] [BorelSpace E₃] [MeasurableSpace M₃]
  [BorelSpace M₃] [BoundarylessManifold I₃ M₃] [SigmaCompactSpace M₃]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : MetricBundle T V} {F₁₂ : MetricBundle T₁₂ V} {F₂₃ : MetricBundle T₂₃ V}
  {F₁ : MetricBundle T₁ V} {F₂ : MetricBundle T₂ V} {F₃ : MetricBundle T₃ V}

section Congr

variable {j : OpenPartialHomeomorph M₁ M} {i : OpenPartialHomeomorph M₂ M}
  {j' : OpenPartialHomeomorph M₃ M₁} {i' : OpenPartialHomeomorph M₃ M₂} {δ δ' ε ε' : ℝ}
  {χ : M₁ → ℝ} {χ₁ : M → ℝ} {ξ : M₂ → ℝ} {ξ₁ : M → ℝ} {χ' ξ' : M₃ → ℝ} {χ₁' : M₁ → ℝ}
  {ξ₁' : M₂ → ℝ}

/-- **Two ways of cutting off twice** agree if the products of the cut-offs do. -/
theorem MetricFrame.IsSharedCutoff.cutLp_cutLp_congr (h : T₁.IsSharedCutoff T j δ χ χ₁)
    (h' : T₃.IsSharedCutoff T₁ j' δ' χ' χ₁') (k : T₂.IsSharedCutoff T i ε ξ ξ₁)
    (k' : T₃.IsSharedCutoff T₂ i' ε' ξ' ξ₁') (hχ : ∀ x, χ' x * χ (j' x) = ξ' x * ξ (i' x))
    (hj : ∀ x, χ' x * χ (j' x) ≠ 0 → j (j' x) = i (i' x)) (f : Lp W 2 T.volume) :
    h'.cutLp W (h.cutLp W f) = k'.cutLp W (k.cutLp W f) := by
  refine Lp.ext ?_
  filter_upwards [h.coeFn_cutLp_cutLp h' f, k.coeFn_cutLp_cutLp k' f] with x h1 h2
  rw [h1, h2, ← hχ]
  rcases eq_or_ne (χ' x * χ (j' x)) 0 with hx | hx
  · rw [hx, zero_smul, zero_smul]
  · rw [hj x hx]

variable [T2Space M₁] [T2Space M₂] [T2Space M₃]

/-- **Two ways of cutting off sections of class `L²_1` twice.** -/
theorem MetricFrame.IsSharedCutoff.cutJets_cutJets_congr (h : T₁.IsSharedCutoff T j δ χ χ₁)
    (h' : T₃.IsSharedCutoff T₁ j' δ' χ' χ₁') (k : T₂.IsSharedCutoff T i ε ξ ξ₁)
    (k' : T₃.IsSharedCutoff T₂ i' ε' ξ' ξ₁') (hF : F₁.IsIdentification F j)
    (hF' : F₃.IsIdentification F₁ j') (hK : F₂.IsIdentification F i)
    (hK' : F₃.IsIdentification F₂ i') (hχ : ∀ x, χ' x * χ (j' x) = ξ' x * ξ (i' x))
    (hj : ∀ x, χ' x * χ (j' x) ≠ 0 → j (j' x) = i (i' x)) (J : F.jets) :
    h'.cutJets hF' (h.cutJets hF J) = k'.cutJets hK' (k.cutJets hK J) := by
  refine F₃.injective_jetValue ?_
  rw [h'.jetValue_cutJets, h.jetValue_cutJets, k'.jetValue_cutJets, k.jetValue_cutJets]
  exact h.cutLp_cutLp_congr h' k k' hχ hj _

end Congr

namespace LongNeck

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [T2Space M₁₂] [T2Space M₂₃]
  [T2Space M₁] [T2Space M₂] [T2Space M₃]

variable (W) in
/-- **The manifold is cut at two places.** -/
theorem IsThreePieces.isTwoCuts {A : LongNeck T₁₂ u T₃ s₃ T b} {B : LongNeck T₁ s₁ T₂ s₂ T₁₂ a}
    {C : LongNeck T₁ s₁ T₂₃ v T a} {D : LongNeck T₂ t₂ T₃ s₃ T₂₃ b} (h : IsThreePieces A B C D)
    (hA : F₁₂.IsIdentification F A.left) (hA' : F₃.IsIdentification F A.right)
    (hB : F₁.IsIdentification F₁₂ B.left) (hB' : F₂.IsIdentification F₁₂ B.right)
    (hC : F₁.IsIdentification F C.left) (hC' : F₂₃.IsIdentification F C.right)
    (hD : F₂.IsIdentification F₂₃ D.left) (hD' : F₃.IsIdentification F₂₃ D.right) :
    Pieces.IsTwoCuts (A.pieces W hA hA') (B.pieces W hB hB') (C.pieces W hC hC')
      (D.pieces W hD hD') := by
  set φA := A.isSharedCutoff
  set ψA := A.swap.isSharedCutoff
  set φB := B.isSharedCutoff
  set ψB := B.swap.isSharedCutoff
  set φC := C.isSharedCutoff
  set ψC := C.swap.isSharedCutoff
  set φD := D.isSharedCutoff
  set ψD := D.swap.isSharedCutoff
  have r1 (x : M₁) := mul_eq fun hx => (h.first (x := x) hx).2.2
  have r1' (x : M₃) := mul_eq fun hx => (h.swap.first (x := x) hx).2.2
  have r2 (x : M₁) := mul_eq fun hx => (h.first (x := x) hx).1
  have r2' (x : M₃) := mul_eq fun hx => (h.swap.first (x := x) hx).1
  have r3 (x : M₁) := mul_eq_zero_of fun hx => (h.first (x := x) hx).2.1
  have r3' (x : M₃) : neckLeft (s₃ x / b - 1) * neckLeft (C.time (A.right x) / a) = 0 := by
    simpa only [swap_time, swap_left, neg_neg] using
      mul_eq_zero_of fun hx => (h.swap.first (x := x) hx).2.1
  have r4 (x : M₂₃) : neckLeft (v x / a - 1) * neckLeft (A.time (C.right x) / b) =
      neckLeft (D.time x / b) * neckLeft (s₂ (D.left.symm x) / a - 1) ∧
      (neckLeft (v x / a - 1) * neckLeft (A.time (C.right x) / b) ≠ 0 →
        A.left.symm (C.right x) = B.right (D.left.symm x)) := by
    simpa only [swap_time, swap_left, swap_right, neg_neg] using h.swap.second_left x
  have m1 (x : M₁) (hx : neckLeft (s₁ x / a - 1) ≠ 0) : A.left.symm (C.left x) = B.left x := by
    obtain ⟨h1, h2⟩ := h.left_left x hx
    rw [← h2, A.left.left_inv h1]
  have m1' (x : M₃) (hx : neckLeft (s₃ x / b - 1) ≠ 0) : C.right.symm (A.right x) = D.right x := by
    obtain ⟨h1, h2⟩ := h.right_right x hx
    rw [← h2, C.right.left_inv h1]
  constructor
  · exact fun J =>
      (φA.cutJets_cutJets_eq φB φC hA hB hC r1 (fun x hx => (h.left_left x hx).2) J).symm
  · exact fun J => Prod.ext
      (ψC.cutJets_cutJets_congr φD φA ψB hC' hD hA hB' (fun x => (h.middle x).1)
        (fun x => (h.middle x).2) J)
      (ψC.cutJets_cutJets_eq ψD ψA hC' hD' hA' r1' (fun x hx => (h.right_right x hx).2) J)
  · refine fun J₁ J => Prod.ext ((map_add (φA.cutJets hA) _ _).trans (congrArg₂ _ ?_ ?_))
      ((map_add (ψA.cutJets hA') _ _).trans ((congrArg₂ _ ?_ ?_).trans (zero_add _)))
    · exact φC.symm.cutJets_cutJets_eq φA φB.symm hC.symm hA hB.symm (fun x => (h.first_left x).1)
        (fun x => (h.first_left x).2) J₁
    · exact ψC.symm.cutJets_cutJets_congr φA φD ψB.symm hC'.symm hA hD hB'.symm
        (fun x => (h.second_left x).1) (fun x => (h.second_left x).2) J
    · exact φC.symm.cutJets_cutJets_eq_zero ψA hC.symm hA' r3' J₁
    · exact ψC.symm.cutJets_cutJets_eq ψA ψD hC'.symm hA' hD' r2' m1' J
  · refine fun J J₃ => Prod.ext ((map_add (φC.cutJets hC) _ _).trans
      ((congrArg₂ _ ?_ ?_).trans (add_zero _))) ((map_add (ψC.cutJets hC') _ _).trans
        (congrArg₂ _ ?_ ?_))
    · exact φA.symm.cutJets_cutJets_eq φC φB hA.symm hC hB r2 m1 J
    · exact ψA.symm.cutJets_cutJets_eq_zero φC hA'.symm hC r3 J₃
    · exact φA.symm.cutJets_cutJets_congr ψC ψB φD.symm hA.symm hC' hB' hD.symm
        (fun x => (r4 x).1) (fun x => (r4 x).2) J
    · exact ψA.symm.cutJets_cutJets_eq ψC ψD.symm hA'.symm hC' hD'.symm
        (fun x => (h.swap.first_left x).1) (fun x => (h.swap.first_left x).2) J₃
  · exact fun f => (φA.cutLp_cutLp_eq φB φC r1 (fun x hx => (h.left_left x hx).2) f).symm
  · exact fun f => Prod.ext
      (ψC.cutLp_cutLp_congr φD φA ψB (fun x => (h.middle x).1) (fun x => (h.middle x).2) f)
      (ψC.cutLp_cutLp_eq ψD ψA r1' (fun x hx => (h.right_right x hx).2) f)
  · refine fun f₁ f => Prod.ext ((map_add (φA.cutLp W) _ _).trans (congrArg₂ _ ?_ ?_))
      ((map_add (ψA.cutLp W) _ _).trans ((congrArg₂ _ ?_ ?_).trans (zero_add _)))
    · exact φC.symm.cutLp_cutLp_eq φA φB.symm (fun x => (h.first_left x).1)
        (fun x => (h.first_left x).2) f₁
    · exact ψC.symm.cutLp_cutLp_congr φA φD ψB.symm (fun x => (h.second_left x).1)
        (fun x => (h.second_left x).2) f
    · exact φC.symm.cutLp_cutLp_eq_zero ψA r3' f₁
    · exact ψC.symm.cutLp_cutLp_eq ψA ψD r2' m1' f
  · refine fun f f₃ => Prod.ext ((map_add (φC.cutLp W) _ _).trans
      ((congrArg₂ _ ?_ ?_).trans (add_zero _))) ((map_add (ψC.cutLp W) _ _).trans
        (congrArg₂ _ ?_ ?_))
    · exact φA.symm.cutLp_cutLp_eq φC φB r2 m1 f
    · exact ψA.symm.cutLp_cutLp_eq_zero φC r3 f₃
    · exact φA.symm.cutLp_cutLp_congr ψC ψB φD.symm (fun x => (r4 x).1) (fun x => (r4 x).2) f
    · exact ψA.symm.cutLp_cutLp_eq ψC ψD.symm (fun x => (h.swap.first_left x).1)
        (fun x => (h.swap.first_left x).2) f₃
  · refine fun f₁ f₂ f₃ => (congrArg (· + _) (map_add (φA.symm.cutLp W) _ _)).trans
      ((add_assoc _ _ _).trans (congrArg₂ _ ?_ (((congrArg₂ _ ?_ ?_).trans
        (map_add (ψC.symm.cutLp W) _ _).symm))))
    · exact φB.symm.cutLp_cutLp_eq φA.symm φC.symm (fun x => (h.first_symm x).1)
        (fun x => (h.first_symm x).2) f₁
    · exact ψB.symm.cutLp_cutLp_congr φA.symm φD.symm ψC.symm (fun x => (h.middle_symm x).1)
        (fun x => (h.middle_symm x).2) f₂
    · exact (ψD.symm.cutLp_cutLp_eq ψC.symm ψA.symm (fun x => (h.swap.first_symm x).1)
        (fun x => (h.swap.first_symm x).2) f₃).symm

variable (W) in
/-- The halves of a neck in the other order. -/
theorem pieces_swap (X : LongNeck T₁ s₁ T₂ s₂ T a) (hF₁ : F₁.IsIdentification F X.left)
    (hF₂ : F₂.IsIdentification F X.right) :
    X.swap.pieces W hF₂ hF₁ = (X.pieces W hF₁ hF₂).swap := by
  simp only [pieces, Pieces.swap, swap_time, neg_neg, swap_left, swap_right, Pieces.mk.injEq]
  exact ⟨rfl, rfl, ContinuousLinearMap.ext fun _ => add_comm _ _,
    ContinuousLinearMap.ext fun _ => add_comm _ _⟩

end LongNeck

end FurtherProofs.InstantonKnot
