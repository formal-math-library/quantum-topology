/-
Connections which are constant on a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.ConstantEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.FourthNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Lengthened
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.MatchedGlue
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.OuterLimits

/-!
# Connections which are constant on a neck

Connections on the halves of a long neck, which are constant on the ends with the same limits, are
glued to a connection on the whole which is constant on the neck.  It does not change when the neck
becomes longer.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsConstant W B A`: the connection `A` is
  constant on the ends.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.glue_left`,
  `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.glue_right`: the glued connection on the halves.
* `FurtherProofs.InstantonKnot.LongNeck.HasOuterEnds.isConstant_glue`: its other ends.
* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.glue_lengthened`: **longer necks**.
* `FurtherProofs.InstantonKnot.LongNeck.IsRow.glue_glue`: three pieces.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

namespace QuaternionBundle.Ends

variable {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {B : ∀ k, {B // (N k).term.IsCritical B}} {A : M → FormSpace}

variable (W B A) in
/-- The connection `A` is constant on the ends after the time `1`, with the limits `B`. -/
structure IsConstant : Prop where
  isConnection : F.IsConnection A
  apply_map (k : κ) (t : ℝ) (y : (N k).Slice) : 1 < ε k * t →
    A ((W.endAt k).map (t, y)) = liftForm ((B k).1 y)

/-- **Connections which are constant on the ends** exist for all limits. -/
theorem exists_isConstant [BoundarylessManifold I M] [J.Boundaryless] (W : F.Ends N ε)
    (B : ∀ k, {B // (N k).term.IsCritical B}) : ∃ A, W.IsConstant B A := by
  obtain ⟨A, hA, h⟩ := W.isEndSystem.exists_isConnection_map_eq (Φ := W.toEnd)
    fun k => (B k).2.1
  exact ⟨A, hA, h⟩

/-- Constant connections tend to their limits. -/
theorem IsConstant.mem_near [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    (h : W.IsConstant B A) : A ∈ W.near B :=
  ⟨A, 1, h.isConnection, .refl T A, h.apply_map⟩

/-- At moved points of some of the ends the connection is the same. -/
private theorem IsConstant.apply_moveEnds {η : Type*} {f : η → κ} {s : M → ℝ}
    (h : W.IsConstant B A)
    (hW : Pairwise (Function.onFun Disjoint fun k => (W.toEnd (f k)).toEnd.map.target))
    (hs : IsEndTime (fun k => (W.toEnd (f k)).toEnd) s) (c : TimeChange) (x : M) :
    A (moveEnds (fun k => (W.toEnd (f k)).toEnd) c x) = A x := by
  rcases le_or_gt (s x) 0 with h0 | h0
  · rw [moveEnds_of_neg hW c hs h0]
  · obtain ⟨k, t, y, h1, rfl, -⟩ := hs.exists_map_eq (Φ := fun k => (W.toEnd k).toEnd)
      W.isEndSystem h0
    have h2 := c.lt_toFun (c := 0) le_rfl (sub_pos.2 h1)
    have h3 : 1 < (W.toEnd (f k)).toEnd.sign * t := by linarith
    refine (congrArg A (moveEnds_map hW c k (p := (t, y)) (((W.endAt (f k)).mem_source_map _).2
      (zero_lt_one.trans h3)))).trans ((h.apply_map (f k) _ y ?_).trans
        (h.apply_map (f k) t y h3).symm)
    show 1 < (W.toEnd (f k)).toEnd.sign * ((W.toEnd (f k)).toEnd.sign * _)
    rw [MetricFrame.End.sign_mul]
    linarith

end QuaternionBundle.Ends

namespace LongNeck

omit [FiniteDimensional ℝ E]

section Neck

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*}
  [TopologicalSpace L] [ChartedSpace H₁ L] [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {X : LongNeck T' s T'' s' T r}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} (hX : X.JoinsEnds F W' W'')
  {B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B}}
  {B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}} (hB : ∀ k, B (.inl k) = B' (.inl k))
  {A' : L → FormSpace} {A'' : R → FormSpace} (hA' : W'.IsConstant B A')
  (hA'' : W''.IsConstant B' A'')
include hX hB hA' hA''

/-- On the neck the glued connection is constant. -/
private theorem JoinsEnds.exists_glue_eq {x : L} (h0 : 0 < s x) (hx : s x < 2 * r) :
    ∃ (k : η) (y : (K k).Slice), A' x = liftForm ((B (.inl k)).1 y) ∧
      A'' (X.right.symm (X.left x)) = A' x := by
  obtain ⟨k, t, y, ht, rfl, -, h1⟩ := hX.exists_map_eq h0 hx
  have h2 : A' ((W'.endAt (.inl k)).map (t, y)) = liftForm ((B (.inl k)).1 y) :=
    hA'.apply_map (.inl k) t y (by
      show 1 < 1 * t
      linarith [ht.1])
  refine ⟨k, y, h2, ?_⟩
  rw [h1, h2, hB k]
  exact hA''.apply_map (.inl k) _ y (by
    show 1 < -1 * (t - (2 * r + 6))
    linarith [ht.2])

/-- The glued connection on the left half. -/
theorem JoinsEnds.glue_left {x : L} (hx : s x < 2 * r) : X.glue A' A'' (X.left x) = A' x := by
  rcases le_or_gt (s x) 0 with h0 | h0
  · rw [X.glue_eq A' A'' (by linarith [X.isNeckHalf_left.apply_eq x hx, X.pos]),
      X.left_symm_left hx]
  · obtain ⟨k, y, -, h1⟩ := hX.exists_glue_eq hB hA' hA'' h0 hx
    have h2 := X.glue_sub A' A'' (X.left x)
    rwa [X.left_symm_left hx, h1, sub_self, smul_zero, sub_eq_zero] at h2

/-- The glued connection on the right half. -/
theorem JoinsEnds.glue_right {x : R} (hx : s' x < 2 * r) : X.glue A' A'' (X.right x) = A'' x := by
  rcases le_or_gt (s' x) 0 with h0 | h0
  · have h1 : -X.time (X.right x) = s' x - r := X.isNeckHalf_right.apply_eq x hx
    rw [← X.swap_glue]
    exact (X.swap.glue_eq A'' A' (by
      show -X.time (X.right x) ≤ _
      linarith [X.pos])).trans (congrArg A'' (X.swap.left_symm_left hx))
  · have h1 : s (X.left.symm (X.right x)) = 2 * r - s' x := X.swap.time_right_symm_left h0 hx
    have h2 : X.left (X.left.symm (X.right x)) = X.right x := X.left.right_inv <|
      X.isNeckHalf_left.target_eq.superset <| by
        show X.time (X.right x) < r
        linarith [X.isNeckHalf_right.apply_eq x hx]
    obtain ⟨k, y, -, h3⟩ := hX.exists_glue_eq hB hA' hA'' (x := X.left.symm (X.right x))
      (by linarith) (by linarith)
    have h4 := hX.glue_left hB hA' hA'' (x := X.left.symm (X.right x)) (by linarith)
    rw [h2] at h3 h4
    exact h4.trans (h3.symm.trans (congrArg A'' (X.swap.left_symm_left hx)))

/-- **The glued connection** is constant on the other ends. -/
theorem HasOuterEnds.isConstant_glue [FiniteDimensional ℝ E] (hW : X.HasOuterEnds W' W'' W) :
    W.IsConstant (outerLimits B B') (X.glue A' A'') where
  isConnection := X.isConnection_glue hX.isIdentification_left hX.isIdentification_right
    hA'.isConnection hA''.isConnection
  apply_map := by
    have hr := X.pos
    rintro (k | k) t y ht
    · have h0 : 0 < ε k * t := zero_lt_one.trans ht
      have h1 := hX.isEndTime_left.eq_neg_one _ (W'.map_inr_notMem k (p := (t, y)) h0)
      exact (congrArg _ (hW.apply_left k (t, y) h0)).trans ((hX.glue_left hB hA' hA''
        (h1.trans_lt (by linarith))).trans (hA'.apply_map (.inr k) t y ht))
    · have h0 : 0 < ε' k * t := zero_lt_one.trans ht
      have h1 := hX.isEndTime_right.eq_neg_one _ (W''.map_inr_notMem k (p := (t, y)) h0)
      exact (congrArg _ (hW.apply_right k (t, y) h0)).trans ((hX.glue_right hB hA' hA''
        (h1.trans_lt (by linarith))).trans (hA''.apply_map (.inr k) t y ht))

/-- The components of the glued connection do not change when the neck becomes longer. -/
theorem JoinsEnds.components_glue (S : Slab r) {a : ℝ} (ha : 0 ≤ a) :
    (X.longer S a).components (X.glue A' A'') = X.glue A' A'' := by
  funext y
  ext i : 1
  rw [MetricFrame.Stretch.components_apply]
  by_cases hy : X.time y + r ∈ Ioo S.lower S.upper
  · have h1 : y ∈ X.left.target := X.isNeckHalf_left.target_eq.superset <| by
      show X.time y < r
      linarith [hy.2, S.le]
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ X.left.source, X.left x = y :=
      ⟨_, X.left.map_target h1, X.left.right_inv h1⟩
    have h2 : s x < 2 * r := X.isNeckHalf_left.source_eq.subset hx
    rw [X.isNeckHalf_left.apply_eq x h2, sub_add_cancel] at hy
    obtain ⟨k, z, h3, -⟩ := hX.exists_glue_eq hB hA' hA'' (S.nonneg.trans_lt hy.1) h2
    have h4 : A' x 0 = 0 := congrArg (fun a => a 0) h3
    simp [hX.longer_eq S ha, hX.glue_left hB hA' hA'' h2, add_smul, Finset.sum_add_distrib,
      Matrix.one_apply, Matrix.single_apply, ite_and, Finset.sum_ite_irrel, h4]
  · simp [X.longer_eq_one S ha hy, Matrix.one_apply]

/-- **The glued connection does not change** when the neck becomes longer. -/
theorem JoinsEnds.glue_lengthened (S : Slab r) {a : ℝ} (ha : 0 ≤ a) :
    (hX.lengthened S ha).glue A' A'' = X.glue A' A'' := by
  have h0 := hX.joinsEnds_lengthened S ha
  funext y
  rcases lt_or_ge (X.time y) r with hy | hy
  · have h1 : y ∈ X.left.target := X.isNeckHalf_left.target_eq.superset hy
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ X.left.source, X.left x = y :=
      ⟨_, X.left.map_target h1, X.left.right_inv h1⟩
    have h2 : s x < 2 * r := X.isNeckHalf_left.source_eq.subset hx
    have h3 := (S.left a).strictMono h2
    rw [← apply_moveEnds W'.disjoint_inl (S.left a) hX.isEndTime_left x, Slab.left_toFun,
      S.flow_of_ge ha S.le] at h3
    have h4 := longerHalf_moveEnds (X := X) W'.disjoint_inl hX.isEndTime_left (S.left a) x
    rw [hX.glue_left hB hA' hA'' h2, ← h4]
    exact (h0.glue_left hB hA' hA'' (h3.trans_eq (by ring))).trans
      (hA'.apply_moveEnds W'.disjoint_inl hX.isEndTime_left (S.left a) x)
  · have h1 : y ∈ X.right.target := X.isNeckHalf_right.target_eq.superset <| by
      show -X.time y < r
      linarith [X.pos]
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ X.right.source, X.right x = y :=
      ⟨_, X.right.map_target h1, X.right.right_inv h1⟩
    have h2 : s' x < 2 * r := X.isNeckHalf_right.source_eq.subset hx
    have h3 : s' x ≤ 0 := by linarith [X.isNeckHalf_right.apply_eq x h2]
    have h4 : (hX.lengthened S ha).right x = X.right x := congrArg X.right
      (moveEnds_of_neg W''.disjoint_inl (S.right ha).symm hX.isEndTime_right h3)
    have h5 := h0.glue_right hB hA' hA'' (x := x) (by linarith)
    rw [h4] at h5
    rw [hX.glue_right hB hA' hA'' h2, h5]

end Neck

section Row

variable {M₁₂ : Type*} [TopologicalSpace M₁₂] [ChartedSpace H M₁₂] [IsManifold I ∞ M₁₂]
  {M₂₃ : Type*} [TopologicalSpace M₂₃] [ChartedSpace H M₂₃] [IsManifold I ∞ M₂₃]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I ∞ M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I ∞ M₂]
  {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace H M₃] [IsManifold I ∞ M₃]
  {T₁₂ : MetricFrame I M₁₂ 4} {T₂₃ : MetricFrame I M₂₃ 4} {T₁ : MetricFrame I M₁ 4}
  {T₂ : MetricFrame I M₂ 4} {T₃ : MetricFrame I M₃ 4} {u : M₁₂ → ℝ} {v : M₂₃ → ℝ} {s₁ : M₁ → ℝ}
  {s₂ t₂ : M₂ → ℝ} {s₃ : M₃ → ℝ} {a b : ℝ} {A : LongNeck T₁₂ u T₃ s₃ T b}
  {B : LongNeck T₁ s₁ T₂ s₂ T₁₂ a} {C : LongNeck T₁ s₁ T₂₃ v T a} {D : LongNeck T₂ t₂ T₃ s₃ T₂₃ b}

/-- Off the left half its weight is zero. -/
private theorem weight_smul_eq_zero (X : LongNeck T₁ s₁ T₂ s₂ T a) {y : M} {v : FormSpace}
    (h : y ∈ X.left.target → v = 0) : X.weight y • v = 0 := by
  by_cases hy : y ∈ X.left.target
  · rw [h hy, smul_zero]
  · have h1 : a ≤ X.time y := not_lt.1 fun h1 => hy (X.isNeckHalf_left.target_eq.superset h1)
    rw [X.weight_eq_zero (by linarith [X.pos]), zero_smul]

/-- The three pieces in the other order. -/
private theorem IsRow.swap (h : IsRow A B C D) : IsRow C.swap D.swap A.swap B.swap where
  left_left := h.right_right
  right_right := h.left_left
  time_left := h.time_right
  time_right := h.time_left
  left_right x hx hx' := (h.left_right x hx' hx).symm

/-- The section on the first piece. -/
private theorem IsRow.first (h : IsRow A B C D) (Z : M₁ → FormSpace) (y : M) :
    A.weight y • B.weight (A.left.symm y) • Z (B.left.symm (A.left.symm y)) =
      C.weight y • Z (C.left.symm y) := by
  by_cases hy : y ∈ C.left.target
  · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ C.left.source, C.left x = y :=
      ⟨_, C.left.map_target hy, C.left.right_inv hy⟩
    have h0 : s₁ x < 2 * a := C.isNeckHalf_left.source_eq.subset hx
    obtain ⟨h1, h2⟩ := h.left_left x (B.isNeckHalf_left.source_eq.superset h0)
    have h3 : u (B.left x) < 2 * b := h1.trans_lt (by linarith [A.pos])
    have h4 : A.weight (C.left x) = 1 := by
      have h5 := A.isNeckHalf_left.apply_eq _ h3
      have h6 := A.weight_add (C.left x)
      rwa [A.swap.weight_eq_zero, add_zero] at h6
      rw [swap_time, ← h2]
      linarith [A.pos]
    have h5 : B.weight (B.left x) = C.weight (C.left x) := by
      rw [weight, weight, B.isNeckHalf_left.apply_eq x h0, C.isNeckHalf_left.apply_eq x h0]
    rw [h4, one_smul, C.left_symm_left h0, ← h2, A.left_symm_left h3, B.left_symm_left h0, h5, h2]
  · rw [C.weight_smul_eq_zero fun hy' => (hy hy').elim]
    refine A.weight_smul_eq_zero fun hy' => B.weight_smul_eq_zero fun hx => (hy ?_).elim
    have h1 := h.isThreePieces.time_left _ (A.left.map_target hy')
    rw [A.left.right_inv hy'] at h1
    exact C.isNeckHalf_left.target_eq.superset (h1.trans_lt (B.isNeckHalf_left.target_eq.subset hx))

/-- The section on the middle piece. -/
private theorem IsRow.middle (h : IsRow A B C D) (Z : M₂ → FormSpace) (y : M) :
    A.weight y • B.swap.weight (A.left.symm y) • Z (B.right.symm (A.left.symm y)) =
      C.swap.weight y • D.weight (C.right.symm y) • Z (D.left.symm (C.right.symm y)) := by
  have h0 := h.isThreePieces
  by_cases hy : y ∈ A.left.target
  · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ A.left.source, A.left x = y :=
      ⟨_, A.left.map_target hy, A.left.right_inv hy⟩
    have h1 := h0.time_left x hx
    rw [A.left.left_inv hx]
    by_cases hx' : x ∈ B.right.target
    · obtain ⟨z, hz, rfl⟩ : ∃ z ∈ B.right.source, B.right z = x :=
        ⟨_, B.right.map_target hx', B.right.right_inv hx'⟩
      have hz' := (h0.mem_left z hz).1 hx
      have h2 := (h0.mem_right z hz').2 hz
      have h3 := h0.left_right z hz hz'
      have h4 := h0.time_right _ h2
      rw [← h3] at h4
      rw [B.right.left_inv hz, h3, C.right.left_inv h2, D.left.left_inv hz', ← h3, smul_comm,
        weight, weight, weight, weight, swap_time, swap_time, h1, h4]
    · rw [B.swap.weight_smul_eq_zero fun h2 => (hx' h2).elim, smul_zero]
      refine (C.swap.weight_smul_eq_zero fun h2 => (hx' ?_).elim).symm
      have h3 : -C.time (A.left x) < a := C.isNeckHalf_right.target_eq.subset h2
      exact B.isNeckHalf_right.target_eq.superset (show -B.time x < a from h1 ▸ h3)
  · rw [A.weight_smul_eq_zero fun h1 => (hy h1).elim]
    refine (C.swap.weight_smul_eq_zero fun h1 => D.weight_smul_eq_zero fun h2 => (hy ?_).elim).symm
    have h3 := h0.time_right _ (C.right.map_target h1)
    rw [C.right.right_inv h1] at h3
    exact A.isNeckHalf_left.target_eq.superset (h3.trans_lt (D.isNeckHalf_left.target_eq.subset h2))

/-- **Sections over three pieces** are glued to the same section in both orders. -/
theorem IsRow.glue_glue (h : IsRow A B C D) (Z₁ : M₁ → FormSpace) (Z₂ : M₂ → FormSpace)
    (Z₃ : M₃ → FormSpace) :
    A.glue (B.glue Z₁ Z₂) Z₃ = C.glue Z₁ (D.glue Z₂ Z₃) := by
  funext y
  have h1 := h.first Z₁ y
  have h2 := h.middle Z₂ y
  have h3 : C.swap.weight y • D.swap.weight (C.right.symm y) •
      Z₃ (D.right.symm (C.right.symm y)) = A.swap.weight y • Z₃ (A.right.symm y) :=
    h.swap.first Z₃ y
  simp only [glue, smul_add, h1, h2, h3, add_assoc]

end Row

end LongNeck

end FurtherProofs.InstantonKnot
