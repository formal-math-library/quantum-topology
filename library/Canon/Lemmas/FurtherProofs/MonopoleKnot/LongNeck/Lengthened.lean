/-
Longer necks of four-manifolds with spin-c structures.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LongerNeck
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Negative
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.TwoFrames
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Equation

/-!
# Longer necks and spin-c structures

The metric of a four-manifold is changed in a part of a neck, and the neck becomes longer.  The
spin-c structure for the new metric is still that of the two halves.

## Main definition

* `FurtherProofs.MonopoleKnot.IsNeckOf.lengthened`: the longer neck.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.isIdentification_moved`: the points of the ends are
  moved, and the times on them run slower.
* `FurtherProofs.MonopoleKnot.IsNeckOf.isNeckOf_lengthened`: the joined ends.
* `FurtherProofs.MonopoleKnot.IsNeckOf.hasOuterEnds_lengthened`: the other ends.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- A change of the times on a cylinder. -/
private theorem isIdentification_changeTime (D : SliceDatum) {G : D.metric.cylinder.Stretch}
    {f : ℝ ≃ₜ ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f.symm) (h0 : ∀ t, deriv f t ≠ 0)
    (hG : ∀ p, G.toFun p = 1 + ((deriv f p.1)⁻¹ - 1) • Matrix.single 0 0 1) :
    (D.spinc.stretch G).plus.IsIdentification D.spinc.plus (changeTime D.Slice f) := by
  have h1 := (D.spinc.isIdentification_stretch (G := 1) isOpen_univ fun _ _ => rfl).1
  have h2 := ((MetricFrame.isIdentification_changeTime hf hf' h0 hG).trivial (V := ℝ)).trans
    h1.toIsIdentification.trivial
  have h3 := isIdentification_stretch_of_isIdentification D.isLocalFrameOn D.isLocalFrameOn
    D.contMDiff_field D.field_ne_zero D.contMDiff_field D.field_ne_zero rfl h2.toIsIdentification
      fun _ _ => rfl
  refine (h3.1.trans h1.symm).of_eqOnSource ⟨?_, fun _ _ => rfl⟩
  simp [changeTime]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {K : Type*}

/-- **The points of the ends are moved** by an identification of spin-c structures. -/
theorem SpincBundle.isIdentification_moved {Φ : K → S.End} {s : M → ℝ}
    (hΦ : Pairwise (Function.onFun Disjoint fun k => (Φ k).toMetricEnd.map.target))
    (hs : IsEndTime (fun k => (Φ k).toMetricEnd) s) (κ : TimeChange) :
    (S.stretch (hs.slowed κ.contDiff_slowness κ.slowness_pos)).plus.IsIdentification S.plus
      (hs.moved hΦ κ).toOpenPartialHomeomorph := by
  refine hs.isIdentification_moved_of_ends hΦ κ (S.isIdentification_stretch
    (isOpen_lt hs.contMDiff.continuous continuous_const) fun y hy => ?_).1.symm fun k => ?_
  · exact MetricFrame.IsNeckTime.slowed_eq_one _ _ _ (κ.slowness_eq_one (le_of_lt hy))
  · obtain ⟨G, hG, hG'⟩ := hs.exists_stretch κ k
    refine ((isIdentification_stretch_plus (Φ k).isIdentification_plus hG').symm.trans
      (isIdentification_changeTime (Φ k).datum (κ.contDiff_onEnd (Φ k).toMetricEnd)
        (κ.symm.contDiff_onEnd (Φ k).toMetricEnd) (fun t => ?_) hG)).trans
          (Φ k).isIdentification_plus
    rw [κ.deriv_onEnd]
    exact (κ.deriv_pos _).ne'

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*}
  [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4}
  {S' : SpincBundle T'} {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [FiniteDimensional ℝ E''] {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R] [IsManifold I'' ∞ R]
  {T'' : MetricFrame I'' R 4} {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  {X : LongNeck T' s T'' s' T r}

omit [FiniteDimensional ℝ E''] in
/-- The spin-c structure on one half of a longer neck. -/
private theorem isIdentification_longerHalf {Φ : K → S'.End}
    (hΦ : Pairwise (Function.onFun Disjoint fun k => (Φ k).toMetricEnd.map.target))
    (hs : IsEndTime (fun k => (Φ k).toMetricEnd) s) (κ : TimeChange) {G : T.Stretch}
    (hG : ∀ x ∈ X.left.source, G.toFun (X.left x) =
      (hs.slowed κ.contDiff_slowness κ.slowness_pos).toFun x)
    (h : S'.plus.IsIdentification S.plus X.left) :
    S'.plus.IsIdentification (S.stretch G).plus (X.longerHalf hΦ hs κ) :=
  (SpincBundle.isIdentification_moved hΦ hs κ).symm.trans
    (SpincBundle.isIdentification_stretch_plus h hG)

variable {κ κ' : Type*} {N : K → SliceDatum} {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum}
  {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ} {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)}
  {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}

/-- The joined ends are disjoint. -/
theorem SpincBundle.Ends.disjoint_inl (W : S.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)) :
    Pairwise (Function.onFun Disjoint fun k => (W.toEnd (.inl k)).toMetricEnd.map.target) :=
  W.isEndSystem.disjoint.comp_of_injective Sum.inl_injective

namespace IsNeckOf

variable (h : IsNeckOf X S W' W'') (Z : Slab r) {a : ℝ} (ha : 0 ≤ a)

/-- **The longer neck.** -/
def lengthened : LongNeck T' s T'' s' (T.stretch (X.longer Z a)) (r + a / 2) :=
  X.lengthen Z W'.disjoint_inl h.isEndTime_left W''.disjoint_inl h.isEndTime_right ha

/-- **The joined ends** of the longer neck. -/
theorem isNeckOf_lengthened :
    IsNeckOf (h.lengthened Z ha) (S.stretch (X.longer Z a)) W' W'' := by
  have h1 : S'.plus.IsIdentification (S.stretch (X.longer Z a)).plus (h.lengthened Z ha).left :=
    isIdentification_longerHalf (Φ := fun k => W'.toEnd (.inl k)) _ h.isEndTime_left (Z.left a)
      (fun _ => X.longer_left Z a) h.isIdentification_plus_left
  have h2 : S''.plus.IsIdentification (S.stretch (X.longer Z a)).plus (h.lengthened Z ha).right :=
    isIdentification_longerHalf (X := X.swap) (Φ := fun k => W''.toEnd (.inl k)) _
      h.isEndTime_right (Z.right ha) (fun _ => X.longer_right Z ha) h.isIdentification_plus_right
  refine ⟨h1, SpincBundle.isIdentification_minus_of_plus h1, h2,
    SpincBundle.isIdentification_minus_of_plus h2, h.isEndTime_left, h.isEndTime_right, h.sign_eq,
    fun k t y ht => ?_⟩
  have h0 (c t : ℝ) : ε' k * (c - t) = ε k * (t - c) := by
    rw [h.sign_eq]
    ring
  have h3 (t : ℝ) (ht : t ∈ Ioo 3 (2 * r + 3)) : X.left (W'.map (.inl k) (ε k * t, y)) =
      X.right (W''.map (.inl k) (ε' k * (2 * r + 6 - t), y)) := by
    rw [h0]
    exact h.apply_neck k t y ht
  rw [← h0]
  exact LongNeck.lengthen_left_map Z _ h.isEndTime_left _ h.isEndTime_right ha h3 ht

/-- The other ends do not meet the joined ones. -/
private theorem map_inr_notMem (W : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)) {k : κ}
    {p : ℝ × (N₁ k).Slice} (hp : 0 < ε₁ k * p.1) :
    W.map (.inr k) p ∉ ⋃ j, (W.toEnd (.inl j)).toMetricEnd.map.target := fun h => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  exact disjoint_left.1 (W.isEndSystem.disjoint (i := .inl j) (j := .inr k) Sum.inl_ne_inr) hj
    ((W.map (.inr k)).map_source ((W.mem_source_map (.inr k) p).2 hp))

/-- **The other ends** of the longer neck. -/
theorem hasOuterEnds_lengthened {W : S.Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)}
    (hW : HasOuterEnds X W' W'' W)
    {W₁ : (S.stretch (X.longer Z a)).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)}
    (h₁ : ∀ k p, W₁.map k p = W.map k p) : HasOuterEnds (h.lengthened Z ha) W' W'' W₁ where
  apply_left k p hp := by
    have hp' : 0 < ε₁ k * p.1 := (W₁.mem_source_map (.inl k) p).1 hp
    refine (h₁ (.inl k) p).trans ((hW.apply_left k p ((W.mem_source_map (.inl k) p).2 hp')).trans
      (congrArg X.left (moveEnds_of_notMem (map_inr_notMem W' hp')).symm))
  apply_right k p hp := by
    have hp' : 0 < ε₂ k * p.1 := (W₁.mem_source_map (.inr k) p).1 hp
    refine (h₁ (.inr k) p).trans ((hW.apply_right k p ((W.mem_source_map (.inr k) p).2 hp')).trans
      (congrArg X.right (moveEnds_of_notMem (map_inr_notMem W'' hp')).symm))

end IsNeckOf

end FurtherProofs.MonopoleKnot
