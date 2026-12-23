/-
Necks of every length on one manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Neck
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.MovedEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.One
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Lengthened.Core

/-!
# Longer necks

A manifold with a neck of length `2 r` is given.  Its metric is changed in a part of the neck, and
the neck becomes longer by `a`.  The halves of the longer neck are the same manifolds as before, and
their ends are joined in it.

## Main definitions

* `FurtherProofs.InstantonKnot.LongNeck.longer X S a`: the metric for which the neck `X` is longer
  by `a`.
* `FurtherProofs.InstantonKnot.LongNeck.lengthen`: the longer neck.
* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.lengthened`: the longer neck between the ends of
  two bundles.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.isSmoothFamily_longer`: the metrics depend smoothly on
  the length.
* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.joinsEnds_lengthened`: the ends are joined in
  the longer neck.
* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.longer_add`: necks which become longer twice.
* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.hasOuterEnds_lengthened`: the other ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace lateTime_pos_iff)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {δ : η → ℝ} {ε : κ → ℝ} (W : F.Ends (Sum.elim K N) (Sum.elim δ ε))

/-- The joined ends are disjoint. -/
theorem disjoint_inl :
    Pairwise (Function.onFun Disjoint fun k => (W.toEnd (.inl k)).toEnd.map.target) :=
  W.isEndSystem.disjoint.comp_of_injective Sum.inl_injective

/-- The other ends do not meet the joined ones. -/
theorem map_inr_notMem (k : κ) {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) :
    (W.endAt (.inr k)).map p ∉ ⋃ j, (W.toEnd (.inl j)).toEnd.map.target := fun h => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  exact disjoint_left.1 (W.isEndSystem.disjoint (i := .inl j) (j := .inr k) Sum.inl_ne_inr) hj
    ((W.endAt (.inr k)).map.map_source (((W.endAt (.inr k)).mem_source_map p).2 hp))

end QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R]
  {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ}

/-- The time on a part of the manifold, up to the sign, has a gradient of length at most one. -/
private theorem MetricFrame.IsIdentification.sum_sq_le {j : OpenPartialHomeomorph L M}
    (h : T'.IsIdentification T j) (hs : T'.IsNeckTime s) {τ : M → ℝ} (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    {δ c : ℝ} (hδ : δ * δ = 1) (hj : ∀ x ∈ j.source, τ (j x) = δ * s x + c) {y : M}
    (hy : y ∈ j.target) : ∑ i, frameDeriv T.frame i τ y ^ 2 ≤ 1 := by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨_, j.map_target hy, j.right_inv hy⟩
  refine (Finset.sum_congr rfl fun i _ => ?_).trans_le (hs.sum_sq_frameDeriv_le x)
  have h1 := congrFun (congrFun (h.gradientSq_eq hτ hs.contMDiff hδ hx
    (eventually_of_mem (j.open_source.mem_nhds hx) hj)) i) i
  rwa [MetricFrame.gradientSq, Matrix.vecMulVec_apply, MetricFrame.gradientSq,
    Matrix.vecMulVec_apply, ← pow_two, ← pow_two] at h1

namespace LongNeck

variable (X : LongNeck T' s T'' s' T r) (S : Slab r) (a : ℝ)

section Half

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {K : Type*} {Φ : K → T'.End J} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
  {B : ∀ k, MetricBundle (Φ k).frame V} {X}
  (hΦ : Pairwise (Function.onFun Disjoint fun k => (Φ k).map.target))
  (hs : IsEndTime Φ s) (κ : TimeChange) {G : T.Stretch}
  (hG : ∀ x ∈ X.left.source, G.toFun (X.left x) =
    (hs.slowed κ.contDiff_slowness κ.slowness_pos).toFun x)

/-- One half of a longer neck. -/
def longerHalf : OpenPartialHomeomorph L M :=
  (hs.moved hΦ κ).toOpenPartialHomeomorph.symm.trans X.left

include hG in
theorem isIdentification_longerHalf (hF : F'.IsIdentification F X.left)
    (hB : ∀ k, (B k).cylinder.IsIdentification F' (Φ k).map) :
    F'.IsIdentification (F.stretch G) (X.longerHalf hΦ hs κ) :=
  (hs.isIdentification_moved hΦ κ hB).symm.trans (hF.stretch hG)

theorem longerHalf_apply (x : L) : X.longerHalf hΦ hs κ x = X.left (moveEnds Φ κ.symm x) := rfl

theorem longerHalf_moveEnds (x : L) : X.longerHalf hΦ hs κ (moveEnds Φ κ x) = X.left x :=
  congrArg X.left (moveEnds_symm hΦ κ x)

theorem mem_source_longerHalf {x : L} :
    x ∈ (X.longerHalf hΦ hs κ).source ↔ s x < κ.toFun (2 * r) := by
  have h1 : x ∈ (X.longerHalf hΦ hs κ).source ↔ moveEnds Φ κ.symm x ∈ X.left.source := by
    rw [longerHalf, OpenPartialHomeomorph.trans_source]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  rw [h1, X.isNeckHalf_left.source_eq]
  show s _ < _ ↔ _
  rw [apply_moveEnds hΦ κ.symm hs, ← κ.strictMono.lt_iff_lt]
  show κ.toFun (κ.invFun _) < _ ↔ _
  rw [κ.right_inv]

theorem target_longerHalf : (X.longerHalf hΦ hs κ).target = X.left.target := by
  rw [longerHalf, OpenPartialHomeomorph.trans_target]
  exact inter_eq_left.2 fun _ _ => mem_univ _

/-- The half as a part of a Riemannian manifold. -/
private theorem isNeckHalf_longerHalf (hG : ∀ x ∈ X.left.source, G.toFun (X.left x) =
    (hs.slowed κ.contDiff_slowness κ.slowness_pos).toFun x) {τ : M → ℝ} {ℓ : ℝ}
    (hℓ : κ.toFun (2 * r) = 2 * ℓ) (hτ : ∀ y, τ y = κ.toFun (X.time y + r) - ℓ) :
    T'.IsNeckHalf (T.stretch G) (X.longerHalf hΦ hs κ) s τ ℓ where
  toIsIdentification := (isIdentification_longerHalf hΦ hs κ hG
    (X.isNeckHalf_left.toIsIdentification.trivial (V := ℝ))
      (B := fun k => MetricBundle.trivial (Φ k).frame ℝ) fun k => by
        rw [MetricBundle.cylinder_trivial]
        exact (Φ k).isIdentification.trivial).toIsIdentification
  source_eq := by
    ext x
    rw [mem_source_longerHalf, hℓ]
    rfl
  target_eq := by
    ext y
    rw [target_longerHalf, X.isNeckHalf_left.target_eq]
    show X.time y < r ↔ τ y < ℓ
    rw [hτ, sub_lt_iff_lt_add, ← two_mul, ← hℓ, κ.strictMono.lt_iff_lt]
    constructor <;> intro h <;> linarith
  apply_eq x hx := by
    have h1 : s (moveEnds Φ κ.symm x) = κ.invFun (s x) := apply_moveEnds hΦ κ.symm hs x
    have h2 : κ.invFun (s x) < 2 * r := by
      rwa [← κ.strictMono.lt_iff_lt, κ.right_inv, hℓ]
    rw [longerHalf_apply, hτ, X.isNeckHalf_left.apply_eq _ (h1.trans_lt h2), sub_add_cancel, h1,
      κ.right_inv]

end Half

section Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {J' : ModelWithCorners ℝ E'' H''} {K K' : Type*}
  {Φ : K → T'.End J} {Φ' : K' → T''.End J'} {X} {a}
  (hΦ : Pairwise (Function.onFun Disjoint fun k => (Φ k).map.target)) (hs : IsEndTime Φ s)
  (hΦ' : Pairwise (Function.onFun Disjoint fun k => (Φ' k).map.target)) (hs' : IsEndTime Φ' s')
  (ha : 0 ≤ a)

include ha in
/-- The left half of the longer neck. -/
private theorem isNeckHalf_longer_left : T'.IsNeckHalf (T.stretch (X.longer S a))
    (X.longerHalf hΦ hs (S.left a)) s (fun y => S.flow a (X.time y + r) - (r + a / 2))
      (r + a / 2) :=
  isNeckHalf_longerHalf _ _ _ (fun _ => X.longer_left S a) (by
    rw [Slab.left_toFun, S.flow_of_ge ha S.le]
    ring) fun y => rfl

/-- The right half of the longer neck. -/
private theorem isNeckHalf_longer_right : T''.IsNeckHalf (T.stretch (X.longer S a))
    (X.swap.longerHalf hΦ' hs' (S.right ha)) s'
      (fun y => -(S.flow a (X.time y + r) - (r + a / 2))) (r + a / 2) :=
  isNeckHalf_longerHalf (X := X.swap) _ _ _ (fun _ => X.longer_right S ha) (by
    rw [Slab.right_toFun, sub_self, S.flow_of_le S.nonneg]
    ring) fun y => by
      rw [Slab.right_toFun, swap_time, show 2 * r - (-X.time y + r) = X.time y + r by ring]
      ring

include hΦ hs hΦ' hs' ha in
/-- The time on the longer neck. -/
private theorem isNeckTime_longer : (T.stretch (X.longer S a)).IsNeckTime fun y =>
    S.flow a (X.time y + r) - (r + a / 2) := by
  have h0 : ContMDiff I 𝓘(ℝ) ∞ fun y => S.flow a (X.time y + r) - (r + a / 2) :=
    ((S.left a).contDiff_toFun.contMDiff.comp (X.isNeckTime.contMDiff.add contMDiff_const)).sub
      contMDiff_const
  have h1 := isNeckHalf_longer_left (X := X) S hΦ hs ha
  have h2 := isNeckHalf_longer_right (X := X) S hΦ' hs' ha
  refine ⟨h0, fun y => ?_⟩
  rcases lt_or_ge (S.flow a (X.time y + r) - (r + a / 2)) (r + a / 2) with hy | hy
  · exact h1.toIsIdentification.sum_sq_le X.isNeckTime_left h0 (one_mul 1) (c := -(r + a / 2))
      (fun x hx => by rw [h1.apply_eq x (h1.source_eq.subset hx), one_mul, sub_eq_add_neg])
        (h1.target_eq.superset hy)
  · refine h2.toIsIdentification.sum_sq_le X.isNeckTime_right h0 (δ := -1) (c := r + a / 2)
      (by norm_num) (fun x hx => ?_) (h2.target_eq.superset ?_)
    · linarith [h2.apply_eq x (h2.source_eq.subset hx)]
    · show -(S.flow a (X.time y + r) - (r + a / 2)) < r + a / 2
      linarith [X.pos]

variable (X) in
/-- **The longer neck.** -/
def lengthen : LongNeck T' s T'' s' (T.stretch (X.longer S a)) (r + a / 2) where
  left := X.longerHalf hΦ hs (S.left a)
  right := X.swap.longerHalf hΦ' hs' (S.right ha)
  time y := S.flow a (X.time y + r) - (r + a / 2)
  pos := by linarith [X.pos]
  isNeckTime := isNeckTime_longer S hΦ hs hΦ' hs' ha
  isNeckTime_left := X.isNeckTime_left
  isNeckTime_right := X.isNeckTime_right
  isNeckHalf_left := isNeckHalf_longer_left S hΦ hs ha
  isNeckHalf_right := isNeckHalf_longer_right S hΦ' hs' ha

/-- Two ends which are joined in the neck are joined in the longer neck. -/
theorem lengthen_left_map {k : K} {k' : K'} {y : (Φ k).Slice} {z : (Φ' k').Slice}
    (h : ∀ t ∈ Ioo 3 (2 * r + 3), X.left ((Φ k).map ((Φ k).sign * t, y)) =
      X.right ((Φ' k').map ((Φ' k').sign * (2 * r + 6 - t), z))) {t : ℝ}
    (ht : t ∈ Ioo 3 (2 * (r + a / 2) + 3)) :
    (X.lengthen S hΦ hs hΦ' hs' ha).left ((Φ k).map ((Φ k).sign * t, y)) =
      (X.lengthen S hΦ hs hΦ' hs' ha).right
        ((Φ' k').map ((Φ' k').sign * (2 * (r + a / 2) + 6 - t), z)) := by
  have h0 : S.flow (-a) (t - 3) < 2 * r := by
    rw [← (S.left a).strictMono.lt_iff_lt]
    simp only [Slab.left_toFun]
    rw [S.flow_flow_neg, S.flow_of_ge ha S.le]
    linarith [ht.2]
  have h1 : 0 < S.flow (-a) (t - 3) :=
    (S.left a).symm.lt_toFun (c := 0) (t := t - 3) le_rfl (by linarith [ht.1])
  have h2 := moveEnds_map hΦ (S.left a).symm k
    (((Φ k).mem_source_sign_mul y).2 (show 0 < t by linarith [ht.1]))
  have h3 := moveEnds_map hΦ' (S.right ha).symm k'
    (((Φ' k').mem_source_sign_mul z).2 (show 0 < 2 * (r + a / 2) + 6 - t by linarith [ht.2]))
  refine (congrArg X.left (h2.trans (congrArg _ ?_))).trans ((h (S.flow (-a) (t - 3) + 3)
    ⟨by linarith, by linarith⟩).trans (congrArg X.right (h3.trans (congrArg _ ?_))).symm)
  · refine Prod.ext ?_ rfl
    show (Φ k).sign * (S.flow (-a) ((Φ k).sign * ((Φ k).sign * t) - 3) + 3) = _
    rw [(Φ k).sign_mul]
  · refine Prod.ext ?_ rfl
    show (Φ' k').sign * (2 * r - S.flow (-a) (2 * r + a -
      ((Φ' k').sign * ((Φ' k').sign * (2 * (r + a / 2) + 6 - t)) - 3)) + 3) = _
    rw [(Φ' k').sign_mul, show 2 * r + a - (2 * (r + a / 2) + 6 - t - 3) = t - 3 by ring]
    ring

end Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {X} {a}
  (hX : X.JoinsEnds F W' W'') (ha : 0 ≤ a)

namespace JoinsEnds

include ha

/-- The longer neck between the ends of two bundles. -/
def lengthened : LongNeck T' s T'' s' (T.stretch (X.longer S a)) (r + a / 2) :=
  X.lengthen S W'.disjoint_inl hX.isEndTime_left W''.disjoint_inl hX.isEndTime_right ha

/-- **Bundles on the left half** of the longer neck. -/
theorem isIdentification_lengthened_left : F'.toMetricBundle.IsIdentification
    (F.stretch (X.longer S a)).toMetricBundle (hX.lengthened S ha).left :=
  isIdentification_longerHalf _ _ _ (fun _ => X.longer_left S a) hX.isIdentification_left
    fun k => (W'.toEnd (.inl k)).isIdentification

/-- **Bundles on the right half** of the longer neck. -/
theorem isIdentification_lengthened_right : F''.toMetricBundle.IsIdentification
    (F.stretch (X.longer S a)).toMetricBundle (hX.lengthened S ha).right :=
  isIdentification_longerHalf (X := X.swap) _ _ _ (fun _ => X.longer_right S ha)
    hX.isIdentification_right fun k => (W''.toEnd (.inl k)).isIdentification

/-- **The ends are joined** in the longer neck. -/
theorem joinsEnds_lengthened :
    (hX.lengthened S ha).JoinsEnds (F.stretch (X.longer S a)) W' W'' where
  isIdentification_left := hX.isIdentification_lengthened_left S ha
  isIdentification_right := hX.isIdentification_lengthened_right S ha
  isEndTime_left := hX.isEndTime_left
  isEndTime_right := hX.isEndTime_right
  apply_neck k t y ht := by
    have h1 (t : ℝ) (ht : t ∈ Ioo 3 (2 * r + 3)) : X.left ((W'.endAt (.inl k)).map (1 * t, y)) =
        X.right ((W''.endAt (.inl k)).map (-1 * (2 * r + 6 - t), y)) := by
      simpa only [one_mul, neg_one_mul, neg_sub] using hX.apply_neck k t y ht
    have h2 : (hX.lengthened S ha).left ((W'.endAt (.inl k)).map (1 * t, y)) =
        (hX.lengthened S ha).right ((W''.endAt (.inl k)).map
          (-1 * (2 * (r + a / 2) + 6 - t), y)) :=
      lengthen_left_map S W'.disjoint_inl hX.isEndTime_left W''.disjoint_inl hX.isEndTime_right ha
        h1 ht
    simpa only [one_mul, neg_one_mul, neg_sub] using h2

omit ha in
include hX in
/-- The gradient of the time on the neck. -/
private theorem gradientSq_time {y : M} (hy : X.time y + r ∈ Ioo 0 (2 * r)) :
    T.gradientSq X.time y = Matrix.single 0 0 1 := by
  have h1 := X.isNeckHalf_left
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ X.left.source, X.left x = y := by
    refine ⟨_, X.left.map_target (h1.target_eq.superset ?_), X.left.right_inv
      (h1.target_eq.superset ?_)⟩ <;> exact show X.time y < r by linarith [hy.2]
  rw [h1.apply_eq x (h1.source_eq.subset hx), sub_add_cancel] at hy
  rw [h1.toIsIdentification.gradientSq_eq X.isNeckTime.contMDiff X.isNeckTime_left.contMDiff
    (δ := 1) (c := -r) (one_mul 1) hx]
  · obtain ⟨k, t, ht, z, rfl⟩ := exists_map_sign_mul_eq
      (Φ := fun k => (W'.toEnd (.inl k)).toEnd) (x := x) <| by
        by_contra hxe
        linarith [hX.isEndTime_left.eq_neg_one x hxe, hy.1]
    rw [hX.isEndTime_left.apply_map_sign_mul k ht, mem_Ioo, lateTime_pos_iff] at hy
    exact hX.isEndTime_left.gradientSq_map k (p := (_, z)) (by
      rw [MetricFrame.End.sign_mul]
      linarith [hy.1])
  · filter_upwards [X.left.open_source.mem_nhds hx] with z hz
    rw [Function.comp_apply, h1.apply_eq z (h1.source_eq.subset hz), one_mul, sub_eq_add_neg]

include hX in
/-- The metric for which the neck is longer makes the lines of the time longer. -/
theorem longer_eq (y : M) : (X.longer S a).toFun y =
    1 + ((S.left a).slowness (X.time y + r) - 1) • Matrix.single 0 0 1 := by
  by_cases hy : X.time y + r ∈ Ioo S.lower S.upper
  · rw [longer, MetricFrame.IsNeckTime.slowed_toFun,
      hX.gradientSq_time ⟨S.nonneg.trans_lt hy.1, hy.2.trans_le S.le⟩]
  · rw [X.longer_eq_one S ha hy, S.slowness_eq_one ha hy, sub_self, zero_smul, add_zero]

/-- **A neck which becomes longer twice.** -/
theorem longer_add {b : ℝ} (hb : 0 ≤ b) (y : M) :
    ((hX.lengthened S ha).longer (S.lengthened ha) b).toFun y * (X.longer S a).toFun y =
      (X.longer S (a + b)).toFun y := by
  rw [(hX.joinsEnds_lengthened S ha).longer_eq _ hb, hX.longer_eq S ha,
    hX.longer_eq S (add_nonneg ha hb)]
  have h1 : (hX.lengthened S ha).time y + (r + a / 2) = S.flow a (X.time y + r) :=
    sub_add_cancel _ _
  have h2 := S.slowness_add a b (X.time y + r)
  rw [h1, h2]
  have h3 : (Matrix.single 0 0 1 * Matrix.single 0 0 1 : Matrix (Fin 4) (Fin 4) ℝ) =
      Matrix.single 0 0 1 := by simp
  generalize (S.left a).slowness (X.time y + r) = p
  show (1 + ((S.left b).slowness _ - 1) • _) * _ = _
  generalize (S.left b).slowness (S.flow a (X.time y + r)) = q
  rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul, h3]
  module

/-- **The left half of a neck which becomes longer twice.** -/
theorem lengthened_add_left {b : ℝ} (hb : 0 ≤ b) (x : L) :
    (hX.lengthened S (add_nonneg ha hb)).left x = (hX.lengthened S ha).left
      (moveEnds (fun k => (W'.toEnd (.inl k)).toEnd) (S.left b).symm x) := by
  refine congrArg X.left (moveEnds_moveEnds W'.disjoint_inl (fun t => ?_) x).symm
  show S.flow (-a) (S.flow (-b) t) = S.flow (-(a + b)) t
  rw [neg_add, S.flow_add]

variable {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} (hW : X.HasOuterEnds W' W'' W)
include hX hW

/-- On the other ends the metric does not change. -/
theorem longer_eq_one_of_time_pos (y : M) (hy : 0 < W.time y) : (X.longer S a).toFun y = 1 := by
  refine X.longer_eq_one S ha fun h => ?_
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hy
  have hp' := ((W.endAt k).mem_source_map p).1 hp
  rcases k with k | k
  · have h1 := hX.isEndTime_left.eq_neg_one _ (W'.map_inr_notMem k hp')
    have h2 := X.isNeckHalf_left.apply_eq _ (show s _ < 2 * r by rw [h1]; linarith [X.pos])
    rw [← hW.apply_left k p hp', h1] at h2
    linarith [h.1, S.nonneg, show X.time ((W.endAt (.inl k)).map p) = -1 - r from h2,
      show S.lower < X.time ((W.endAt (.inl k)).map p) + r from h.1]
  · have h1 := hX.isEndTime_right.eq_neg_one _ (W''.map_inr_notMem k hp')
    have h2 := X.isNeckHalf_right.apply_eq _ (show s' _ < 2 * r by rw [h1]; linarith [X.pos])
    rw [← hW.apply_right k p hp', h1] at h2
    linarith [S.le, show -X.time ((W.endAt (.inr k)).map p) = -1 - r from h2,
      show X.time ((W.endAt (.inr k)).map p) + r < S.upper from h.2]

/-- **The other ends** of the longer neck. -/
theorem hasOuterEnds_lengthened : (hX.lengthened S ha).HasOuterEnds W' W''
    (W.stretch le_rfl (hX.longer_eq_one_of_time_pos S ha hW)) where
  apply_left k p hp := by
    have h1 : (p.1 + ε k * 0, p.2) = p := Prod.ext (by simp) rfl
    refine ((congrArg (W.endAt (.inl k)).map h1).trans (hW.apply_left k p hp)).trans
      (congrArg X.left ?_)
    exact (moveEnds_of_notMem (W'.map_inr_notMem k hp)).symm
  apply_right k p hp := by
    have h1 : (p.1 + ε' k * 0, p.2) = p := Prod.ext (by simp) rfl
    refine ((congrArg (W.endAt (.inr k)).map h1).trans (hW.apply_right k p hp)).trans
      (congrArg X.right ?_)
    exact (moveEnds_of_notMem (W''.map_inr_notMem k hp)).symm

end JoinsEnds

end LongNeck

end FurtherProofs.InstantonKnot
