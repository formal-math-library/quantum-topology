/-
Necks of every length on one orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Neck
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.MovedEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Ends

/-!
# Longer necks of orbifolds

An orbifold with a neck of length `2 r` is given.  Its metric is changed in a part of the neck, and
the neck becomes longer by `a`.  The halves of the longer neck are the same orbifolds as before, and
their ends are joined in it.

## Main definitions

* `FurtherProofs.Orbifold.LongNeck.longer X S a`: the metric for which the neck `X` is longer
  by `a`.
* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.lengthened`: the longer neck.

## Main results

* `FurtherProofs.Orbifold.LongNeck.isSmoothFamily_longer`: the metrics depend smoothly on the
  length of the neck.
* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.joinsEnds_lengthened`: the ends are joined in
  the longer neck.
* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.longer_add`: a neck which becomes longer twice.
* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.hasOuterEnds_lengthened`: the other ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.InstantonKnot (Slab TimeChange)
open FurtherProofs.PropertyP (lateTime_pos_iff)

noncomputable section

namespace FurtherProofs.Orbifold

namespace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {η κ : Type*}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {δ : η → ℝ} {ε : κ → ℝ}
  (W : F.Ends (Sum.elim K N) (Sum.elim δ ε))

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L] {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R]
  {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ}
  {s' : R → ℝ} {r : ℝ}

/-- The time on a part of the orbifold, up to the sign, has a gradient of length at most one. -/
private theorem MetricFrame.IsIdentification.sum_sq_le {j : OpenPartialHomeomorph L M}
    (h : T'.IsIdentification T j) (hs : T'.IsNeckTime s) {τ : M → ℝ} (hτ : IsSmoothFunction I τ)
    {δ c : ℝ} (hδ : δ * δ = 1) (hj : ∀ x ∈ j.source, τ (j x) = δ * s x + c) {y : M}
    (hy : y ∈ j.target) : ∑ i, T.frameDeriv i τ y ^ 2 ≤ 1 := by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨_, j.map_target hy, j.right_inv hy⟩
  refine (Finset.sum_congr rfl fun i _ => ?_).trans_le (hs.sum_sq_frameDeriv_le x)
  have h1 := congrFun (congrFun (h.gradientSq_eq hτ hs.contMDiff hδ hx
    (eventually_of_mem (j.open_source.mem_nhds hx) hj)) i) i
  rwa [MetricFrame.gradientSq, Matrix.vecMulVec_apply, MetricFrame.gradientSq,
    Matrix.vecMulVec_apply, ← pow_two, ← pow_two] at h1

namespace LongNeck

variable (X : LongNeck T' s T'' s' T r) (S : Slab r)

section Half

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {K : Type*} {Φ : K → T'.End J}
  {X} (hΦ : Pairwise (Function.onFun Disjoint fun k => (Φ k).map.target)) (hs : IsEndTime Φ s)
  (κ : TimeChange)

/-- One half of a longer neck. -/
def longerHalf : OpenPartialHomeomorph L M :=
  (hs.moved hΦ κ).toOpenPartialHomeomorph.symm.trans X.left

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

variable {κ} in
/-- **Products on the joined ends** are mapped to the same places as by the given half. -/
theorem longerHalf_mem {C : Set M} {C' : Set L}
    (hC' : ∀ k t t' y, 0 < (Φ k).sign * t → 0 < (Φ k).sign * t' → (Φ k).map (t, y) ∈ C' →
      (Φ k).map (t', y) ∈ C')
    (hl : ∀ x ∈ C', s x < 2 * r → X.left x ∈ C) {x : L} (hx : x ∈ C') (h : s x < κ.toFun (2 * r)) :
    X.longerHalf hΦ hs κ x ∈ C := by
  refine hl _ ?_ ?_
  · show moveEnds Φ κ.symm x ∈ C'
    by_cases hxe : x ∈ ⋃ k, (Φ k).map.target
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hxe
      obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (Φ k).map.source, (Φ k).map p = x :=
        ⟨_, (Φ k).map.map_target hk, (Φ k).map.right_inv hk⟩
      rw [moveEnds_map hΦ κ.symm k hp]
      exact hC' k p.1 _ p.2 (((Φ k).mem_source_map p).1 hp)
        (((Φ k).mem_source_map _).1 (changeTime_mem_source κ.symm _ hp)) hx
    · rwa [moveEnds_of_notMem hxe]
  · show s (moveEnds Φ κ.symm x) < 2 * r
    rw [apply_moveEnds hΦ κ.symm hs, ← κ.strictMono.lt_iff_lt]
    exact (κ.right_inv _).trans_lt h

theorem target_longerHalf : (X.longerHalf hΦ hs κ).target = X.left.target := by
  rw [longerHalf, OpenPartialHomeomorph.trans_target]
  exact inter_eq_left.2 fun _ _ => mem_univ _

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [I.Boundaryless] [I₁.Boundaryless] [J.Boundaryless] {F : MetricBundle T V}
  {F' : MetricBundle T' V} {B : ∀ k, MetricBundle (Φ k).frame V} {G : T.Stretch}
  (hG : ∀ x ∈ X.left.source, G.toFun (X.left x) =
    (hs.slowed κ.contDiff_slowness κ.slowness_pos).toFun x)

include hG in
theorem isIdentification_longerHalf (hF : F'.IsIdentification F X.left)
    (hB : ∀ k, (B k).cylinder.IsIdentification F' (Φ k).map) :
    F'.IsIdentification (F.stretch G) (X.longerHalf hΦ hs κ) :=
  (hs.isIdentification_moved hΦ κ hB).symm.trans (hF.stretch hG)

include hG in
/-- **One half of a longer neck.** -/
private theorem isNeckHalf_longerHalf (hF : F'.IsIdentification F X.left)
    (hB : ∀ k, (B k).cylinder.IsIdentification F' (Φ k).map) {τ : M → ℝ} {ℓ : ℝ}
    (hℓ : κ.toFun (2 * r) = 2 * ℓ) (hτ : ∀ y, τ y = κ.toFun (X.time y + r) - ℓ) :
    T'.IsNeckHalf (T.stretch G) (X.longerHalf hΦ hs κ) s τ ℓ where
  toIsIdentification := (isIdentification_longerHalf hΦ hs κ hG hF hB).toIsIdentification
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

variable [I.Boundaryless]

/-- **The metric for which the neck is longer by `a`.**  It is changed in the slab `S`. -/
def longer (a : ℝ) : T.Stretch :=
  X.isNeckTime.slowed (p := fun t => (S.left a).slowness (t + r))
    ((S.left a).contDiff_slowness.comp (contDiff_id.add contDiff_const))
      fun _ => (S.left a).slowness_pos _

variable (a : ℝ)

/-- The metric on the left half. -/
theorem longer_left [I₁.Boundaryless] {x : L} (hx : x ∈ X.left.source) :
    (X.longer S a).toFun (X.left x) = (X.isNeckTime_left.slowed (S.left a).contDiff_slowness
      (S.left a).slowness_pos).toFun x := by
  have h := X.isNeckHalf_left
  rw [longer, MetricFrame.IsNeckTime.slowed_toFun, MetricFrame.IsNeckTime.slowed_toFun,
    h.apply_eq x (h.source_eq.subset hx), sub_add_cancel,
    h.toIsIdentification.gradientSq_eq X.isNeckTime.contMDiff X.isNeckTime_left.contMDiff
      (δ := 1) (c := -r) (one_mul 1) hx]
  filter_upwards [X.left.open_source.mem_nhds hx] with y hy
  rw [Function.comp_apply, h.apply_eq y (h.source_eq.subset hy), one_mul, sub_eq_add_neg]

/-- The metric on the right half. -/
theorem longer_right [I₂.Boundaryless] {a : ℝ} (ha : 0 ≤ a) {x : R} (hx : x ∈ X.right.source) :
    (X.longer S a).toFun (X.right x) = (X.isNeckTime_right.slowed (S.right ha).contDiff_slowness
      (S.right ha).slowness_pos).toFun x := by
  have h := X.isNeckHalf_right
  have h1 (y : R) (hy : y ∈ X.right.source) : X.time (X.right y) = r - s' y := by
    linarith [h.apply_eq y (h.source_eq.subset hy)]
  have h2 : (S.right ha).slowness (s' x) = (S.left a).slowness (2 * r - s' x) := by
    have h3 := (((S.left a).hasDerivAt (2 * r - s' x)).comp (s' x)
      ((hasDerivAt_id (s' x)).const_sub (2 * r))).const_sub (2 * r + a)
    refine congrArg (·⁻¹) (h3.deriv.trans ?_)
    ring
  rw [longer, MetricFrame.IsNeckTime.slowed_toFun, MetricFrame.IsNeckTime.slowed_toFun, h2,
    h1 x hx, h.toIsIdentification.gradientSq_eq X.isNeckTime.contMDiff
      X.isNeckTime_right.contMDiff (δ := -1) (c := r) (by norm_num) hx,
    show r - s' x + r = 2 * r - s' x by ring]
  filter_upwards [X.right.open_source.mem_nhds hx] with y hy
  rw [Function.comp_apply, h1 y hy]
  ring

/-- Off the slab the metric does not change. -/
theorem longer_eq_one {a : ℝ} (ha : 0 ≤ a) {y : M} (hy : X.time y + r ∉ Ioo S.lower S.upper) :
    (X.longer S a).toFun y = 1 :=
  MetricFrame.IsNeckTime.slowed_eq_one _ _ _ (S.slowness_eq_one ha hy)

/-- **The metrics depend smoothly on the length** of the neck. -/
theorem isSmoothFamily_longer : MetricFrame.IsSmoothFamily (X.longer S) := by
  refine X.isNeckTime.isSmoothFamily_slowed (p := fun a t => (S.left a).slowness (t + r)) ?_
    (fun a => (S.left a).contDiff_slowness.comp (contDiff_id.add contDiff_const)) fun a t =>
      (S.left a).slowness_pos _
  refine ContDiff.inv ?_ fun q => ((S.left q.1).deriv_pos _).ne'
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => fderiv ℝ (S.flow q.1) (q.2 + r) :=
    ContDiff.fderiv (f := fun q t => S.flow q.1 t) (S.contDiff_flow.comp
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) (contDiff_snd.add contDiff_const)
        (by simp)
  exact h1.clm_apply contDiff_const

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {X} {a} (hX : X.JoinsEnds F W' W'')
  (ha : 0 ≤ a)

namespace JoinsEnds

variable {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} (hW : X.HasOuterEnds W' W'' W)
include ha

include hX hW in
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

omit ha [I.Boundaryless] in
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

variable [J.Boundaryless]

/-- The left half of the longer neck. -/
private theorem isNeckHalf_left [I₁.Boundaryless] : T'.IsNeckHalf (T.stretch (X.longer S a))
    (X.longerHalf W'.disjoint_inl hX.isEndTime_left (S.left a)) s
      (fun y => S.flow a (X.time y + r) - (r + a / 2)) (r + a / 2) :=
  isNeckHalf_longerHalf _ _ _ (fun _ => X.longer_left S a) hX.isIdentification_left
    (fun k => (W'.toEnd (.inl k)).isIdentification) (by
      rw [Slab.left_toFun, S.flow_of_ge ha S.le]
      ring) fun y => rfl

/-- The right half of the longer neck. -/
private theorem isNeckHalf_right [I₂.Boundaryless] : T''.IsNeckHalf (T.stretch (X.longer S a))
    (X.swap.longerHalf W''.disjoint_inl hX.isEndTime_right (S.right ha)) s'
      (fun y => -(S.flow a (X.time y + r) - (r + a / 2))) (r + a / 2) :=
  isNeckHalf_longerHalf _ _ _ (fun _ => X.longer_right S ha) hX.isIdentification_right
    (fun k => (W''.toEnd (.inl k)).isIdentification) (by
      rw [Slab.right_toFun, sub_self, S.flow_of_le S.nonneg]
      ring) fun y => by
        rw [Slab.right_toFun, swap_time, show 2 * r - (-X.time y + r) = X.time y + r by ring]
        ring

variable [I₁.Boundaryless] [I₂.Boundaryless]

include hX in
/-- The time on the longer neck. -/
private theorem isNeckTime : (T.stretch (X.longer S a)).IsNeckTime fun y =>
    S.flow a (X.time y + r) - (r + a / 2) := by
  have h0 : IsSmoothFunction I fun y => S.flow a (X.time y + r) - (r + a / 2) :=
    ((S.left a).contDiff_toFun.contMDiff.comp (X.isNeckTime.contMDiff.add contMDiff_const)).sub
      contMDiff_const
  have h1 := hX.isNeckHalf_left S ha
  have h2 := hX.isNeckHalf_right S ha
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

/-- **The longer neck.** -/
def lengthened : LongNeck T' s T'' s' (T.stretch (X.longer S a)) (r + a / 2) where
  left := X.longerHalf W'.disjoint_inl hX.isEndTime_left (S.left a)
  right := X.swap.longerHalf W''.disjoint_inl hX.isEndTime_right (S.right ha)
  time y := S.flow a (X.time y + r) - (r + a / 2)
  pos := by linarith [X.pos]
  isNeckTime := hX.isNeckTime S ha
  isNeckTime_left := X.isNeckTime_left
  isNeckTime_right := X.isNeckTime_right
  isNeckHalf_left := hX.isNeckHalf_left S ha
  isNeckHalf_right := hX.isNeckHalf_right S ha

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
    have h0 : S.flow (-a) (t - 3) < 2 * r := by
      rw [← (S.left a).strictMono.lt_iff_lt]
      simp only [Slab.left_toFun]
      rw [S.flow_flow_neg, S.flow_of_ge ha S.le]
      linarith [ht.2]
    have h1 : 0 < S.flow (-a) (t - 3) :=
      (S.left a).symm.lt_toFun (c := 0) (t := t - 3) le_rfl (by linarith [ht.1])
    have h2 := moveEnds_map W'.disjoint_inl (S.left a).symm k (p := (t, y))
      (((W'.endAt (.inl k)).mem_source_map _).2 (by
        show 0 < 1 * t
        linarith [ht.1]))
    have h3 := moveEnds_map W''.disjoint_inl (S.right ha).symm k
      (p := (t - (2 * (r + a / 2) + 6), y)) (((W''.endAt (.inl k)).mem_source_map _).2 (by
        show 0 < -1 * (t - (2 * (r + a / 2) + 6))
        linarith [ht.2]))
    refine (congrArg X.left (h2.trans (congrArg _ ?_))).trans ((hX.apply_neck k
      (S.flow (-a) (t - 3) + 3) y ⟨by linarith, by linarith⟩).trans
        (congrArg X.right (h3.trans (congrArg _ ?_))).symm)
    · refine Prod.ext ?_ rfl
      show 1 * (S.flow (-a) (1 * t - 3) + 3) = _
      rw [one_mul, one_mul]
    · refine Prod.ext ?_ rfl
      show -1 * (2 * r - S.flow (-a) (2 * r + a - (-1 * (t - (2 * (r + a / 2) + 6)) - 3)) + 3) = _
      rw [show 2 * r + a - (-1 * (t - (2 * (r + a / 2) + 6)) - 3) = t - 3 by ring]
      ring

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

include hX hW in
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

end FurtherProofs.Orbifold
