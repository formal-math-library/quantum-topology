/-
Metrics on three pieces for which one of the necks is longer.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.FourthNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Lengthened
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.StretchedHalf

/-!
# Longer necks between three pieces

Three pieces are joined in two necks.  If the second neck becomes longer, then the metric changes on
the last two pieces only, away from the first neck.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsRow.longer_left`,
  `FurtherProofs.InstantonKnot.LongNeck.IsRow.longer_right`: the metric on the halves of the first
  neck.
* `FurtherProofs.InstantonKnot.LongNeck.IsRow.isStretchedRight`: **the first neck stays**.
* `FurtherProofs.InstantonKnot.LongNeck.IsRow.joinsEnds`,
  `FurtherProofs.InstantonKnot.LongNeck.IsRow.hasOuterEnds`: its ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {M₁₂ : Type*} [TopologicalSpace M₁₂] [ChartedSpace H M₁₂] [IsManifold I ∞ M₁₂]
  {M₂₃ : Type*} [TopologicalSpace M₂₃] [ChartedSpace H M₂₃] [IsManifold I ∞ M₂₃]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I ∞ M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I ∞ M₂]
  {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace H M₃] [IsManifold I ∞ M₃]
  {T : MetricFrame I M 4} {T₁₂ : MetricFrame I M₁₂ 4} {T₂₃ : MetricFrame I M₂₃ 4}
  {T₁ : MetricFrame I M₁ 4} {T₂ : MetricFrame I M₂ 4} {T₃ : MetricFrame I M₃ 4}
  {F : QuaternionBundle T} {F₁₂ : QuaternionBundle T₁₂} {F₂₃ : QuaternionBundle T₂₃}
  {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂} {F₃ : QuaternionBundle T₃}
  {u : M₁₂ → ℝ} {v : M₂₃ → ℝ} {s₁ : M₁ → ℝ} {s₂ t₂ : M₂ → ℝ} {s₃ : M₃ → ℝ} {a b c : ℝ}
  {A : LongNeck T₁₂ u T₃ s₃ T b} {B : LongNeck T₁ s₁ T₂ s₂ T₁₂ a}
  {C : LongNeck T₁ s₁ T₂₃ v T a} {D : LongNeck T₂ t₂ T₃ s₃ T₂₃ b} (h : IsRow A B C D) (S : Slab b)
include h

/-- On the first piece the metric does not change. -/
theorem IsRow.longer_left (hc : 0 ≤ c) {x : M₁} (hx : x ∈ C.left.source) :
    (A.longer S c).toFun (C.left x) = 1 := by
  have hx' : x ∈ B.left.source := by
    rwa [B.isNeckHalf_left.source_eq, ← C.isNeckHalf_left.source_eq]
  obtain ⟨h1, h2⟩ := h.left_left x hx'
  refine A.longer_eq_one S hc fun h3 => ?_
  have h4 := A.isNeckHalf_left.apply_eq (B.left x) (by linarith [A.pos])
  rw [h2] at h4
  linarith [h3.1, S.nonneg]

/-- On the last two pieces their neck becomes longer. -/
theorem IsRow.longer_right (c : ℝ) {x : M₂₃} (hx : x ∈ C.right.source) :
    (A.longer S c).toFun (C.right x) = (D.longer S c).toFun x := by
  have h1 := h.isThreePieces.time_right
  rw [longer, longer, MetricFrame.IsNeckTime.slowed_toFun, MetricFrame.IsNeckTime.slowed_toFun,
    h1 x hx, C.isNeckHalf_right.toIsIdentification.gradientSq_eq A.isNeckTime.contMDiff
      D.isNeckTime.contMDiff (δ := 1) (c := 0) (one_mul 1) hx]
  filter_upwards [C.right.open_source.mem_nhds hx] with y hy
  rw [one_mul, add_zero, ← h1 y hy]
  rfl

variable {η η' κ κ' : Type*} {K : η → SliceDatum J} {K' : η' → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}
  {W₁₂ : F₁₂.Ends (Sum.elim K' N) (Sum.elim (fun _ => 1) ε)}
  {W₂₃ : F₂₃.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W₁ : F₁.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W₂ : F₂.Ends (Sum.elim K' K) (Sum.elim (fun _ => 1) fun _ => -1)}
  {W₃ : F₃.Ends (Sum.elim K' N') (Sum.elim (fun _ => -1) ε')}
  (hs : IsEndTime (fun k => (W₂.toEnd (.inr k)).toEnd) s₂) (hc : 0 ≤ c)

include hs hc in
/-- **The first neck stays** if the second one becomes longer. -/
theorem IsRow.isStretchedRight (ht : IsEndTime (fun k => (W₂.toEnd (.inl k)).toEnd) t₂) :
    C.IsStretchedRight (A.longer S c) (D.longer S c) where
  left x hx := h.longer_left S hc hx
  right x hx := h.longer_right S c hx
  eventually_eq x hx := by
    have h1 (y : M₂₃) (hy : D.time y + b ∈ Ioo S.lower S.upper) : v y = -1 := by
      have hy' : y ∈ D.left.target :=
        D.isNeckHalf_left.target_eq.superset (show D.time y < b by linarith [hy.2, S.le])
      obtain ⟨z, hz, rfl⟩ : ∃ z ∈ D.left.source, D.left z = y :=
        ⟨_, D.left.map_target hy', D.left.right_inv hy'⟩
      rw [D.isNeckHalf_left.apply_eq z (D.isNeckHalf_left.source_eq.subset hz),
        sub_add_cancel] at hy
      obtain ⟨j, hj⟩ := mem_iUnion.1 (by_contra fun h => by
        linarith [ht.eq_neg_one z h, hy.1, S.nonneg])
      rw [h.time_right z hz]
      refine hs.eq_neg_one z fun h => ?_
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (W₂.isEndSystem.disjoint (i := .inl j) (j := .inr k) (by simp)) hj hk
    have h2 : D.time x + b ∈ Ioo S.lower S.upper :=
      by_contra fun h => hx (D.longer_eq_one S hc h)
    filter_upwards [(D.isNeckTime.contMDiff.continuous.add continuous_const).continuousAt.eventually
      (isOpen_Ioo.mem_nhds h2)] with y hy
    rw [h1 y hy, h1 x h2]

variable (hA : A.JoinsEnds F W₁₂ W₃) (hA' : A.HasOuterEnds W₁₂ W₃ W)
  (hD : D.JoinsEnds F₂₃ W₂ W₃) (hD' : D.HasOuterEnds W₂ W₃ W₂₃)

/-- **The ends are joined** in the first neck, while the second one is longer. -/
theorem IsRow.joinsEnds (hC : C.JoinsEnds F W₁ W₂₃) :
    (h.isStretchedRight S hs hc hD.isEndTime_left).neck.JoinsEnds (F.stretch (A.longer S c)) W₁
      (W₂₃.stretch le_rfl (hD.longer_eq_one_of_time_pos S hc hD')) :=
  hC.stretchRight _ _

/-- **The other ends** of the first neck, while the second one is longer. -/
theorem IsRow.hasOuterEnds (hC' : C.HasOuterEnds W₁ W₂₃ W) :
    (h.isStretchedRight S hs hc hD.isEndTime_left).neck.HasOuterEnds W₁
      (W₂₃.stretch le_rfl (hD.longer_eq_one_of_time_pos S hc hD'))
        (W.stretch le_rfl (hA.longer_eq_one_of_time_pos S hc hA')) :=
  hC'.stretchRight _ _ _

include hD' in
/-- If the second neck is longer, then the first one becomes longer by the same metric. -/
theorem IsRow.longer_neck (hC : C.JoinsEnds F W₁ W₂₃) (S' : Slab a) {d : ℝ} (hd : 0 ≤ d) (y : M) :
    ((h.isStretchedRight S hs hc hD.isEndTime_left).neck.longer S' d).toFun y =
      (C.longer S' d).toFun y := by
  rw [(h.joinsEnds S hs hc hD hD' hC).longer_eq S' hd, hC.longer_eq S' hd]
  rfl

end FurtherProofs.InstantonKnot.LongNeck
