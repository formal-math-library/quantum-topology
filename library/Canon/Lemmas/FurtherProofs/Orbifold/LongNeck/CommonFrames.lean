/-
Two nested necks of an orbifold in common frames.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.GluedSlicewise
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.NestedNecks
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Restretch
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FrameSystems

/-!
# Common frames for two necks of an orbifold

Three pieces of an orbifold are joined in two necks, and each neck needs its own metric.  These
metrics are changed in different places.  In the frames of their product all necks fit together.

## Main results

* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.exists_reframe`: a neck in other frames.
* `FurtherProofs.Orbifold.LongNeck.AreNested.exists_isRow`: **common frames**.
-/

open scoped Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {L : Type*} [TopologicalSpace L] [OrbifoldSpace I L]
  {R : Type*} [TopologicalSpace R] [OrbifoldSpace I R]

namespace LongNeck

variable {T T₀ : MetricFrame I M 4} {T' T₀' : MetricFrame I L 4} {T'' T₀'' : MetricFrame I R 4}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {X : LongNeck T₀' s T₀'' s' T₀ r}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {F₀ : QuaternionBundle T₀} {F₀' : QuaternionBundle T₀'} {F₀'' : QuaternionBundle T₀''}

omit [I.Boundaryless] in
private theorem sum_sq_eq (T : MetricFrame I M 4) (σ : M → ℝ) (x : M) :
    ∑ i, T.frameDeriv i σ x ^ 2 = (T.gradientSq σ x).trace := by
  simp [MetricFrame.gradientSq, Matrix.trace, Matrix.vecMulVec_apply, sq]

omit [I.Boundaryless] in
/-- A neck in other frames. -/
private theorem exists_reframe (X : LongNeck T₀' s T₀'' s' T₀ r) (hl : T'.IsIdentification T X.left)
    (hr : T''.IsIdentification T X.right) (hs : T'.IsNeckTime s) (hs' : T''.IsNeckTime s') :
    ∃ Y : LongNeck T' s T'' s' T r, Y.left = X.left ∧ Y.right = X.right := by
  refine ⟨⟨X.left, X.right, X.time, X.pos, ⟨X.isNeckTime.contMDiff, fun y => ?_⟩, hs, hs',
    ⟨hl, X.isNeckHalf_left.source_eq, X.isNeckHalf_left.target_eq, X.isNeckHalf_left.apply_eq⟩,
    ⟨hr, X.isNeckHalf_right.source_eq, X.isNeckHalf_right.target_eq, X.isNeckHalf_right.apply_eq⟩⟩,
    rfl, rfl⟩
  rw [sum_sq_eq]
  obtain ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ := X.exists_eq y
  · rw [hl.gradientSq_eq X.isNeckTime.contMDiff hs.contMDiff (δ := 1) (c := -r) (one_mul 1) hx ?_,
      ← sum_sq_eq]
    · exact hs.sum_sq_frameDeriv_le x
    filter_upwards [X.left.open_source.mem_nhds hx] with z hz
    have h1 := X.isNeckHalf_left.apply_eq z (X.isNeckHalf_left.source_eq.subset hz)
    show X.time (X.left z) = _
    linarith
  · rw [hr.gradientSq_eq X.isNeckTime.contMDiff hs'.contMDiff (δ := -1) (c := r) (by norm_num) hx
      ?_, ← sum_sq_eq]
    · exact hs'.sum_sq_frameDeriv_le x
    filter_upwards [X.right.open_source.mem_nhds hx] with z hz
    have h1 := X.isNeckHalf_right.apply_eq z (X.isNeckHalf_right.source_eq.subset hz)
    show X.time (X.right z) = _
    linarith

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}
  {W₀' : F₀'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W₀'' : F₀''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W₀ : F₀.Ends (Sum.elim N N') (Sum.elim ε ε')}

omit [I.Boundaryless] in
/-- The time on ends which are the same maps. -/
private theorem isEndTime_reframe {κ η : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {f : η → κ}
    {W' : F'.Ends N ε} {W₀' : F₀'.Ends N ε}
    (h : IsEndTime (fun k => (W₀'.toEnd (f k)).toEnd) s) (hs : T'.IsNeckTime s)
    (hW : ∀ k p, (W'.endAt k).map p = (W₀'.endAt k).map p) :
    IsEndTime (fun k => (W'.toEnd (f k)).toEnd) s := by
  refine ⟨hs, fun k p hp => ?_, fun x hx => h.eq_neg_one x fun h1 => hx ?_⟩
  · exact (congrArg s (hW _ p)).trans (h.apply_map k p (((W₀'.endAt (f k)).mem_source_map p).2
      (((W'.endAt (f k)).mem_source_map p).1 hp)))
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h1
    have h2 := (W₀'.endAt (f k)).map.map_target hk
    have h3 := (W'.endAt (f k)).map.map_source (((W'.endAt (f k)).mem_source_map _).2
      (((W₀'.endAt (f k)).mem_source_map _).1 h2))
    rw [hW, (W₀'.endAt (f k)).map.right_inv hk] at h3
    exact mem_iUnion.2 ⟨k, h3⟩

omit [I.Boundaryless] in
/-- **A neck with ends in other frames.** -/
theorem JoinsEnds.exists_reframe (hX : X.JoinsEnds F₀ W₀' W₀'') (hXW : X.HasOuterEnds W₀' W₀'' W₀)
    (hl : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hr : F''.toMetricBundle.IsIdentification F.toMetricBundle X.right) (hs : T'.IsNeckTime s)
    (hs' : T''.IsNeckTime s') (hW' : ∀ k p, (W'.endAt k).map p = (W₀'.endAt k).map p)
    (hW'' : ∀ k p, (W''.endAt k).map p = (W₀''.endAt k).map p)
    (hW : ∀ k p, (W.endAt k).map p = (W₀.endAt k).map p) :
    ∃ Y : LongNeck T' s T'' s' T r, (Y.left = X.left ∧ Y.right = X.right) ∧
      Y.JoinsEnds F W' W'' ∧ Y.HasOuterEnds W' W'' W := by
  obtain ⟨Y, h1, h2⟩ := X.exists_reframe hl.toIsIdentification hr.toIsIdentification hs hs'
  refine ⟨Y, ⟨h1, h2⟩, ⟨h1 ▸ hl, h2 ▸ hr, isEndTime_reframe hX.isEndTime_left hs hW',
    isEndTime_reframe hX.isEndTime_right hs' hW'', fun k t y ht => ?_⟩, fun k p hp => ?_,
    fun k p hp => ?_⟩
  · exact (congrArg Y.left (hW' _ _)).trans (h1 ▸ (hX.apply_neck k t y ht).trans
      (h2 ▸ congrArg Y.right (hW'' _ _).symm))
  · exact (hW (.inl k) p).trans ((hXW.apply_left k p hp).trans
      (h1 ▸ congrArg Y.left (hW' (.inr k) p).symm))
  · exact (hW (.inr k) p).trans ((hXW.apply_right k p hp).trans
      (h2 ▸ congrArg Y.right (hW'' (.inr k) p).symm))

/-- The time on some ends, for a metric which is one on all of them. -/
private theorem isNeckTime_stretch {κ η : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {f : η → κ}
    {W' : F'.Ends N ε} (h : IsEndTime (fun k => (W'.toEnd (f k)).toEnd) s) {G' : T'.Stretch}
    (hG' : ∀ x, 0 < W'.time x → G'.toFun x = 1) : (T'.stretch G').IsNeckTime s where
  contMDiff := h.contMDiff
  sum_sq_frameDeriv_le x := by
    by_cases hx : G'.toFun x = 1
    · refine (Finset.sum_congr rfl fun i _ => ?_).trans_le (h.sum_sq_frameDeriv_le x)
      rw [frameDeriv_stretch, hx]
      simp [Matrix.one_apply]
    · refine (Finset.sum_eq_zero fun i _ => ?_).trans_le zero_le_one
      have h1 : s =ᶠ[𝓝 x] fun _ => -1 := by
        filter_upwards [G'.isClosed_eq_one.isOpen_compl.mem_nhds hx] with y hy
        refine h.eq_neg_one y fun h2 => hy (hG' y ?_)
        obtain ⟨k, hk⟩ := mem_iUnion.1 h2
        exact W'.isEndSystem.iUnion_target.subset (mem_iUnion.2 ⟨f k, hk⟩)
      rw [(T'.stretch G').frameDeriv_congr i h1, (T'.stretch G').frameDeriv_fun_const]
      exact zero_pow two_ne_zero

/-- The ends in other frames are the same maps. -/
private theorem map_inFrames {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W' : F'.Ends N ε}
    {G' : T'.Stretch} (hG' : ∀ x, 0 < W'.time x → G'.toFun x = 1) (k : κ) (p : ℝ × (N k).Slice) :
    ((W'.inFrames hG').endAt k).map p = (W'.endAt k).map p :=
  (W'.stretch_map le_rfl hG' k p).trans (by rw [mul_zero, add_zero])

section Nested

variable {M₁₂ : Type*} [TopologicalSpace M₁₂] [OrbifoldSpace I M₁₂] {M₂₃ : Type*}
  [TopologicalSpace M₂₃] [OrbifoldSpace I M₂₃] {M₁ : Type*} [TopologicalSpace M₁]
  [OrbifoldSpace I M₁] {M₂ : Type*} [TopologicalSpace M₂] [OrbifoldSpace I M₂] {M₃ : Type*}
  [TopologicalSpace M₃] [OrbifoldSpace I M₃] {T₁₂ : MetricFrame I M₁₂ 4} {T₂₃ : MetricFrame I M₂₃ 4}
  {T₁ : MetricFrame I M₁ 4} {T₂ : MetricFrame I M₂ 4} {T₃ : MetricFrame I M₃ 4}
  {F₁₂ : QuaternionBundle T₁₂} {F₂₃ : QuaternionBundle T₂₃} {F₁ : QuaternionBundle T₁}
  {F₃ : QuaternionBundle T₃} {G₁ G₂ : T.Stretch} {H₁ : T₁₂.Stretch} {H₂ : T₂₃.Stretch} {u : M₁₂ → ℝ}
  {v : M₂₃ → ℝ} {s₁ : M₁ → ℝ} {s₂ t₂ : M₂ → ℝ} {s₃ : M₃ → ℝ} {a b : ℝ}
  {A : LongNeck T₁₂ u T₃ s₃ (T.stretch G₂) b} {B : LongNeck T₁ s₁ T₂ s₂ (T₁₂.stretch H₁) a}
  {C : LongNeck T₁ s₁ T₂₃ v (T.stretch G₁) a} {D : LongNeck T₂ t₂ T₃ s₃ (T₂₃.stretch H₂) b}
  {η' : Type*} {K' : η' → SliceDatum J}
  {W₁₂ : F₁₂.Ends (Sum.elim K' N) (Sum.elim (fun _ => 1) ε)}
  {W₂₃ : F₂₃.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W₁ : F₁.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W₃ : F₃.Ends (Sum.elim K' N') (Sum.elim (fun _ => -1) ε')}
  {hG₁ : ∀ x, 0 < W.time x → G₁.toFun x = 1} {hG₂ : ∀ x, 0 < W.time x → G₂.toFun x = 1}

/-- **Common frames.**  Two necks in a row between three pieces, each of which needs its own metric,
are also necks for the product of both metrics. -/
theorem AreNested.exists_isRow (h : AreNested A B C D) (hA : A.JoinsEnds (F.stretch G₂) W₁₂ W₃)
    (hA' : A.HasOuterEnds W₁₂ W₃ (W.inFrames hG₂)) (hC : C.JoinsEnds (F.stretch G₁) W₁ W₂₃)
    (hC' : C.HasOuterEnds W₁ W₂₃ (W.inFrames hG₁)) (hG : ∀ x, 0 < W.time x → (G₁ * G₂).toFun x = 1)
    (hH₁ : ∀ x, 0 < W₁₂.time x → H₁.toFun x = 1) (hH₂ : ∀ x, 0 < W₂₃.time x → H₂.toFun x = 1) :
    ∃ (A' : LongNeck (T₁₂.stretch H₁) u T₃ s₃ (T.stretch (G₁ * G₂)) b)
      (C' : LongNeck T₁ s₁ (T₂₃.stretch H₂) v (T.stretch (G₁ * G₂)) a),
      (A'.left = A.left ∧ A'.right = A.right ∧
        A'.JoinsEnds (F.stretch (G₁ * G₂)) (W₁₂.inFrames hH₁) W₃ ∧
        A'.HasOuterEnds (W₁₂.inFrames hH₁) W₃ (W.inFrames hG)) ∧
      (C'.left = C.left ∧ C'.right = C.right ∧
        C'.JoinsEnds (F.stretch (G₁ * G₂)) W₁ (W₂₃.inFrames hH₂) ∧
        C'.HasOuterEnds W₁ (W₂₃.inFrames hH₂) (W.inFrames hG)) ∧ IsRow A' B C' D := by
  obtain ⟨A', ⟨a₁, a₂⟩, a₃, a₄⟩ := hA.exists_reframe hA' (F := F.stretch (G₁ * G₂))
    (F' := F₁₂.stretch H₁) (F'' := F₃) (W' := W₁₂.inFrames hH₁) (W'' := W₃) (W := W.inFrames hG)
    (hA.isIdentification_left.restretch (F := F.toMetricBundle) fun x hx => by
      rw [← h.first_left x hx]
      rfl)
    (hA.isIdentification_right.restretch_of_eq (F := F.toMetricBundle) fun x hx => by
      rw [MetricFrame.Stretch.mul_toFun, h.first_right x hx, one_mul])
    (isNeckTime_stretch hA.isEndTime_left hH₁) hA.isEndTime_right.toIsNeckTime (map_inFrames hH₁)
    (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨C', ⟨c₁, c₂⟩, c₃, c₄⟩ := hC.exists_reframe hC' (F := F.stretch (G₁ * G₂))
    (F' := F₁) (F'' := F₂₃.stretch H₂) (W' := W₁) (W'' := W₂₃.inFrames hH₂) (W := W.inFrames hG)
    (hC.isIdentification_left.restretch_of_eq (F := F.toMetricBundle) fun x hx => by
      rw [MetricFrame.Stretch.mul_toFun, h.second_left x hx, mul_one])
    (hC.isIdentification_right.restretch (F := F.toMetricBundle) fun x hx => by
      rw [MetricFrame.Stretch.mul_toFun, ← h.second_right x hx]
      rcases h.eq_one (C.right x) with h1 | h1 <;> rw [h1, mul_one, one_mul])
    hC.isEndTime_left.toIsNeckTime (isNeckTime_stretch hC.isEndTime_right hH₂) (fun _ _ => rfl)
    (map_inFrames hH₂) fun _ _ => rfl
  refine ⟨A', C', ⟨a₁, a₂, a₃, a₄⟩, ⟨c₁, c₂, c₃, c₄⟩, ?_, ?_, h.time_left, h.time_right, ?_⟩
  · rw [a₁, c₁]
    exact h.left_left
  · rw [a₂, c₂]
    exact h.right_right
  · rw [a₁, c₂]
    exact h.left_right

end Nested

end LongNeck

end FurtherProofs.Orbifold
