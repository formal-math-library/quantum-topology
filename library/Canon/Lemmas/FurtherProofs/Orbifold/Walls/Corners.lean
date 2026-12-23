/-
Families which are joined at two walls inside of a part between walls.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.NeckPlaces

/-!
# Corners of parts between walls

Two walls cut a part into three smaller ones.  Equations on the smaller parts are joined at both
walls, and the result does not depend on the order.  The walls may follow each other, or both of
them may lie before the same part.

## Main definition

* `FurtherProofs.Orbifold.WallPart.Neck.Joins`: data which are joined in a neck.

## Main results

* `FurtherProofs.Orbifold.WallPart.Neck.coincidesAt_of_row`,
  `FurtherProofs.Orbifold.WallPart.Neck.exists_coincidesAt_of_row`: two walls which follow each
  other.
* `FurtherProofs.Orbifold.WallPart.Neck.coincidesAt_of_fork`,
  `FurtherProofs.Orbifold.WallPart.Neck.exists_coincidesAt_of_fork`: two walls before the same
  part.
-/

open scoped Manifold ContDiff
open Set Manifold Filter TopologicalSpace
open FurtherProofs.InstantonKnot (Slab)
open FurtherProofs.SingularCube (faceMap faceMap_faceTime faceTime)

noncomputable section

namespace FurtherProofs.Orbifold

namespace LongNeck

section Nested

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {M₁₂ : Type*} [TopologicalSpace M₁₂]
  [OrbifoldSpace I M₁₂] {M₂₃ : Type*} [TopologicalSpace M₂₃] [OrbifoldSpace I M₂₃] {M₁ : Type*}
  [TopologicalSpace M₁] [OrbifoldSpace I M₁] {M₂ : Type*} [TopologicalSpace M₂] [OrbifoldSpace I M₂]
  {M₃ : Type*} [TopologicalSpace M₃] [OrbifoldSpace I M₃] {T : MetricFrame I M 4}
  {T₁₂ : MetricFrame I M₁₂ 4} {T₂₃ : MetricFrame I M₂₃ 4} {T₁ : MetricFrame I M₁ 4}
  {T₂ : MetricFrame I M₂ 4} {T₃ : MetricFrame I M₃ 4} {G₁ G₂ : T.Stretch} {H₁ : T₁₂.Stretch}
  {H₂ : T₂₃.Stretch} {s₁₂ : M₁₂ → ℝ} {s₂₃ : M₂₃ → ℝ} {s₁ : M₁ → ℝ} {s₂ t₂ : M₂ → ℝ} {s₃ : M₃ → ℝ}
  {r : ℝ}

/-- The metric for which the time runs slower, in the other direction. -/
private theorem slowed_swap (X : LongNeck T₁ s₁ T₃ s₃ T r) {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (hp0 : ∀ t, 0 < p t) (hq : ContDiff ℝ ∞ q) (hq0 : ∀ t, 0 < q t) (h : ∀ t, q (-t) = p t) :
    X.swap.isNeckTime.slowed hq hq0 = X.isNeckTime.slowed hp hp0 := by
  refine MetricFrame.Stretch.ext (funext fun x => ?_)
  have h1 (i : Fin 4) : T.frameDeriv i X.swap.time x = -T.frameDeriv i X.time x :=
    T.frameDeriv_clm_apply i (-ContinuousLinearMap.id ℝ ℝ)
      (X.isNeckTime.contMDiff.isDiffFunctionAt x)
  have h2 : T.gradientSq X.swap.time x = T.gradientSq X.time x := by
    ext i k
    simp only [MetricFrame.gradientSq, Matrix.vecMulVec_apply, h1, neg_mul_neg]
  rw [MetricFrame.IsNeckTime.slowed_toFun, MetricFrame.IsNeckTime.slowed_toFun, h2, swap_time, h]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [MeasurableSpace M₁₂] [BorelSpace M₁₂] [T2Space M₁₂] [MeasurableSpace M₂₃] [BorelSpace M₂₃]
  [T2Space M₂₃] [MeasurableSpace M₁] [BorelSpace M₁] [T2Space M₁] [MeasurableSpace M₂]
  [BorelSpace M₂] [T2Space M₂] [MeasurableSpace M₃] [BorelSpace M₃] [T2Space M₃]
  {F : QuaternionBundle T} {F₁₂ : QuaternionBundle T₁₂} {F₂₃ : QuaternionBundle T₂₃}
  {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂} {F₃ : QuaternionBundle T₃}
  {A : LongNeck T₁₂ s₁₂ T₃ s₃ (T.stretch G₂) r} {B : LongNeck T₁ s₁ T₂ s₂ (T₁₂.stretch H₁) r}
  {C : LongNeck T₁ s₁ T₂₃ s₂₃ (T.stretch G₁) r} {D : LongNeck T₂ t₂ T₃ s₃ (T₂₃.stretch H₂) r}
  {Λ Λ' Λ₁₂ Λ₂₃ Λ₁ Λ₂ Λ₃ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ₁₂] [NormedSpace ℝ Λ₁₂] [NormedAddCommGroup Λ₂₃]
  [NormedSpace ℝ Λ₂₃] [NormedAddCommGroup Λ₁] [NormedSpace ℝ Λ₁] [NormedAddCommGroup Λ₂]
  [NormedSpace ℝ Λ₂] [NormedAddCommGroup Λ₃] [NormedSpace ℝ Λ₃] {P : Family F Λ} {l : Λ}
  {P' : Family F Λ'} {l' : Λ'} {P₁₂ : Family F₁₂ Λ₁₂} {l₁₂ : Λ₁₂} {P₂₃ : Family F₂₃ Λ₂₃} {l₂₃ : Λ₂₃}
  {P₁ : Family F₁ Λ₁} {l₁ : Λ₁} {P₂ : Family F₂ Λ₂} {l₂ : Λ₂} {P₃ : Family F₃ Λ₃} {l₃ : Λ₃}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

/-- Joined data do not depend on the order of two necks, which have become longer. -/
private theorem AreNested.coincidesAt_slowed (h : AreNested A B C D)
    (hA : F₁₂.toMetricBundle.IsIdentification (F.stretch G₂).toMetricBundle A.left)
    (hB : F₁.toMetricBundle.IsIdentification (F₁₂.stretch H₁).toMetricBundle B.left)
    (hB' : F₂.toMetricBundle.IsIdentification (F₁₂.stretch H₁).toMetricBundle B.right)
    (hC' : F₂₃.toMetricBundle.IsIdentification (F.stretch G₁).toMetricBundle C.right)
    (hD : F₂.toMetricBundle.IsIdentification (F₂₃.stretch H₂).toMetricBundle D.left)
    (hD' : F₃.toMetricBundle.IsIdentification (F₂₃.stretch H₂).toMetricBundle D.right)
    {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hp0 : ∀ t, 0 < p t) (hp1 : ∀ t, r ≤ |t| → p t = 1)
    (hq : ContDiff ℝ ∞ q) (hq0 : ∀ t, 0 < q t) (hq1 : ∀ t, r ≤ |t| → q t = 1)
    {X : Set M} {hX : IsCompact X} {hG₁ : ∀ x ∉ X, G₁.toFun x = 1} {hG₂ : ∀ x ∉ X, G₂.toFun x = 1}
    {X₁₂ : Set M₁₂} {hX₁₂ : IsCompact X₁₂} {hH₁ : ∀ x ∉ X₁₂, H₁.toFun x = 1}
    {X₂₃ : Set M₂₃} {hX₂₃ : IsCompact X₂₃} {hH₂ : ∀ x ∉ X₂₃, H₂.toFun x = 1}
    (h₁ : C.IsJoinedTimes (C.isNeckTime.slowed hp hp0) (P.stretch hX hG₁) l P₁ l₁ P₂₃ l₂₃)
    (h₂₃ : D.IsJoinedTimes (D.isNeckTime.slowed hq hq0) (P₂₃.stretch hX₂₃ hH₂) l₂₃ P₂ l₂ P₃ l₃)
    (h₂ : A.IsJoinedTimes (A.isNeckTime.slowed hq hq0) (P'.stretch hX hG₂) l' P₁₂ l₁₂ P₃ l₃)
    (h₁₂ : B.IsJoinedTimes (B.isNeckTime.slowed hp hp0) (P₁₂.stretch hX₁₂ hH₁) l₁₂ P₁ l₁ P₂ l₂)
    {κ η η' : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F₂.Ends N ε} {f : η → κ} {f' : η' → κ}
    (hs₂ : IsEndTime (fun k => (W.toEnd (f k)).toEnd) s₂)
    (ht₂ : IsEndTime (fun k => (W.toEnd (f' k)).toEnd) t₂) {c : ℝ} (hc : 0 ≤ c) (hcr : c < r)
    (hP₂ : P₂.IsCylindricalAfter W c) : P.CoincidesAt l P' l' := by
  have hq' : ContDiff ℝ ∞ fun t => q (-t) := hq.comp contDiff_neg
  have hq1' (t : ℝ) (ht : r ≤ t) : q (-t) = 1 :=
    hq1 _ ((ht.trans (le_abs_self t)).trans_eq (abs_neg t).symm)
  refine h.coincidesAt hA hB hB' hC' hD hD'
    (fun x hx => h.slowed_left hp hp0 (fun t ht => hp1 t (ht.trans (le_abs_self t))) hx)
    (fun x hx => h.slowed_right hp hp0 (fun t ht => hp1 t (ht.trans (le_abs_self t))) hx)
    (fun x hx => ?_) (fun x hx => ?_) (h.slowed_eq_one hp hp0 hq hq0 hp1 hq1) h₁ h₂₃ h₂ h₁₂ hs₂ ht₂
    hc hcr hcr hP₂
  · rw [← A.slowed_swap hq hq0 hq' (fun t => hq0 _) fun t => congrArg q (neg_neg t)]
    exact h.swap.slowed_right hq' (fun t => hq0 _) hq1' hx
  · rw [← A.slowed_swap hq hq0 hq' (fun t => hq0 _) fun t => congrArg q (neg_neg t),
      ← D.slowed_swap hq hq0 hq' (fun t => hq0 _) fun t => congrArg q (neg_neg t)]
    exact h.swap.slowed_left hq' (fun t => hq0 _) hq1' hx

end Nested

end LongNeck

private theorem contDiff_slowness {r : ℝ} (S : Slab r) (t : ℝ) :
    ContDiff ℝ ∞ fun s => (S.left t).slowness (s + r) :=
  (S.left t).contDiff_slowness.comp (contDiff_id.add contDiff_const)

private theorem slowness_eq_one {r : ℝ} (S : Slab r) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) (h : r ≤ |s|) :
    (S.left t).slowness (s + r) = 1 :=
  S.slowness_eq_one ht fun h' => h.not_gt
    (abs_lt.2 ⟨by linarith [h'.1, S.nonneg], by linarith [h'.2, S.le]⟩)

variable {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ}

namespace WallPart.Neck

section Joins

variable [T2Space M] {κ κ₁ κ₂ κ' κ'' : Type} {N : κ → SliceDatum (𝓡 3)}
  {N₁ : κ₁ → SliceDatum (𝓡 3)} {N₂ : κ₂ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r}
  {w₁ : ∀ k, Wall F (N₁ k) r} {w₂ : ∀ k, Wall F (N₂ k) r} {ε : κ → ℝ} {ε₁ : κ₁ → ℝ}
  {ε₂ : κ₂ → ℝ} {X : WallPart w ε} {Y : WallPart w₁ ε₁} {Z : WallPart w₂ ε₂}
  {K : SliceDatum (𝓡 3)} {u : Wall F K r} {N' : κ' → SliceDatum (𝓡 3)}
  {N'' : κ'' → SliceDatum (𝓡 3)} {ε' : κ' → ℝ} {ε'' : κ'' → ℝ} {i : κ' ⊕ κ'' ≃ κ}
  {i₁ : Unit ⊕ κ' ≃ κ₁} {i₂ : Unit ⊕ κ'' ≃ κ₂} {Λ Λ' Λ'' : Type} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ'']

omit [T2Space M] in
private theorem isEndTime_left (n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂) : IsEndTime
    (fun k => (Y.ends.toEnd (i₁ (.inl k))).toEnd) fun x => placeTime r (u.place x) :=
  n.isReindexed_leftEnds.elim (motive := fun W =>
    IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) _ → _) id n.joinsEnds.isEndTime_left

omit [T2Space M] in
private theorem isEndTime_right (n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂) : IsEndTime
    (fun k => (Z.ends.toEnd (i₂ (.inl k))).toEnd) fun x => placeTime r (-u.place x) :=
  n.isReindexed_rightEnds.elim (motive := fun W =>
    IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) _ → _) id n.joinsEnds.isEndTime_right

/-- The family `P` for the parameter `l` is joined from `P'` and `P''` for the parameters `l'` and
`l''`, in the neck which has become longer by `t`. -/
def Joins (n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂) (S : Slab r) (t : ℝ) (P : Family X.bundle Λ)
    (l : Λ) (P' : Family Y.bundle Λ') (l' : Λ') (P'' : Family Z.bundle Λ'') (l'' : Λ'') : Prop :=
  n.neck.IsJoinedTimes (n.neck.longer S t) (P.inFrames X.ends n.metric_eq_one) l P' l' P'' l''

end Joins

variable {κ κ₁₂ κ₂₃ κ₁ κ₂ κ₃ : Type} {N : κ → SliceDatum (𝓡 3)}
  {N₁₂ : κ₁₂ → SliceDatum (𝓡 3)} {N₂₃ : κ₂₃ → SliceDatum (𝓡 3)} {N₁ : κ₁ → SliceDatum (𝓡 3)}
  {N₂ : κ₂ → SliceDatum (𝓡 3)} {N₃ : κ₃ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r}
  {w₁₂ : ∀ k, Wall F (N₁₂ k) r} {w₂₃ : ∀ k, Wall F (N₂₃ k) r} {w₁ : ∀ k, Wall F (N₁ k) r}
  {w₂ : ∀ k, Wall F (N₂ k) r} {w₃ : ∀ k, Wall F (N₃ k) r} {ε : κ → ℝ} {ε₁₂ : κ₁₂ → ℝ}
  {ε₂₃ : κ₂₃ → ℝ} {ε₁ : κ₁ → ℝ} {ε₂ : κ₂ → ℝ} {ε₃ : κ₃ → ℝ} {X : WallPart w ε}
  {X₁₂ : WallPart w₁₂ ε₁₂} {X₂₃ : WallPart w₂₃ ε₂₃} {X₁ : WallPart w₁ ε₁} {X₂ : WallPart w₂ ε₂}
  {X₃ : WallPart w₃ ε₃} {K K' : SliceDatum (𝓡 3)} {u : Wall F K r} {v : Wall F K' r}
  {η₁ η₂ η₃ η₄ η₅ η₆ η₇ η₈ : Type} {L₁ : η₁ → SliceDatum (𝓡 3)} {L₂ : η₂ → SliceDatum (𝓡 3)}
  {L₃ : η₃ → SliceDatum (𝓡 3)} {L₄ : η₄ → SliceDatum (𝓡 3)} {L₅ : η₅ → SliceDatum (𝓡 3)}
  {L₆ : η₆ → SliceDatum (𝓡 3)} {L₇ : η₇ → SliceDatum (𝓡 3)} {L₈ : η₈ → SliceDatum (𝓡 3)}
  {δ₁ : η₁ → ℝ} {δ₂ : η₂ → ℝ} {δ₃ : η₃ → ℝ} {δ₄ : η₄ → ℝ} {δ₅ : η₅ → ℝ} {δ₆ : η₆ → ℝ} {δ₇ : η₇ → ℝ}
  {δ₈ : η₈ → ℝ} {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃}

/-- **Two walls before the same part** `X₂`: the part has a neck at each of them. -/
private theorem areNested_swap (A : X.Neck X₃ X₁₂ v L₁ L₂ δ₁ δ₂ a₁ a₂ a₃)
    (B : X₁₂.Neck X₁ X₂ u L₃ L₄ δ₃ δ₄ b₁ b₂ b₃) (C : X.Neck X₁ X₂₃ u L₅ L₆ δ₅ δ₆ c₁ c₂ c₃)
    (D : X₂₃.Neck X₃ X₂ v L₇ L₈ δ₇ δ₈ d₁ d₂ d₃) (huv : u.AreApart v 1 (-1)) :
    A.neck.swap.AreNested B.neck C.neck D.neck.swap := by
  have h1 (x : M) (hx : u.place x < r) : r + 4 ≤ v.place x := by
    linarith [huv.place_le (x := x) (by linarith)]
  have h2 (x : M) (hx : v.place x < r) : r + 4 ≤ u.place x := by
    linarith [huv.le_place (x := x) (by linarith)]
  have hr := A.neck.pos
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx hx' => ?_,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun y => ?_⟩
  · have h3 := (B.mem_source_left x).1 hx
    have h4 := B.coe_left x hx
    refine ⟨(placeTime_of_le (by rw [h4]; linarith [h1 x h3])).trans_le (by norm_num),
      Subtype.ext ?_⟩
    rw [LongNeck.swap_left, A.coe_right _ ((A.mem_source_right _).2
      (by rw [h4]; linarith [h1 x h3])), h4, C.coe_left _ ((C.mem_source_left _).2 h3)]
  · have h3 := (D.mem_source_left x).1 hx
    have h4 := D.coe_left x hx
    refine ⟨(placeTime_of_le (by rw [LongNeck.swap_right, h4]; linarith [h2 x h3])).trans_le
      (by norm_num), Subtype.ext ?_⟩
    rw [LongNeck.swap_right, LongNeck.swap_right, C.coe_right _ ((C.mem_source_right _).2
      (by rw [h4]; linarith [h2 x h3])), h4, A.coe_left _ ((A.mem_source_left _).2 h3)]
  · rw [B.coe_right x hx]
  · rw [LongNeck.swap_left, D.coe_right x hx]
  · have h3 := (B.mem_source_right x).1 hx
    have h4 := (D.mem_source_right x).1 hx'
    refine Subtype.ext ?_
    rw [LongNeck.swap_left, LongNeck.swap_left, A.coe_right _ ((A.mem_source_right _).2
      (by rwa [B.coe_right x hx])), B.coe_right x hx, C.coe_right _ ((C.mem_source_right _).2
        (by rwa [D.coe_right x hx'])), D.coe_right x hx']
  · rw [LongNeck.swap_left, C.metric_eq, B.metric_eq, A.coe_right x hx]
  · rw [LongNeck.swap_right, C.metric_eq, A.coe_left x hx, u.metric_eq_one fun h => ?_]
    linarith [huv.place_le_of_mem_core h, (A.mem_source_left x).1 hx]
  · rw [A.metric_eq, C.coe_left x hx, v.metric_eq_one fun h => ?_]
    linarith [huv.le_place_of_mem_core h, (C.mem_source_left x).1 hx]
  · rw [A.metric_eq, D.metric_eq, C.coe_right x hx]
  · rw [C.metric_eq, A.metric_eq]
    by_cases hy : (y : M) ∈ u.core
    · exact .inr (v.metric_eq_one (disjoint_left.1 huv.disjoint_core hy))
    · exact .inl (u.metric_eq_one hy)

variable [T2Space M] {S : Slab r} {t t' c : ℝ}
  {Λ Λ' Λ₁ Λ₂ Λ₃ Λ₁₂ Λ₂₃ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ₁] [NormedSpace ℝ Λ₁] [NormedAddCommGroup Λ₂]
  [NormedSpace ℝ Λ₂] [NormedAddCommGroup Λ₃] [NormedSpace ℝ Λ₃] [NormedAddCommGroup Λ₁₂]
  [NormedSpace ℝ Λ₁₂] [NormedAddCommGroup Λ₂₃] [NormedSpace ℝ Λ₂₃] {P : Family X.bundle Λ}
  {P' : Family X.bundle Λ'} {P₁ : Family X₁.bundle Λ₁} {P₂ : Family X₂.bundle Λ₂}
  {P₃ : Family X₃.bundle Λ₃} {P₁₂ : Family X₁₂.bundle Λ₁₂} {P₂₃ : Family X₂₃.bundle Λ₂₃} {l : Λ}
  {l' : Λ'} {l₁ : Λ₁} {l₂ : Λ₂} {l₃ : Λ₃} {l₁₂ : Λ₁₂} {l₂₃ : Λ₂₃}

/-- **Two walls which follow each other.**  Data on the three parts are joined at both of them, and
the result does not depend on the order. -/
theorem coincidesAt_of_row (A : X.Neck X₁₂ X₃ v L₁ L₂ δ₁ δ₂ a₁ a₂ a₃)
    (B : X₁₂.Neck X₁ X₂ u L₃ L₄ δ₃ δ₄ b₁ b₂ b₃) (C : X.Neck X₁ X₂₃ u L₅ L₆ δ₅ δ₆ c₁ c₂ c₃)
    (D : X₂₃.Neck X₂ X₃ v L₇ L₈ δ₇ δ₈ d₁ d₂ d₃) (huv : u.AreApart v 1 1) (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (h₁ : C.Joins S t P l P₁ l₁ P₂₃ l₂₃) (h₂₃ : D.Joins S t' P₂₃ l₂₃ P₂ l₂ P₃ l₃)
    (h₂ : A.Joins S t' P' l' P₁₂ l₁₂ P₃ l₃) (h₁₂ : B.Joins S t P₁₂ l₁₂ P₁ l₁ P₂ l₂) (hc : 0 ≤ c)
    (hcr : c < r) (hP₂ : P₂.IsCylindricalAfter X₂.ends c) : P.CoincidesAt l P' l' := by
  exact (A.areNested B C D huv).coincidesAt_slowed A.joinsEnds.isIdentification_left
    B.joinsEnds.isIdentification_left B.joinsEnds.isIdentification_right
    C.joinsEnds.isIdentification_right D.joinsEnds.isIdentification_left
    D.joinsEnds.isIdentification_right (contDiff_slowness S t) (fun _ => (S.left t).slowness_pos _)
    (slowness_eq_one S ht) (contDiff_slowness S t') (fun _ => (S.left t').slowness_pos _)
    (slowness_eq_one S ht') h₁ h₂₃ h₂ h₁₂ B.isEndTime_right D.isEndTime_left hc hcr hP₂

/-- **Two walls before the same part** `X₂`.  Data on the three parts are joined at both of them,
and the result does not depend on the order. -/
theorem coincidesAt_of_fork (A : X.Neck X₃ X₁₂ v L₁ L₂ δ₁ δ₂ a₁ a₂ a₃)
    (B : X₁₂.Neck X₁ X₂ u L₃ L₄ δ₃ δ₄ b₁ b₂ b₃) (C : X.Neck X₁ X₂₃ u L₅ L₆ δ₅ δ₆ c₁ c₂ c₃)
    (D : X₂₃.Neck X₃ X₂ v L₇ L₈ δ₇ δ₈ d₁ d₂ d₃) (huv : u.AreApart v 1 (-1)) (ht : 0 ≤ t)
    (ht' : 0 ≤ t') (h₁ : C.Joins S t P l P₁ l₁ P₂₃ l₂₃) (h₂₃ : D.Joins S t' P₂₃ l₂₃ P₃ l₃ P₂ l₂)
    (h₂ : A.Joins S t' P' l' P₃ l₃ P₁₂ l₁₂) (h₁₂ : B.Joins S t P₁₂ l₁₂ P₁ l₁ P₂ l₂) (hc : 0 ≤ c)
    (hcr : c < r) (hP₂ : P₂.IsCylindricalAfter X₂.ends c) : P.CoincidesAt l P' l' := by
  have k₂ := LongNeck.IsJoinedTimes.swap h₂
  have k₂₃ := LongNeck.IsJoinedTimes.swap h₂₃
  rw [LongNeck.longer, ← A.neck.slowed_swap _ _ ((contDiff_slowness S t').comp contDiff_neg)
    (fun _ => (S.left t').slowness_pos _) fun s => congrArg (fun s => (S.left t').slowness (s + r))
      (neg_neg s)] at k₂
  rw [LongNeck.longer, ← D.neck.slowed_swap _ _ ((contDiff_slowness S t').comp contDiff_neg)
    (fun _ => (S.left t').slowness_pos _) fun s => congrArg (fun s => (S.left t').slowness (s + r))
      (neg_neg s)] at k₂₃
  exact (A.areNested_swap B C D huv).coincidesAt_slowed A.joinsEnds.isIdentification_right
    B.joinsEnds.isIdentification_left B.joinsEnds.isIdentification_right
    C.joinsEnds.isIdentification_right D.joinsEnds.isIdentification_right
    D.joinsEnds.isIdentification_left (contDiff_slowness S t) (fun _ => (S.left t).slowness_pos _)
    (slowness_eq_one S ht) _ _ (fun s h => slowness_eq_one S ht' _ (by rwa [abs_neg])) h₁ k₂₃ k₂ h₁₂
    B.isEndTime_right D.isEndTime_right hc hcr hP₂

section Along

variable {Λ Λ₁₂ Λ₂₃ Λ₁ Λ₂ Λ₃ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Λ₁₂] [NormedSpace ℝ Λ₁₂] [NormedAddCommGroup Λ₂₃] [NormedSpace ℝ Λ₂₃]
  [NormedAddCommGroup Λ₁] [NormedSpace ℝ Λ₁] [NormedAddCommGroup Λ₂] [NormedSpace ℝ Λ₂]
  [NormedAddCommGroup Λ₃] [NormedSpace ℝ Λ₃] {P P' : Family X.bundle Λ}
  {P₁₂ : Family X₁₂.bundle Λ₁₂} {P₂₃ : Family X₂₃.bundle Λ₂₃} {P₁ : Family X₁.bundle Λ₁}
  {P₂ : Family X₂.bundle Λ₂} {P₃ : Family X₃.bundle Λ₃} {a : ℝ}

/-- **Corners between two walls which follow each other.**  The family `P` is joined at the first
wall, and `P'` at the second one.  At the corner each parameter `l` gives parameters on the three
parts and the lengths of both necks, which do not depend on the order.  Then `P` and `P'` are the
same there. -/
theorem exists_coincidesAt_of_row {A : X.Neck X₁₂ X₃ v L₁ L₂ δ₁ δ₂ a₁ a₂ a₃}
    {B : X₁₂.Neck X₁ X₂ u L₃ L₄ δ₃ δ₄ b₁ b₂ b₃} {C : X.Neck X₁ X₂₃ u L₅ L₆ δ₅ δ₆ c₁ c₂ c₃}
    {D : X₂₃.Neck X₂ X₃ v L₇ L₈ δ₇ δ₈ d₁ d₂ d₃} (huv : u.AreApart v 1 1)
    {e : ((Λ₁ × Λ₂₃) × ℝ) ≃L[ℝ] Λ} {g : Λ₁ × Λ₂₃ → ℝ} (h : C.IsJoinedAlong S P P₁ P₂₃ e g)
    {e₂₃ : ((Λ₂ × Λ₃) × ℝ) ≃L[ℝ] Λ₂₃} {g₂₃ : Λ₂ × Λ₃ → ℝ}
    (h₂₃ : D.IsJoinedAlong S P₂₃ P₂ P₃ e₂₃ g₂₃) {e' : ((Λ₁₂ × Λ₃) × ℝ) ≃L[ℝ] Λ}
    {g' : Λ₁₂ × Λ₃ → ℝ} (h' : A.IsJoinedAlong S P' P₁₂ P₃ e' g')
    {e₁₂ : ((Λ₁ × Λ₂) × ℝ) ≃L[ℝ] Λ₁₂} {g₁₂ : Λ₁ × Λ₂ → ℝ}
    (h₁₂ : B.IsJoinedAlong S P₁₂ P₁ P₂ e₁₂ g₁₂) (hc : 0 ≤ c) (hcr : c < r)
    (hP₂ : P₂.IsCylindricalAfter X₂.ends c) (hl : ∀ l, a ≤ faceTime e g l → a ≤ faceTime e' g' l →
      ∃ l₂, (e.symm l).1.2 = faceMap e₂₃ g₂₃ (faceTime e' g' l) (l₂, (e'.symm l).1.2) ∧
        (e'.symm l).1.1 = faceMap e₁₂ g₁₂ (faceTime e g l) ((e.symm l).1.1, l₂)) :
    ∃ a, ∀ l, a ≤ faceTime e g l → a ≤ faceTime e' g' l → P.CoincidesAt l P' l := by
  obtain ⟨t₀, h⟩ := h
  obtain ⟨t₁, h₂₃⟩ := h₂₃
  obtain ⟨t₂, h'⟩ := h'
  obtain ⟨t₃, h₁₂⟩ := h₁₂
  refine ⟨max (max a 0) (max (max t₀ t₁) (max t₂ t₃)), fun l ht ht' => ?_⟩
  simp only [max_le_iff] at ht ht'
  obtain ⟨l₂, h1, h2⟩ := hl l ht.1.1 ht'.1.1
  have k := h _ ht.2.1.1 (e.symm l).1.1 (e.symm l).1.2
  have k' := h' _ ht'.2.2.1 (e'.symm l).1.1 (e'.symm l).1.2
  have k₂₃ := h₂₃ _ ht'.2.1.2 l₂ (e'.symm l).1.2
  have k₁₂ := h₁₂ _ ht.2.2.2 (e.symm l).1.1 l₂
  rw [Prod.mk.eta, faceMap_faceTime] at k k'
  rw [← h1] at k₂₃
  rw [← h2] at k₁₂
  exact A.coincidesAt_of_row B C D huv ht.1.2 ht'.1.2 k k₂₃ k' k₁₂ hc hcr hP₂

/-- **Corners between two walls before the same part.** -/
theorem exists_coincidesAt_of_fork {A : X.Neck X₃ X₁₂ v L₁ L₂ δ₁ δ₂ a₁ a₂ a₃}
    {B : X₁₂.Neck X₁ X₂ u L₃ L₄ δ₃ δ₄ b₁ b₂ b₃} {C : X.Neck X₁ X₂₃ u L₅ L₆ δ₅ δ₆ c₁ c₂ c₃}
    {D : X₂₃.Neck X₃ X₂ v L₇ L₈ δ₇ δ₈ d₁ d₂ d₃} (huv : u.AreApart v 1 (-1))
    {e : ((Λ₁ × Λ₂₃) × ℝ) ≃L[ℝ] Λ} {g : Λ₁ × Λ₂₃ → ℝ} (h : C.IsJoinedAlong S P P₁ P₂₃ e g)
    {e₂₃ : ((Λ₃ × Λ₂) × ℝ) ≃L[ℝ] Λ₂₃} {g₂₃ : Λ₃ × Λ₂ → ℝ}
    (h₂₃ : D.IsJoinedAlong S P₂₃ P₃ P₂ e₂₃ g₂₃) {e' : ((Λ₃ × Λ₁₂) × ℝ) ≃L[ℝ] Λ}
    {g' : Λ₃ × Λ₁₂ → ℝ} (h' : A.IsJoinedAlong S P' P₃ P₁₂ e' g')
    {e₁₂ : ((Λ₁ × Λ₂) × ℝ) ≃L[ℝ] Λ₁₂} {g₁₂ : Λ₁ × Λ₂ → ℝ}
    (h₁₂ : B.IsJoinedAlong S P₁₂ P₁ P₂ e₁₂ g₁₂) (hc : 0 ≤ c) (hcr : c < r)
    (hP₂ : P₂.IsCylindricalAfter X₂.ends c) (hl : ∀ l, a ≤ faceTime e g l → a ≤ faceTime e' g' l →
      ∃ l₂, (e.symm l).1.2 = faceMap e₂₃ g₂₃ (faceTime e' g' l) ((e'.symm l).1.1, l₂) ∧
        (e'.symm l).1.2 = faceMap e₁₂ g₁₂ (faceTime e g l) ((e.symm l).1.1, l₂)) :
    ∃ a, ∀ l, a ≤ faceTime e g l → a ≤ faceTime e' g' l → P.CoincidesAt l P' l := by
  obtain ⟨t₀, h⟩ := h
  obtain ⟨t₁, h₂₃⟩ := h₂₃
  obtain ⟨t₂, h'⟩ := h'
  obtain ⟨t₃, h₁₂⟩ := h₁₂
  refine ⟨max (max a 0) (max (max t₀ t₁) (max t₂ t₃)), fun l ht ht' => ?_⟩
  simp only [max_le_iff] at ht ht'
  obtain ⟨l₂, h1, h2⟩ := hl l ht.1.1 ht'.1.1
  have k := h _ ht.2.1.1 (e.symm l).1.1 (e.symm l).1.2
  have k' := h' _ ht'.2.2.1 (e'.symm l).1.1 (e'.symm l).1.2
  have k₂₃ := h₂₃ _ ht'.2.1.2 (e'.symm l).1.1 l₂
  have k₁₂ := h₁₂ _ ht.2.2.2 (e.symm l).1.1 l₂
  rw [Prod.mk.eta, faceMap_faceTime] at k k'
  rw [← h1] at k₂₃
  rw [← h2] at k₁₂
  exact A.coincidesAt_of_fork B C D huv ht.1.2 ht'.1.2 k k₂₃ k' k₁₂ hc hcr hP₂

end Along

end WallPart.Neck

end FurtherProofs.Orbifold
