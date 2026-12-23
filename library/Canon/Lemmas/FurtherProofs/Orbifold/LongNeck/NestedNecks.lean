/-
Two necks between three pieces of an orbifold, each with its own metric.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.RowData
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Mul

/-!
# Nested necks in orbifolds

Three pieces of an orbifold are joined in two necks.  For each neck the orbifold has its own metric,
which is changed near this neck only, and which may be multiplied by another one, so that the neck
becomes longer.  Metrics and perturbations on the pieces are joined in both necks.  The result does
not depend on the order.

## Main definitions

* `FurtherProofs.Orbifold.LongNeck.AreNested A B C D`: three pieces in a row, with four necks
  in the frames of two metrics.
* `FurtherProofs.Orbifold.LongNeck.IsJoinedTimes`: data which are joined in a neck, whose
  metric is then multiplied by another one.

## Main results

* `FurtherProofs.Orbifold.LongNeck.AreNested.coincidesAt`: **the order of two necks does not
  matter.**
* `FurtherProofs.Orbifold.LongNeck.AreNested.slowed_left`,
  `FurtherProofs.Orbifold.LongNeck.AreNested.slowed_right`,
  `FurtherProofs.Orbifold.LongNeck.AreNested.slowed_eq_one`: the metrics by which the necks
  become longer fit together.
-/

open scoped ContDiff
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- The square of the gradient of the time on the left half. -/
private theorem gradientSq_left {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] {L : Type*}
    [TopologicalSpace L] [OrbifoldSpace I L] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I R]
    {T : MetricFrame I M 4} {T' : MetricFrame I L 4} {T'' : MetricFrame I R 4} {s : L → ℝ}
    {s' : R → ℝ} {r : ℝ} (X : LongNeck T' s T'' s' T r) {x : L} (hx : x ∈ X.left.source) :
    T.gradientSq X.time (X.left x) = T'.gradientSq s x := by
  refine X.isNeckHalf_left.toIsIdentification.gradientSq_eq X.isNeckTime.contMDiff
    X.isNeckTime_left.contMDiff (δ := 1) (c := -r) (one_mul 1) hx ?_
  filter_upwards [X.left.open_source.mem_nhds hx] with y hy
  rw [Function.comp_apply, X.isNeckHalf_left.apply_eq y (X.isNeckHalf_left.source_eq.subset hy),
    one_mul, sub_eq_add_neg]

section Nested

variable [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] {M₁₂ : Type*}
  [TopologicalSpace M₁₂] [OrbifoldSpace I M₁₂] {M₂₃ : Type*} [TopologicalSpace M₂₃]
  [OrbifoldSpace I M₂₃] {M₁ : Type*} [TopologicalSpace M₁] [OrbifoldSpace I M₁] {M₂ : Type*}
  [TopologicalSpace M₂] [OrbifoldSpace I M₂] {M₃ : Type*} [TopologicalSpace M₃] [OrbifoldSpace I M₃]
  {T : MetricFrame I M 4} {T₁₂ : MetricFrame I M₁₂ 4} {T₂₃ : MetricFrame I M₂₃ 4}
  {T₁ : MetricFrame I M₁ 4} {T₂ : MetricFrame I M₂ 4} {T₃ : MetricFrame I M₃ 4} {G₁ G₂ : T.Stretch}
  {H₁ : T₁₂.Stretch} {H₂ : T₂₃.Stretch} {u : M₁₂ → ℝ} {v : M₂₃ → ℝ} {s₁ : M₁ → ℝ} {s₂ t₂ : M₂ → ℝ}
  {s₃ : M₃ → ℝ} {a b : ℝ}

/-- Two necks in a row between three pieces, as in `IsRow`, where each neck needs its own metric:
`G₁` and `H₁` for the first neck, `G₂` and `H₂` for the second one.  These metrics fit together. -/
structure AreNested (A : LongNeck T₁₂ u T₃ s₃ (T.stretch G₂) b)
    (B : LongNeck T₁ s₁ T₂ s₂ (T₁₂.stretch H₁) a) (C : LongNeck T₁ s₁ T₂₃ v (T.stretch G₁) a)
    (D : LongNeck T₂ t₂ T₃ s₃ (T₂₃.stretch H₂) b) : Prop where
  left_left : ∀ x ∈ B.left.source, u (B.left x) ≤ 0 ∧ A.left (B.left x) = C.left x
  right_right : ∀ x ∈ D.right.source, v (D.right x) ≤ 0 ∧ C.right (D.right x) = A.right x
  time_left : ∀ x ∈ B.right.source, u (B.right x) = t₂ x
  time_right : ∀ x ∈ D.left.source, v (D.left x) = s₂ x
  left_right : ∀ x ∈ B.right.source, x ∈ D.left.source → A.left (B.right x) = C.right (D.left x)
  first_left : ∀ x ∈ A.left.source, G₁.toFun (A.left x) = H₁.toFun x
  first_right : ∀ x ∈ A.right.source, G₁.toFun (A.right x) = 1
  second_left : ∀ x ∈ C.left.source, G₂.toFun (C.left x) = 1
  second_right : ∀ x ∈ C.right.source, G₂.toFun (C.right x) = H₂.toFun x
  eq_one : ∀ y, G₁.toFun y = 1 ∨ G₂.toFun y = 1

variable {A : LongNeck T₁₂ u T₃ s₃ (T.stretch G₂) b} {B : LongNeck T₁ s₁ T₂ s₂ (T₁₂.stretch H₁) a}
  {C : LongNeck T₁ s₁ T₂₃ v (T.stretch G₁) a} {D : LongNeck T₂ t₂ T₃ s₃ (T₂₃.stretch H₂) b}

/-- The necks seen from the other side. -/
theorem AreNested.swap (h : AreNested A B C D) : AreNested C.swap D.swap A.swap B.swap where
  left_left := h.right_right
  right_right := h.left_left
  time_left := h.time_right
  time_right := h.time_left
  left_right x hx hx' := (h.left_right x hx' hx).symm
  first_left := h.second_right
  first_right := h.second_left
  second_left := h.first_right
  second_right := h.first_left
  eq_one y := (h.eq_one y).symm

/-- The times on the first neck. -/
private theorem AreNested.time_eq (h : AreNested A B C D) {x : M₁₂} (hx : x ∈ A.left.source) :
    C.time (A.left x) = B.time x := by
  obtain ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ := B.exists_eq x
  · have h1 : s₁ z < 2 * a := B.isNeckHalf_left.source_eq.subset hz
    rw [(h.left_left z hz).2, C.isNeckHalf_left.apply_eq z h1, B.isNeckHalf_left.apply_eq z h1]
  · have h1 : s₂ z < 2 * a := B.isNeckHalf_right.source_eq.subset hz
    have h2 : t₂ z < 2 * b := h.time_left z hz ▸ A.isNeckHalf_left.source_eq.subset hx
    have h3 : z ∈ D.left.source := D.isNeckHalf_left.source_eq.superset h2
    have h4 := C.isNeckHalf_right.apply_eq (D.left z) (by rwa [h.time_right z h3])
    have h5 := B.isNeckHalf_right.apply_eq z h1
    rw [h.left_right z hz h3]
    linarith [h.time_right z h3]

/-- The third piece is after the first neck. -/
private theorem AreNested.le_time (h : AreNested A B C D) {x : M₃} (hx : x ∈ A.right.source) :
    a ≤ C.time (A.right x) := by
  obtain ⟨h2, h3⟩ := h.right_right x
    (D.isNeckHalf_right.source_eq.superset (A.isNeckHalf_right.source_eq.subset hx))
  have h4 := C.isNeckHalf_right.apply_eq (D.right x) (by linarith [C.pos])
  rw [h3] at h4
  linarith

section Slowed

variable (h : AreNested A B C D) {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hp0 : ∀ t, 0 < p t)
  (hq : ContDiff ℝ ∞ q) (hq0 : ∀ t, 0 < q t)
include h

/-- The metrics by which the first neck becomes longer fit together. -/
theorem AreNested.slowed_left (hp1 : ∀ t, a ≤ t → p t = 1) {x : M₁₂} (hx : x ∈ A.left.source) :
    (C.isNeckTime.slowed hp hp0).toFun (A.left x) = (B.isNeckTime.slowed hp hp0).toFun x := by
  have h1 := h.time_eq hx
  rcases lt_or_ge (B.time x) a with h2 | h2
  · obtain ⟨z, hz, rfl⟩ : ∃ z ∈ B.left.source, B.left z = x := by
      have h3 := B.isNeckHalf_left.target_eq.superset h2
      exact ⟨_, B.left.map_target h3, B.left.right_inv h3⟩
    have h3 := C.isNeckHalf_left.source_eq.superset (B.isNeckHalf_left.source_eq.subset hz)
    rw [MetricFrame.IsNeckTime.slowed_toFun, MetricFrame.IsNeckTime.slowed_toFun, h1,
      B.gradientSq_left hz, (h.left_left z hz).2, C.gradientSq_left h3]
  · rw [MetricFrame.IsNeckTime.slowed_eq_one _ _ _ (hp1 _ h2),
      MetricFrame.IsNeckTime.slowed_eq_one _ _ _ (hp1 _ (h1 ▸ h2))]

theorem AreNested.slowed_right (hp1 : ∀ t, a ≤ t → p t = 1) {x : M₃} (hx : x ∈ A.right.source) :
    (C.isNeckTime.slowed hp hp0).toFun (A.right x) = 1 :=
  MetricFrame.IsNeckTime.slowed_eq_one _ _ _ (hp1 _ (h.le_time hx))

/-- Both necks are in different places. -/
theorem AreNested.slowed_eq_one (hp1 : ∀ t, a ≤ |t| → p t = 1) (hq1 : ∀ t, b ≤ |t| → q t = 1)
    (y : M) : G₁.toFun y = 1 ∧ (C.isNeckTime.slowed hp hp0).toFun y = 1 ∨
      G₂.toFun y = 1 ∧ (A.isNeckTime.slowed hq hq0).toFun y = 1 := by
  have h1 (hy : a ≤ C.time y) : (C.isNeckTime.slowed hp hp0).toFun y = 1 :=
    MetricFrame.IsNeckTime.slowed_eq_one _ _ _ (hp1 _ (hy.trans (le_abs_self _)))
  have h2 (hy : b ≤ -A.time y) : (A.isNeckTime.slowed hq hq0).toFun y = 1 :=
    MetricFrame.IsNeckTime.slowed_eq_one _ _ _ (hq1 _ (hy.trans (neg_le_abs _)))
  rcases lt_or_ge (C.time y) a with h3 | h3
  · have h4 := C.isNeckHalf_left.target_eq.superset h3
    have h5 := C.left.map_target h4
    rw [← C.left.right_inv h4] at h2 ⊢
    exact .inr ⟨h.second_left _ h5, h2 (h.swap.le_time h5)⟩
  rcases lt_or_ge (-A.time y) b with h4 | h4
  · have h5 := A.isNeckHalf_right.target_eq.superset h4
    rw [← A.right.right_inv h5] at h1 ⊢
    exact .inl ⟨h.first_right _ (A.right.map_target h5), h1 (h.le_time (A.right.map_target h5))⟩
  · exact (h.eq_one y).imp (fun h => ⟨h, h1 h3⟩) fun h => ⟨h, h2 h4⟩

end Slowed

end Nested

/-- The components of a one-form at a point depend on the values there. -/
private theorem components_congr {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] {L : Type*}
    [TopologicalSpace L] [OrbifoldSpace I L] {T : MetricFrame I M 4} {T' : MetricFrame I L 4}
    {G : T.Stretch} {G' : T'.Stretch} {Z : M → FormSpace} {Y : L → FormSpace} {y : M} {x : L}
    (hG : G.toFun y = G'.toFun x) (hZ : Z y = Y x) : G.components Z y = G'.components Y x := by
  ext i : 1
  rw [G.components_apply, G'.components_apply, hG, hZ]

variable [MeasurableSpace E] [BorelSpace E]

section Times

variable {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I L] [MeasurableSpace L] [BorelSpace L]
  {R : Type*} [TopologicalSpace R] [OrbifoldSpace I R] [MeasurableSpace R] [BorelSpace R]
  {T : MetricFrame I M 4} {T' : MetricFrame I L 4} {T'' : MetricFrame I R 4} {s : L → ℝ}
  {s' : R → ℝ} {r : ℝ} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {Λ Λ' Λ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']

/-- The family `P` for the parameter `l` is joined in the neck `X` from the families `P'` and `P''`
for the parameters `l'` and `l''`, and then its metric is multiplied by `K`. -/
def IsJoinedTimes (X : LongNeck T' s T'' s' T r) (K : T.Stretch) (P : Family F Λ) (l : Λ)
    (P' : Family F' Λ') (l' : Λ') (P'' : Family F'' Λ'') (l'' : Λ'') : Prop :=
  ∃ q : Family F Unit, X.IsJoinedAt q () P' l' P'' l'' ∧ P.metric l = K * q.metric () ∧
    ∀ A, F.IsConnection A → P.term l A = q.term () A

/-- The neck seen from the other side. -/
theorem IsJoinedTimes.swap {X : LongNeck T' s T'' s' T r} {K : T.Stretch} {P : Family F Λ} {l : Λ}
    {P' : Family F' Λ'} {l' : Λ'} {P'' : Family F'' Λ''} {l'' : Λ''}
    (h : X.IsJoinedTimes K P l P' l' P'' l'') : X.swap.IsJoinedTimes K P l P'' l'' P' l' :=
  let ⟨q, hq, h⟩ := h
  ⟨q, hq.swap, h⟩

variable [I.Boundaryless]

/-- In the frames of the metric `G`, the family `P` for the parameter `l` is the family `q`, whose
metric is multiplied by `K`. -/
private structure IsTimes {G : T.Stretch} (K : (T.stretch G).Stretch) (P : Family F Λ) (l : Λ)
    (q : Family (F.stretch G) Unit) : Prop where
  metric_eq (y : M) : (P.metric l).toFun y = K.toFun y * (q.metric ()).toFun y * G.toFun y
  term_eq {Z : M → FormSpace} : F.IsConnection Z → P.term l Z = q.term () (G.components Z)

/-- The data in the given frames. -/
private theorem IsJoinedTimes.exists_isTimes [T2Space M] {G : T.Stretch}
    {X : LongNeck T' s T'' s' (T.stretch G) r} {K : (T.stretch G).Stretch} {P : Family F Λ} {l : Λ}
    {P' : Family F' Λ'} {l' : Λ'} {P'' : Family F'' Λ''} {l'' : Λ''} {S : Set M} {hS : IsCompact S}
    {hG : ∀ x ∉ S, G.toFun x = 1} (h : X.IsJoinedTimes K (P.stretch hS hG) l P' l' P'' l'') :
    ∃ q : Family (F.stretch G) Unit, IsTimes K P l q ∧ X.IsJoinedAt q () P' l' P'' l'' := by
  obtain ⟨q, hq, h1, h2⟩ := h
  refine ⟨q, ⟨fun y => ?_, fun {Z} hZ => ?_⟩, hq⟩
  · have h3 : (P.metric l).toFun y * (G.toFun y)⁻¹ = K.toFun y * (q.metric ()).toFun y :=
      congrArg (fun G' => G'.toFun y) h1
    rw [← h3, Matrix.nonsing_inv_mul_cancel_right _ _ (G.det_pos y).ne'.isUnit]
  · rw [← P.term_stretch hS hG, h2 _ ((F.isConnection_components G).2 hZ)]

end Times

variable [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {M₁₂ : Type*} [TopologicalSpace M₁₂] [OrbifoldSpace I M₁₂]
  [MeasurableSpace M₁₂] [BorelSpace M₁₂] [T2Space M₁₂] {M₂₃ : Type*} [TopologicalSpace M₂₃]
  [OrbifoldSpace I M₂₃] {M₁ : Type*} [TopologicalSpace M₁] [OrbifoldSpace I M₁] [MeasurableSpace M₁]
  [BorelSpace M₁] [T2Space M₁] {M₂ : Type*} [TopologicalSpace M₂] [OrbifoldSpace I M₂] {M₃ : Type*}
  [TopologicalSpace M₃] [OrbifoldSpace I M₃] {T : MetricFrame I M 4} {T₁₂ : MetricFrame I M₁₂ 4}
  {T₂₃ : MetricFrame I M₂₃ 4} {T₁ : MetricFrame I M₁ 4} {T₂ : MetricFrame I M₂ 4}
  {T₃ : MetricFrame I M₃ 4} {F : QuaternionBundle T} {F₁₂ : QuaternionBundle T₁₂}
  {F₂₃ : QuaternionBundle T₂₃} {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂}
  {F₃ : QuaternionBundle T₃} {G₁ G₂ : T.Stretch} {H₁ : T₁₂.Stretch} {H₂ : T₂₃.Stretch} {u : M₁₂ → ℝ}
  {v : M₂₃ → ℝ} {s₁ : M₁ → ℝ} {s₂ t₂ : M₂ → ℝ} {s₃ : M₃ → ℝ} {a b : ℝ}
  {A : LongNeck T₁₂ u T₃ s₃ (T.stretch G₂) b} {B : LongNeck T₁ s₁ T₂ s₂ (T₁₂.stretch H₁) a}
  {C : LongNeck T₁ s₁ T₂₃ v (T.stretch G₁) a} {D : LongNeck T₂ t₂ T₃ s₃ (T₂₃.stretch H₂) b}
  {Λ Λ' Λ₁₂ Λ₂₃ Λ₁ Λ₂ Λ₃ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ₁₂] [NormedSpace ℝ Λ₁₂] [NormedAddCommGroup Λ₂₃]
  [NormedSpace ℝ Λ₂₃] [NormedAddCommGroup Λ₁] [NormedSpace ℝ Λ₁] [NormedAddCommGroup Λ₂]
  [NormedSpace ℝ Λ₂] [NormedAddCommGroup Λ₃] [NormedSpace ℝ Λ₃] {P : Family F Λ} {l : Λ}
  {P' : Family F Λ'} {l' : Λ'} {P₁₂ : Family F₁₂ Λ₁₂} {l₁₂ : Λ₁₂} {P₁ : Family F₁ Λ₁} {l₁ : Λ₁}

section Pieces

variable (h : AreNested A B C D) {K₁ : (T.stretch G₁).Stretch} {K₂ : (T.stretch G₂).Stretch}
  {K₁₂ : (T₁₂.stretch H₁).Stretch} {q₁ : Family (F.stretch G₁) Unit}
  {q₂ : Family (F.stretch G₂) Unit} {q₁₂ : Family (F₁₂.stretch H₁) Unit} {c d : ℝ}
  (hP : IsTimes K₁ P l q₁) (hP' : IsTimes K₂ P' l' q₂) (hP₁₂ : IsTimes K₁₂ P₁₂ l₁₂ q₁₂)
  (hA : F₁₂.toMetricBundle.IsIdentification (F.stretch G₂).toMetricBundle A.left)
  (hK₁ : ∀ x ∈ A.left.source, K₁.toFun (A.left x) = K₁₂.toFun x) (k₂ : A.IsHalfAt d q₂ () P₁₂ l₁₂)
include h hP hP' hP₁₂ hA hK₁ k₂

/-- The data on the first piece. -/
private theorem eq_first (hB : F₁.toMetricBundle.IsIdentification (F₁₂.stretch H₁).toMetricBundle
      B.left) (hK₂ : ∀ x ∈ C.left.source, K₂.toFun (C.left x) = 1) (k₁ : C.IsHalfAt c q₁ () P₁ l₁)
    (k₃ : B.IsHalfAt c q₁₂ () P₁ l₁) (hd : 0 ≤ d) (hca : c < a) (hdb : d < b) {y : M}
    (hy : C.time y ≤ 0) : (P.metric l).toFun y = (P'.metric l').toFun y ∧
      ∀ Z, F.IsConnection Z → P.term l Z y = P'.term l' Z y := by
  have ha := B.pos
  have hs (x : M₁) (hx : s₁ x ≤ a) : x ∈ B.left.source ∧ x ∈ C.left.source :=
    have h1 : s₁ x < 2 * a := by linarith
    ⟨B.isNeckHalf_left.source_eq.superset h1, C.isNeckHalf_left.source_eq.superset h1⟩
  obtain ⟨x, hx, rfl⟩ : ∃ x, s₁ x ≤ a ∧ C.left x = y := by
    have h1 : y ∈ C.left.target := C.isNeckHalf_left.target_eq.superset (hy.trans_lt ha)
    have h2 := C.isNeckHalf_left.apply_eq _
      (C.isNeckHalf_left.source_eq.subset (C.left.map_target h1))
    rw [C.left.right_inv h1] at h2
    exact ⟨_, by linarith, C.left.right_inv h1⟩
  have h1 (x : M₁) (hx : s₁ x ≤ a) : u (B.left x) ≤ 0 ∧ A.left (B.left x) = C.left x ∧
      B.left x ∈ A.left.source ∧ H₁.toFun (B.left x) = G₁.toFun (C.left x) := by
    obtain ⟨h3, h4⟩ := h.left_left x (hs x hx).1
    have h5 : B.left x ∈ A.left.source :=
      A.isNeckHalf_left.source_eq.superset (show u _ < 2 * b by linarith [A.pos])
    exact ⟨h3, h4, h5, by rw [← h.first_left _ h5, h4]⟩
  obtain ⟨h3, h4, h5, h6⟩ := h1 x hx
  have h7 : u (B.left x) < 2 * b - d := by linarith
  refine ⟨?_, fun Z hZ => ?_⟩
  · rw [hP.metric_eq, k₁.metric_eq (by linarith), hP'.metric_eq, h.second_left x (hs x hx).2,
      hK₂ x (hs x hx).2, one_mul, mul_one, ← h4, k₂.metric_eq h7, hP₁₂.metric_eq,
      k₃.metric_eq (by linarith), h6, hK₁ _ h5, h4]
  · have hZ' {G : T.Stretch} : (F.stretch G).IsConnection (G.components Z) :=
      (F.isConnection_components G).2 hZ
    obtain ⟨Y, hY, h8⟩ := exists_isConnection hA hZ' (c := d) (by linarith)
    have hY' : (F₁₂.stretch H₁).IsConnection (H₁.components Y) :=
      (F₁₂.isConnection_components H₁).2 hY
    obtain ⟨Y₁, hY₁, h9⟩ := exists_isConnection hB hY' (c := a) (by linarith)
    rw [hP.term_eq hZ, hP'.term_eq hZ, k₁.term_eq hZ' hY₁ (by linarith) fun x' hx' => ?_, ← h4,
      k₂.term_eq hZ' hY h7 fun z hz => h8 z ?_, hP₁₂.term_eq hY,
      k₃.term_eq hY' hY₁ (by linarith) fun x' hx' => h9 x' ?_]
    · exact (le_max_right _ _).trans (hx'.trans_le (max_le hca.le hx))
    · rw [max_eq_left (h3.trans hd)] at hz
      exact (le_max_right _ _).trans hz.le
    · have h10 : s₁ x' ≤ a := (le_max_right _ _).trans (hx'.trans_le (max_le hca.le hx))
      obtain ⟨h3, h4, -, h6⟩ := h1 x' h10
      rw [← h9 x' h10]
      refine components_congr h6.symm ?_
      rw [← h8 _ (h3.trans hd), h4]
      exact (G₂.components_of_eq_one _ (h.second_left x' (hs x' h10).2)).symm

variable [MeasurableSpace M₂₃] [BorelSpace M₂₃] [T2Space M₂₃] [MeasurableSpace M₂] [BorelSpace M₂]
  [T2Space M₂] {P₂₃ : Family F₂₃ Λ₂₃} {l₂₃ : Λ₂₃} {P₂ : Family F₂ Λ₂} {l₂ : Λ₂}

omit [MeasurableSpace M₁] [BorelSpace M₁] [T2Space M₁] in
/-- The data on the middle piece. -/
private theorem eq_middle {K₂₃ : (T₂₃.stretch H₂).Stretch} {q₂₃ : Family (F₂₃.stretch H₂) Unit}
    (hP₂₃ : IsTimes K₂₃ P₂₃ l₂₃ q₂₃)
    (hB : F₂.toMetricBundle.IsIdentification (F₁₂.stretch H₁).toMetricBundle B.right)
    (hC : F₂₃.toMetricBundle.IsIdentification (F.stretch G₁).toMetricBundle C.right)
    (hD : F₂.toMetricBundle.IsIdentification (F₂₃.stretch H₂).toMetricBundle D.left)
    (hK₂ : ∀ x ∈ C.right.source, K₂.toFun (C.right x) = K₂₃.toFun x)
    (hK : ∀ y, G₁.toFun y = 1 ∧ K₁.toFun y = 1 ∨ G₂.toFun y = 1 ∧ K₂.toFun y = 1)
    (k₁ : C.swap.IsHalfAt c q₁ () P₂₃ l₂₃) (k₃ : B.swap.IsHalfAt c q₁₂ () P₂ l₂)
    (k₄ : D.IsHalfAt d q₂₃ () P₂ l₂) {κ η η' : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
    {W : F₂.Ends N ε} {f : η → κ} {f' : η' → κ}
    (hs₂ : IsEndTime (fun k => (W.toEnd (f k)).toEnd) s₂)
    (ht₂ : IsEndTime (fun k => (W.toEnd (f' k)).toEnd) t₂) {e : ℝ} (he : 0 ≤ e) (hec : e ≤ c)
    (hed : e ≤ d) (hca : c < a) (hdb : d < b) (hP₂ : P₂.IsCylindricalAfter W e) {x : M₂}
    (hx : t₂ x ≤ b) (hx' : s₂ x ≤ a) :
    (P.metric l).toFun (C.right (D.left x)) = (P'.metric l').toFun (C.right (D.left x)) ∧
      ∀ Z, F.IsConnection Z →
        P.term l Z (C.right (D.left x)) = P'.term l' Z (C.right (D.left x)) := by
  have ha := B.pos
  have hb := A.pos
  have h1 (y : M₂) (hy : t₂ y ≤ b) (hy' : s₂ y ≤ a) : v (D.left y) = s₂ y ∧ u (B.right y) = t₂ y ∧
      A.left (B.right y) = C.right (D.left y) ∧ B.right y ∈ A.left.source ∧
        D.left y ∈ C.right.source ∧ H₁.toFun (B.right y) = G₁.toFun (C.right (D.left y)) ∧
          H₂.toFun (D.left y) = G₂.toFun (C.right (D.left y)) := by
    have h2 : y ∈ D.left.source := D.isNeckHalf_left.source_eq.superset
      (show t₂ y < 2 * b by linarith)
    have h3 : y ∈ B.right.source := B.isNeckHalf_right.source_eq.superset
      (show s₂ y < 2 * a by linarith)
    have h4 := h.time_right y h2
    have h5 := h.time_left y h3
    have h6 := h.left_right y h3 h2
    have h7 : D.left y ∈ C.right.source := C.isNeckHalf_right.source_eq.superset
      (show v _ < 2 * a by linarith)
    have h8 : B.right y ∈ A.left.source := A.isNeckHalf_left.source_eq.superset
      (show u _ < 2 * b by linarith)
    exact ⟨h4, h5, h6, h8, h7, by rw [← h6, h.first_left _ h8], (h.second_right _ h7).symm⟩
  obtain ⟨h3, h4, h5, h6, h7, h8, h9⟩ := h1 x hx hx'
  refine ⟨?_, fun Z hZ => ?_⟩
  · have j1 : (q₁.metric ()).toFun (C.right (D.left x)) = _ := k₁.metric_eq (by linarith)
    have j2 : (q₁₂.metric ()).toFun (B.right x) = _ := k₃.metric_eq (by linarith)
    have j3 := hK₁ _ h6
    rw [h5] at j3
    rw [hP.metric_eq, j1, hP₂₃.metric_eq, k₄.metric_eq (by linarith), h9, ← hK₂ _ h7,
      hP'.metric_eq, ← h5, k₂.metric_eq (by linarith), hP₁₂.metric_eq, j2, h5, h8, ← j3]
    obtain ⟨j4, j5⟩ | ⟨j4, j5⟩ := hK (C.right (D.left x)) <;> simp only [j4, j5, one_mul, mul_one]
  have hZ' {G : T.Stretch} : (F.stretch G).IsConnection (G.components Z) :=
    (F.isConnection_components G).2 hZ
  obtain ⟨Y, hY, j1⟩ := exists_isConnection hA hZ' (c := b) (by linarith)
  have hY₁ := (F₁₂.isConnection_components H₁).2 hY
  obtain ⟨Y₂, hY₂, j2⟩ := exists_isConnection (X := B.swap) hB hY₁ (c := a) (by linarith)
  obtain ⟨Y', hY', j3⟩ := exists_isConnection (X := C.swap) hC hZ' (c := a) (by linarith)
  have hY₁' := (F₂₃.isConnection_components H₂).2 hY'
  obtain ⟨Y₂', hY₂', j4⟩ := exists_isConnection hD hY₁' (c := b) (by linarith)
  have j5 {r s t c : ℝ} (hr : max c r = max c s) (hs : s ≤ t) (hc : c < t) : r ≤ t :=
    (le_max_right _ _).trans (hr.trans_le (max_le hc.le hs))
  calc P.term l Z (C.right (D.left x)) = q₁.term () (G₁.components Z) (C.right (D.left x)) := by
        rw [hP.term_eq hZ]
    _ = P₂₃.term l₂₃ Y' (D.left x) := k₁.term_eq hZ' hY' (by linarith)
        fun w hw => j3 w (j5 hw (by linarith) hca)
    _ = q₂₃.term () (H₂.components Y') (D.left x) := by rw [hP₂₃.term_eq hY']
    _ = P₂.term l₂ Y₂' x := k₄.term_eq hY₁' hY₂' (by linarith) fun y hy => j4 y (j5 hy hx hdb)
    _ = P₂.term l₂ Y₂ x :=
        (ht₂.term_eq_of_times he hed hP₂ hec hs₂ hY₂' hY₂ fun y hy hy' => ?_)
    _ = q₁₂.term () (H₁.components Y) (B.right x) := (k₃.term_eq hY₁ hY₂ (by linarith)
        fun y hy => j2 y (j5 hy hx' hca)).symm
    _ = P₁₂.term l₁₂ Y (B.right x) := by rw [hP₁₂.term_eq hY]
    _ = q₂.term () (G₂.components Z) (A.left (B.right x)) := (k₂.term_eq hZ' hY (by linarith)
        fun z hz => j1 z (j5 hz (by linarith) hdb)).symm
    _ = P'.term l' Z (C.right (D.left x)) := by rw [hP'.term_eq hZ, h5]
  have m1 : t₂ y ≤ b := j5 hy hx hdb
  have m2 : s₂ y ≤ a := j5 hy' hx' hca
  obtain ⟨h3, h4, h5, -, -, h8, h9⟩ := h1 y m1 m2
  have m3 : G₂.components Z (A.left (B.right y)) = Y (B.right y) := j1 _ (by linarith)
  have m4 : G₁.components Z (C.right (D.left y)) = Y' (D.left y) := j3 _ (by linarith)
  have m5 : H₁.components Y (B.right y) = Y₂ y := j2 y m2
  rw [← j4 y m1, ← m5]
  rw [h5] at m3
  obtain ⟨m6, -⟩ | ⟨m6, -⟩ := hK (C.right (D.left y))
  · rw [H₁.components_of_eq_one _ (h8.trans m6), ← m3]
    exact components_congr h9 (m4.symm.trans (G₁.components_of_eq_one _ m6))
  · rw [H₂.components_of_eq_one _ (h9.trans m6), ← m4]
    exact (components_congr h8 (m3.symm.trans (G₂.components_of_eq_one _ m6))).symm

end Pieces

variable [T2Space M] [MeasurableSpace M₂₃] [BorelSpace M₂₃] [T2Space M₂₃] [MeasurableSpace M₂]
  [BorelSpace M₂] [T2Space M₂] [MeasurableSpace M₃] [BorelSpace M₃] [T2Space M₃]
  {P₂₃ : Family F₂₃ Λ₂₃} {l₂₃ : Λ₂₃} {P₂ : Family F₂ Λ₂} {l₂ : Λ₂} {P₃ : Family F₃ Λ₃} {l₃ : Λ₃}

/-- **The order of two necks does not matter.**  The data `P` are joined in the first neck, and
their right half is joined in the second one.  The data `P'` are joined in the second neck, and
their left half is joined in the first one.  If the three pieces are the same, and the metrics by
which the necks become longer fit together, then `P` and `P'` are the same at connections. -/
theorem AreNested.coincidesAt (h : AreNested A B C D)
    (hA : F₁₂.toMetricBundle.IsIdentification (F.stretch G₂).toMetricBundle A.left)
    (hB : F₁.toMetricBundle.IsIdentification (F₁₂.stretch H₁).toMetricBundle B.left)
    (hB' : F₂.toMetricBundle.IsIdentification (F₁₂.stretch H₁).toMetricBundle B.right)
    (hC' : F₂₃.toMetricBundle.IsIdentification (F.stretch G₁).toMetricBundle C.right)
    (hD : F₂.toMetricBundle.IsIdentification (F₂₃.stretch H₂).toMetricBundle D.left)
    (hD' : F₃.toMetricBundle.IsIdentification (F₂₃.stretch H₂).toMetricBundle D.right)
    -- the metrics by which the necks become longer
    {K₁ : (T.stretch G₁).Stretch} {K₂ : (T.stretch G₂).Stretch} {K₁₂ : (T₁₂.stretch H₁).Stretch}
    {K₂₃ : (T₂₃.stretch H₂).Stretch} (hK₁ : ∀ x ∈ A.left.source, K₁.toFun (A.left x) = K₁₂.toFun x)
    (hK₁' : ∀ x ∈ A.right.source, K₁.toFun (A.right x) = 1)
    (hK₂ : ∀ x ∈ C.left.source, K₂.toFun (C.left x) = 1)
    (hK₂' : ∀ x ∈ C.right.source, K₂.toFun (C.right x) = K₂₃.toFun x)
    (hK : ∀ y, G₁.toFun y = 1 ∧ K₁.toFun y = 1 ∨ G₂.toFun y = 1 ∧ K₂.toFun y = 1)
    {X : Set M} {hX : IsCompact X} {hG₁ : ∀ x ∉ X, G₁.toFun x = 1} {hG₂ : ∀ x ∉ X, G₂.toFun x = 1}
    {X₁₂ : Set M₁₂} {hX₁₂ : IsCompact X₁₂} {hH₁ : ∀ x ∉ X₁₂, H₁.toFun x = 1}
    {X₂₃ : Set M₂₃} {hX₂₃ : IsCompact X₂₃} {hH₂ : ∀ x ∉ X₂₃, H₂.toFun x = 1}
    (h₁ : C.IsJoinedTimes K₁ (P.stretch hX hG₁) l P₁ l₁ P₂₃ l₂₃)
    (h₂₃ : D.IsJoinedTimes K₂₃ (P₂₃.stretch hX₂₃ hH₂) l₂₃ P₂ l₂ P₃ l₃)
    (h₂ : A.IsJoinedTimes K₂ (P'.stretch hX hG₂) l' P₁₂ l₁₂ P₃ l₃)
    (h₁₂ : B.IsJoinedTimes K₁₂ (P₁₂.stretch hX₁₂ hH₁) l₁₂ P₁ l₁ P₂ l₂)
    -- the piece in the middle is a cylinder near both necks
    {κ η η' : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F₂.Ends N ε} {f : η → κ} {f' : η' → κ}
    (hs₂ : IsEndTime (fun k => (W.toEnd (f k)).toEnd) s₂)
    (ht₂ : IsEndTime (fun k => (W.toEnd (f' k)).toEnd) t₂) {e : ℝ} (he : 0 ≤ e) (hea : e < a)
    (heb : e < b) (hP₂ : P₂.IsCylindricalAfter W e) : P.CoincidesAt l P' l' := by
  obtain ⟨q₁, hP, c₁, -, hc₁, k₁, k₁'⟩ := h₁.exists_isTimes
  obtain ⟨q₂, hP', d₁, -, hd₁, k₂, k₂'⟩ := h₂.exists_isTimes
  obtain ⟨q₁₂, hP₁₂, c₂, -, hc₂, k₃, k₃'⟩ := h₁₂.exists_isTimes
  obtain ⟨q₂₃, hP₂₃, d₂, -, hd₂, k₄, k₄'⟩ := h₂₃.exists_isTimes
  obtain ⟨c, hc, hc₁, hc₂, hec⟩ : ∃ c < a, c₁ ≤ c ∧ c₂ ≤ c ∧ e ≤ c :=
    ⟨max (max c₁ c₂) e, max_lt (max_lt hc₁ hc₂) hea, by simp, by simp, by simp⟩
  obtain ⟨d, hd, hd₁, hd₂, hed⟩ : ∃ d < b, d₁ ≤ d ∧ d₂ ≤ d ∧ e ≤ d :=
    ⟨max (max d₁ d₂) e, max_lt (max_lt hd₁ hd₂) heb, by simp, by simp, by simp⟩
  have key (y : M) : (P.metric l).toFun y = (P'.metric l').toFun y ∧
      ∀ Z, F.IsConnection Z → P.term l Z y = P'.term l' Z y := by
    rcases le_total (C.time y) 0 with hy | hy
    · exact eq_first h hP hP' hP₁₂ hA hK₁ (k₂.mono hd₁) hB hK₂ (k₁.mono hc₁) (k₃.mono hc₂)
        (he.trans hed) hc hd hy
    rcases le_total 0 (A.time y) with hy' | hy'
    · obtain ⟨h1, h2⟩ := eq_first h.swap hP' hP hP₂₃ hC' hK₂' (k₁'.mono hc₁) hD' hK₁'
        (k₂'.mono hd₁) (k₄'.mono hd₂) (he.trans hec) hd hc (neg_nonpos.2 hy')
      exact ⟨h1.symm, fun Z hZ => (h2 Z hZ).symm⟩
    obtain ⟨w, hw, rfl⟩ : ∃ w ∈ C.right.source, C.right w = y := by
      have h1 := C.isNeckHalf_right.target_eq.superset ((neg_nonpos.2 hy).trans_lt C.pos)
      exact ⟨_, C.right.map_target h1, C.right.right_inv h1⟩
    have h1 : -A.time (C.right w) = -D.time w := h.swap.time_eq hw
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ D.left.source, D.left x = w := by
      have h2 := D.isNeckHalf_left.target_eq.superset (show D.time w < b by linarith [D.pos])
      exact ⟨_, D.left.map_target h2, D.left.right_inv h2⟩
    have h2 := D.isNeckHalf_left.apply_eq x (D.isNeckHalf_left.source_eq.subset hx)
    have h3 := C.isNeckHalf_right.apply_eq _ (C.isNeckHalf_right.source_eq.subset hw)
    exact eq_middle h hP hP' hP₁₂ hA hK₁ (k₂.mono hd₁) hP₂₃ hB' hC' hD hK₂' hK (k₁'.mono hc₁)
      (k₃'.mono hc₂) (k₄.mono hd₂) hs₂ ht₂ he hec hed hc hd hP₂ (by linarith)
      (by linarith [h.time_right x hx])
  exact ⟨MetricFrame.Stretch.ext (funext fun y => (key y).1),
    fun Z hZ => funext fun y => (key y).2 Z hZ⟩

end FurtherProofs.Orbifold.LongNeck
