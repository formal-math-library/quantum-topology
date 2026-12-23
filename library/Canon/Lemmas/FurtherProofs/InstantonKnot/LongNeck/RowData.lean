/-
Data on three pieces which are joined in two necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.CylindricalAfter
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.FourthNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.JoinedData
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LaterNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Lengthened

/-!
# Data on three pieces

Three pieces are joined in two long necks.  Metrics and perturbations which are joined first in one
of the necks are also joined first in the other one.  If one of the necks becomes longer, nothing
changes on the piece at the end of the other one.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsRow.isHalfAt_longer`: one of the necks becomes longer.
* `FurtherProofs.InstantonKnot.LongNeck.IsRow.isHalfAt`: **the order does not matter**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

section Times

variable {η κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {t : M → ℝ} {f : η → κ}
  (ht : IsEndTime (fun k => (W.toEnd (f k)).toEnd) t) {c d e : ℝ} (he : 0 ≤ e) (hc : e ≤ c)
include ht

include he hc in
/-- What is before a time on the ends is before this time for the other end times. -/
private theorem max_eq_of_time_le {x : M} (hx : W.time x ≤ e) : max c (t x) = c := by
  refine max_eq_left ?_
  by_cases h : x ∈ ⋃ k, (W.toEnd (f k)).toEnd.map.target
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    rw [ht.eq_of_mem hk]
    refine (PropertyP.monotone_lateTime (by linarith : _ ≤ e + 2)).trans ?_
    rw [PropertyP.lateTime_of_ge (by linarith)]
    linarith
  · linarith [ht.eq_neg_one x h]

/-- The time is constant on the slices of the ends. -/
private theorem time_eq_time {k : κ} {σ : ℝ} (hσ : 0 < ε k * σ) (x y : (N k).Slice) :
    t ((W.endAt k).map (σ, x)) = t ((W.endAt k).map (σ, y)) := by
  have h1 (z : (N k).Slice) := (W.endAt k).map.map_source (((W.endAt k).mem_source_map (σ, z)).2 hσ)
  by_cases h2 : ∃ j, f j = k
  · obtain ⟨j, rfl⟩ := h2
    rw [ht.eq_of_mem (h1 x), ht.eq_of_mem (h1 y), W.time_map _ hσ, W.time_map _ hσ]
  · have h3 (z : (N k).Slice) : t ((W.endAt k).map (σ, z)) = -1 := ht.eq_neg_one _ fun h4 => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h4
      exact disjoint_left.1 (W.isEndSystem.disjoint fun h => h2 ⟨j, h⟩) hj (h1 z)
    rw [h3, h3]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

include he hc in
/-- The term at a point only depends on the connection at the same times. -/
theorem IsEndTime.term_eq_of_times {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {P : Family F Λ} {l : Λ} {A B : M → FormSpace} (hP : P.IsCylindricalAfter W e) (hd : e ≤ d)
    {η' : Type*} {f' : η' → κ} {s : M → ℝ} (hs : IsEndTime (fun k => (W.toEnd (f' k)).toEnd) s)
    (hA : F.IsConnection A) (hB : F.IsConnection B) {x : M}
    (hAB : ∀ y, max c (t y) = max c (t x) → max d (s y) = max d (s x) → A y = B y) :
    P.term l A x = P.term l B x := by
  rcases le_or_gt (W.time x) e with hx | hx
  · exact hP.term_eq hA hB hx fun y hy => hAB y
      ((max_eq_of_time_le ht he hc hy).trans (max_eq_of_time_le ht he hc hx).symm)
      ((max_eq_of_time_le hs he hd hy).trans (max_eq_of_time_le hs he hd hx).symm)
  · obtain ⟨k, ⟨σ, y⟩, hy, rfl⟩ := W.isEndSystem.exists_map_eq (he.trans_lt hx)
    have hσ : 0 < ε k * σ := ((W.endAt k).mem_source_map _).1 hy
    have hσ' : e < ε k * σ := hx.trans_eq (W.time_map k hσ)
    have h1 : (W.toEnd k).slice A σ = (W.toEnd k).slice B σ := funext fun z =>
      congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ)
        (hAB ((W.endAt k).map (σ, z)) (congrArg (max c) (time_eq_time ht hσ z y))
          (congrArg (max d) (time_eq_time hs hσ z y)))
    refine (hP.term_map hA he hσ' y).trans (Eq.trans ?_ (hP.term_map hB he hσ' y).symm)
    rw [h1]

end Times

namespace LongNeck.IsRow

variable
  {M₁₂ : Type*} [TopologicalSpace M₁₂] [ChartedSpace H M₁₂] [IsManifold I ∞ M₁₂]
  {M₂₃ : Type*} [TopologicalSpace M₂₃] [ChartedSpace H M₂₃] [IsManifold I ∞ M₂₃]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I ∞ M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I ∞ M₂]
  {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace H M₃] [IsManifold I ∞ M₃]
  {T₁₂ : MetricFrame I M₁₂ 4} {T₂₃ : MetricFrame I M₂₃ 4}
  {T₁ : MetricFrame I M₁ 4} {T₂ : MetricFrame I M₂ 4} {T₃ : MetricFrame I M₃ 4}
  {F₁₂ : QuaternionBundle T₁₂} {F₂₃ : QuaternionBundle T₂₃}
  {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂} {F₃ : QuaternionBundle T₃}
  {u : M₁₂ → ℝ} {v : M₂₃ → ℝ} {s₁ : M₁ → ℝ} {s₂ t₂ : M₂ → ℝ} {s₃ : M₃ → ℝ} {a b : ℝ}
  {A : LongNeck T₁₂ u T₃ s₃ T b} {B : LongNeck T₁ s₁ T₂ s₂ T₁₂ a}
  {C : LongNeck T₁ s₁ T₂₃ v T a} {D : LongNeck T₂ t₂ T₃ s₃ T₂₃ b} (h : IsRow A B C D)
include h

/-- The row seen from the other side. -/
theorem swap : IsRow C.swap D.swap A.swap B.swap where
  left_left := h.right_right
  right_right := h.left_left
  time_left := h.time_right
  time_right := h.time_left
  left_right x hx hx' := (h.left_right x hx' hx).symm

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {Λ Λ₁₂ Λ₂₃ Λ₁ Λ₂ Λ₃ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Λ₁₂] [NormedSpace ℝ Λ₁₂] [NormedAddCommGroup Λ₂₃] [NormedSpace ℝ Λ₂₃]
  [NormedAddCommGroup Λ₁] [NormedSpace ℝ Λ₁] [NormedAddCommGroup Λ₂] [NormedSpace ℝ Λ₂]
  [NormedAddCommGroup Λ₃] [NormedSpace ℝ Λ₃] {P : Family F Λ} {l : Λ} {c d : ℝ}

section Third

variable [MeasurableSpace M₂₃] [BorelSpace M₂₃] [MeasurableSpace M₃] [BorelSpace M₃] [T2Space M₃]
  [SigmaCompactSpace M₃] {P₂₃ : Family F₂₃ Λ₂₃} {l₂₃ : Λ₂₃} {P₃ : Family F₃ Λ₃} {l₃ : Λ₃}

/-- The data on the third piece. -/
private theorem data_third (hA' : F₃.toMetricBundle.IsIdentification F.toMetricBundle A.right)
    (h1 : A.swap.IsHalfAt d P l P₃ l₃) (h3 : D.swap.IsHalfAt d P₂₃ l₂₃ P₃ l₃) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hdb : d < b) {x : M₃} (hx : s₃ x < 2 * b - d) :
    (P.metric l).toFun (C.right (D.right x)) = (P₂₃.metric l₂₃).toFun (D.right x) ∧
      ∀ Z Y, F.IsConnection Z → F₂₃.IsConnection Y →
        (∀ w, max c (v w) = max c (v (D.right x)) → Z (C.right w) = Y w) →
          P.term l Z (C.right (D.right x)) = P₂₃.term l₂₃ Y (D.right x) := by
  have hb := A.pos
  have hD {x : M₃} (hx : max d (s₃ x) < 2 * b) : x ∈ D.right.source :=
    D.isNeckHalf_right.source_eq.ge ((le_max_right _ _).trans_lt hx)
  have h6 : max d (s₃ x) < 2 * b := max_lt (by linarith) (by linarith)
  obtain ⟨h4, h5⟩ := h.right_right x (hD h6)
  refine ⟨?_, fun Z Y hZ hY hZY => ?_⟩
  · rw [h5]
    exact (h1.metric_eq hx).trans (h3.metric_eq hx).symm
  · obtain ⟨Y₃, hY₃, hZY₃⟩ := exists_isConnection (X := A.swap) hA' hZ h6
    rw [h5]
    refine (h1.term_eq hZ hY₃ hx fun y hy => hZY₃ y ((le_max_right _ _).trans hy.le)).trans
      (h3.term_eq hY hY₃ hx fun y hy => ?_).symm
    obtain ⟨h7, h8⟩ := h.right_right y (hD (hy.trans_lt h6))
    refine (hZY _ ?_).symm.trans ((congrArg Z h8).trans (hZY₃ y ((le_max_right _ _).trans hy.le)))
    exact (max_eq_left (h7.trans hc)).trans (max_eq_left (h4.trans hc)).symm

end Third

variable [MeasurableSpace M₁₂] [BorelSpace M₁₂] {P₁₂ : Family F₁₂ Λ₁₂} {l₁₂ : Λ₁₂}

section First

variable [MeasurableSpace M₁] [BorelSpace M₁] [T2Space M₁₂] [SigmaCompactSpace M₁₂]
  {P₁ : Family F₁ Λ₁} {l₁ : Λ₁}

/-- The data on the first piece. -/
private theorem isHalfAt_first
    (hA : F₁₂.toMetricBundle.IsIdentification F.toMetricBundle A.left)
    (h1 : A.IsHalfAt d P l P₁₂ l₁₂) (h2 : B.IsHalfAt c P₁₂ l₁₂ P₁ l₁) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hca : c < a) (hdb : d < b) : C.IsHalfAt c P l P₁ l₁ := by
  have hB {x : M₁} (hx : s₁ x < 2 * a) : x ∈ B.left.source := B.isNeckHalf_left.source_eq.ge hx
  refine ⟨fun {x} hx => ?_, fun {Z Z₁ x} hZ hZ₁ hx hZZ₁ => ?_⟩
  · obtain ⟨h3, h4⟩ := h.left_left x (hB (by linarith))
    rw [← h4, h1.metric_eq (by linarith), h2.metric_eq hx]
  · obtain ⟨h3, h4⟩ := h.left_left x (hB (by linarith))
    obtain ⟨Y, hY, hZY⟩ := exists_isConnection hA hZ (c := d) (by linarith)
    rw [← h4, h1.term_eq hZ hY (by linarith) fun z hz => hZY z ?_]
    · refine h2.term_eq hY hZ₁ hx fun y hy => ?_
      have h5 : s₁ y < 2 * a :=
        (le_max_right _ _).trans_lt (hy.trans_lt (max_lt (by linarith) (by linarith)))
      obtain ⟨h6, h7⟩ := h.left_left y (hB h5)
      rw [← hZY _ (h6.trans hd), h7, hZZ₁ y hy]
    · rw [max_eq_left (h3.trans hd)] at hz
      exact (le_max_right _ _).trans hz.le

end First

section Second

variable [MeasurableSpace M₂₃] [BorelSpace M₂₃] [MeasurableSpace M₂] [BorelSpace M₂] [T2Space M₂]
  [SigmaCompactSpace M₂] [T2Space M₁₂] [SigmaCompactSpace M₁₂] {P₂₃ : Family F₂₃ Λ₂₃} {l₂₃ : Λ₂₃}
  {P₂ : Family F₂ Λ₂} {l₂ : Λ₂} {κ η η' : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F₂.Ends N ε} {f : η → κ} {f' : η' → κ} {e : ℝ}

/-- The data on the second piece. -/
private theorem data_second (hA : F₁₂.toMetricBundle.IsIdentification F.toMetricBundle A.left)
    (hB : F₂.toMetricBundle.IsIdentification F₁₂.toMetricBundle B.right)
    (hD : F₂.toMetricBundle.IsIdentification F₂₃.toMetricBundle D.left)
    (ht : IsEndTime (fun k => (W.toEnd (f k)).toEnd) t₂)
    (hs : IsEndTime (fun k => (W.toEnd (f' k)).toEnd) s₂)
    (h1 : A.IsHalfAt d P l P₁₂ l₁₂) (h2 : B.swap.IsHalfAt c P₁₂ l₁₂ P₂ l₂)
    (h3 : D.IsHalfAt d P₂₃ l₂₃ P₂ l₂) (hP₂ : P₂.IsCylindricalAfter W e) (he : 0 ≤ e) (hc : e ≤ c)
    (hd : e ≤ d) (hca : c < a) (hdb : d < b) {x : M₂} (hx : t₂ x < 2 * b - d)
    (hx' : v (D.left x) < 2 * a - c) :
    (P.metric l).toFun (C.right (D.left x)) = (P₂₃.metric l₂₃).toFun (D.left x) ∧
      ∀ Z Y, F.IsConnection Z → F₂₃.IsConnection Y →
        (∀ w, max c (v w) = max c (v (D.left x)) → Z (C.right w) = Y w) →
          P.term l Z (C.right (D.left x)) = P₂₃.term l₂₃ Y (D.left x) := by
  have hs' {x : M₂} (hx : max c (s₂ x) < 2 * a) : x ∈ B.right.source :=
    B.isNeckHalf_right.source_eq.ge ((le_max_right _ _).trans_lt hx)
  have ht' {x : M₂} (hx : max d (t₂ x) < 2 * b) : x ∈ D.left.source :=
    D.isNeckHalf_left.source_eq.ge ((le_max_right _ _).trans_lt hx)
  have m1 : max d (t₂ x) < 2 * b := max_lt (by linarith) (by linarith)
  have e1 := h.time_right x (ht' m1)
  rw [e1] at hx' ⊢
  have m2 : max c (s₂ x) < 2 * a := max_lt (by linarith) (by linarith)
  have e2 := h.time_left x (hs' m2)
  have h5 : u (B.right x) < 2 * b - d := e2 ▸ hx
  rw [← h.left_right x (hs' m2) (ht' m1)]
  refine ⟨(h1.metric_eq h5).trans ((h2.metric_eq hx').trans (h3.metric_eq hx).symm),
    fun Z Y hZ hY hZY => ?_⟩
  obtain ⟨Y₁₂, hY₁₂, k1⟩ := exists_isConnection hA hZ m1
  obtain ⟨Y₂, hY₂, k2⟩ := exists_isConnection (X := B.swap) hB hY₁₂ m2
  obtain ⟨Y₂', hY₂', k3⟩ := exists_isConnection hD hY m1
  refine (h1.term_eq hZ hY₁₂ h5 fun z hz => k1 z ?_).trans
    ((h2.term_eq hY₁₂ hY₂ hx' fun y hy => k2 y ((le_max_right _ _).trans hy.le)).trans
      ((ht.term_eq_of_times he hd hP₂ hc hs hY₂ hY₂' fun y hy hy' => ?_).trans
        (h3.term_eq hY hY₂' hx fun y hy => k3 y ((le_max_right _ _).trans hy.le)).symm))
  · rw [e2] at hz
    exact (le_max_right _ _).trans hz.le
  · have h6 : y ∈ B.right.source := hs' (hy'.trans_lt m2)
    have h7 : y ∈ D.left.source := ht' (hy.trans_lt m1)
    refine (k2 y ((le_max_right _ _).trans hy'.le)).symm.trans ((k1 _ ?_).symm.trans
      ((congrArg Z (h.left_right y h6 h7)).trans ((hZY _ ?_).trans
        (k3 y ((le_max_right _ _).trans hy.le)))))
    · exact (h.time_left y h6).trans_le ((le_max_right _ _).trans hy.le)
    · rwa [h.time_right y h7]

end Second

variable [MeasurableSpace M₃] [BorelSpace M₃] {P₃ : Family F₃ Λ₃} {l₃ : Λ₃}

/-- **One of the necks becomes longer**: the data on the first two pieces change, and those on the
third one do not. -/
theorem isHalfAt_longer (S : Slab a) (hc : 0 ≤ c) {P' : Family F Λ} {P₁₂' : Family F₁₂ Λ₁₂}
    (hP : ∀ y, (P'.metric l).toFun y = (C.longer S c).toFun y * (P.metric l).toFun y)
    (hP' : ∀ Z, F.IsConnection Z → P'.term l Z = P.term l Z)
    (hP₁₂ : ∀ y, (P₁₂'.metric l₁₂).toFun y = (B.longer S c).toFun y * (P₁₂.metric l₁₂).toFun y)
    (hP₁₂' : ∀ Z, F₁₂.IsConnection Z → P₁₂'.term l₁₂ Z = P₁₂.term l₁₂ Z)
    (hd : 0 ≤ d) (h1 : A.IsHalfAt d P l P₁₂ l₁₂) (h1' : A.swap.IsHalfAt d P l P₃ l₃) :
    A.IsHalfAt d P' l P₁₂' l₁₂ ∧ A.swap.IsHalfAt d P' l P₃ l₃ := by
  have h2 {x : M₁₂} (hx : x ∈ A.left.source) :
      (C.longer S c).toFun (A.left x) = (B.longer S c).toFun x := by
    have h3 := h.isThreePieces.time_left
    rw [longer, longer, MetricFrame.IsNeckTime.slowed_toFun, MetricFrame.IsNeckTime.slowed_toFun,
      h3 x hx, A.isNeckHalf_left.toIsIdentification.gradientSq_eq C.isNeckTime.contMDiff
        B.isNeckTime.contMDiff (δ := 1) (c := 0) (one_mul 1) hx]
    filter_upwards [A.left.open_source.mem_nhds hx] with y hy
    rw [one_mul, add_zero, ← h3 y hy]
    rfl
  have h3 {x : M₃} (hx : x ∈ A.right.source) : (C.longer S c).toFun (A.right x) = 1 := by
    have hx' : x ∈ D.right.source := by
      rwa [D.isNeckHalf_right.source_eq, ← A.isNeckHalf_right.source_eq]
    obtain ⟨h3, h4⟩ := h.right_right x hx'
    refine C.longer_eq_one S hc fun h5 => ?_
    have h6 := C.isNeckHalf_right.apply_eq (D.right x) (by linarith [C.pos])
    rw [h4] at h6
    linarith [h5.2, S.le]
  have hA {x : M₁₂} (hx : u x < 2 * b - d) : x ∈ A.left.source :=
    A.isNeckHalf_left.source_eq.ge (hx.trans_le (by linarith))
  have hA' {x : M₃} (hx : s₃ x < 2 * b - d) : x ∈ A.right.source :=
    A.isNeckHalf_right.source_eq.ge (hx.trans_le (by linarith))
  refine ⟨⟨fun hx => ?_, fun hZ hY hx hZY => ?_⟩, fun {x} hx => ?_, fun {Z Y x} hZ hY hx hZY => ?_⟩
  · rw [hP, h2 (hA hx), h1.metric_eq hx, hP₁₂]
  · rw [hP' _ hZ, hP₁₂' _ hY, h1.term_eq hZ hY hx hZY]
  · rw [hP]
    exact (congrArg₂ (· * ·) (h3 (hA' hx)) (h1'.metric_eq hx)).trans (one_mul _)
  · rw [hP' _ hZ, h1'.term_eq hZ hY hx hZY]

/-- **The order does not matter**: data on three pieces which are joined first in one neck are also
joined first in the other one. -/
theorem isHalfAt [MeasurableSpace M₂₃] [BorelSpace M₂₃] [MeasurableSpace M₁] [BorelSpace M₁]
    [MeasurableSpace M₂] [BorelSpace M₂] [T2Space M₁₂] [SigmaCompactSpace M₁₂] [T2Space M₂]
    [SigmaCompactSpace M₂] [T2Space M₃] [SigmaCompactSpace M₃] {P₂₃ : Family F₂₃ Λ₂₃} {l₂₃ : Λ₂₃}
    {P₁ : Family F₁ Λ₁} {l₁ : Λ₁} {P₂ : Family F₂ Λ₂} {l₂ : Λ₂}
    {κ η η' : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F₂.Ends N ε} {f : η → κ} {f' : η' → κ}
    {e : ℝ} (he : 0 ≤ e) (hc : e ≤ c) (hd : e ≤ d) (hca : c < a) (hdb : d < b)
    (hA : F₁₂.toMetricBundle.IsIdentification F.toMetricBundle A.left)
    (hA' : F₃.toMetricBundle.IsIdentification F.toMetricBundle A.right)
    (hB : F₂.toMetricBundle.IsIdentification F₁₂.toMetricBundle B.right)
    (hD : F₂.toMetricBundle.IsIdentification F₂₃.toMetricBundle D.left)
    (ht : IsEndTime (fun k => (W.toEnd (f k)).toEnd) t₂)
    (hs : IsEndTime (fun k => (W.toEnd (f' k)).toEnd) s₂)
    (h1 : A.IsHalfAt d P l P₁₂ l₁₂) (h1' : A.swap.IsHalfAt d P l P₃ l₃)
    (h2 : B.IsHalfAt c P₁₂ l₁₂ P₁ l₁) (h2' : B.swap.IsHalfAt c P₁₂ l₁₂ P₂ l₂)
    (h3 : D.IsHalfAt d P₂₃ l₂₃ P₂ l₂) (h3' : D.swap.IsHalfAt d P₂₃ l₂₃ P₃ l₃)
    (hP₂ : P₂.IsCylindricalAfter W e) :
    C.IsHalfAt c P l P₁ l₁ ∧ C.swap.IsHalfAt c P l P₂₃ l₂₃ := by
  have key (w : M₂₃) (hw : v w < 2 * a - c) :
      (P.metric l).toFun (C.right w) = (P₂₃.metric l₂₃).toFun w ∧
        ∀ Z Y, F.IsConnection Z → F₂₃.IsConnection Y →
          (∀ w', max c (v w') = max c (v w) → Z (C.right w') = Y w') →
            P.term l Z (C.right w) = P₂₃.term l₂₃ Y w := by
    rcases le_total (D.time w) 0 with h4 | h4
    · obtain ⟨x, hx, rfl⟩ : ∃ x, t₂ x < 2 * b - d ∧ D.left x = w := by
        have h5 : w ∈ D.left.target := D.isNeckHalf_left.target_eq.superset (h4.trans_lt D.pos)
        have h6 := D.isNeckHalf_left.apply_eq _
          (D.isNeckHalf_left.source_eq.le (D.left.map_target h5))
        rw [D.left.right_inv h5] at h6
        exact ⟨_, by linarith, D.left.right_inv h5⟩
      exact h.data_second hA hB hD ht hs h1 h2' h3 hP₂ he hc hd hca hdb hx hw
    · obtain ⟨x, hx, rfl⟩ : ∃ x, s₃ x < 2 * b - d ∧ D.right x = w := by
        have h5 : w ∈ D.right.target :=
          D.isNeckHalf_right.target_eq.superset (show -D.time w < b by linarith [D.pos])
        have h6 := D.isNeckHalf_right.apply_eq _
          (D.isNeckHalf_right.source_eq.le (D.right.map_target h5))
        rw [D.right.right_inv h5] at h6
        exact ⟨_, by linarith, D.right.right_inv h5⟩
      exact h.data_third hA' h1' h3' (he.trans hc) (he.trans hd) hdb hx
  exact ⟨h.isHalfAt_first hA h1 h2 (he.trans hc) (he.trans hd) hca hdb, fun hw => (key _ hw).1,
    fun hZ hY hw hZY => (key _ hw).2 _ _ hZ hY hZY⟩

end LongNeck.IsRow

end FurtherProofs.InstantonKnot
