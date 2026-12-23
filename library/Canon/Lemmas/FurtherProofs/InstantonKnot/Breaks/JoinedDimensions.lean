/-
The dimensions of solutions on two long necks, for data which are joined from those on the pieces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.DoubleDimensions
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.JoinedData
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LaterNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RegularEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.StretchedBundle

/-!
# Joined data on two long necks

Three four-manifolds are joined in a row by two long necks, and so are the metrics and perturbations
on them.  If they are those of the pieces only off the first parts of the necks, which have a given
length, the least dimensions of solutions still have sums.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.eventually_hasDimensionsFrom_of_isHalfAt`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Late

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W W' : F.Ends N ε} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {P : Family F Λ}

/-- Cylindrical families are so for later ends. -/
theorem Family.IsCylindrical.late (h : P.IsCylindrical W) {R : ℝ} (hR : 0 ≤ R) :
    P.IsCylindrical (W.late hR) where
  posDef := h.posDef
  isAdapted := by
    obtain ⟨R₁, h1⟩ := h.isAdapted
    refine ⟨R₁, fun k A hA t y ht => h1 k A hA (t + ε k * R) y ?_⟩
    change R₁ < ε k * (t + ε k * R)
    rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
    exact lt_add_of_lt_of_nonneg ht hR
  exists_isLocalOver := by
    obtain ⟨R₁, h1, h2⟩ := h.exists_isLocalOver
    have h3 (x y : M) (hxy : max R₁ (W.time y) = max R₁ (W.time x)) :
        max (R₁ - R) ((W.late hR).time y) = max (R₁ - R) ((W.late hR).time x) := by
      rw [W.time_late, W.time_late, max_sub_sub_right, max_sub_sub_right, hxy]
    exact ⟨R₁ - R, h1.mono h3, fun m => (h2 m).mono h3⟩

/-- The dimensions of solutions do not change if the ends begin at other times. -/
theorem Family.HasDimensionsFrom.of_isShift [Finite κ] {U : Set Λ} {m : ℤ}
    (h : P.HasDimensionsFrom W U m) (hW : W.IsShift W') : P.HasDimensionsFrom W' U m :=
  fun x _ z hz => h z ⟨hz.1, (hW.withLimits_eq x).subset hz.2.1, hz.2.2⟩

end Late

section Neck

variable {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] [MeasurableSpace L]
  [BorelSpace L] {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I ∞ R]
  [MeasurableSpace R] [BorelSpace R] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {T' : MetricFrame I L 4} {T'' : MetricFrame I R 4} {s₀ s : L → ℝ} {s₀' s' : R → ℝ} {r c : ℝ}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {Λ Λ' Λ'' : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ'']

namespace LongNeck

omit [MeasurableSpace R] [BorelSpace R] in
/-- The equations on the left half of a neck whose ends begin later. -/
private theorem isHalfProblem_of_isHalfAt {X : LongNeck T' s₀ T'' s₀' T (r + c)} {P : Family F Λ}
    {P' : Family F' Λ'} {π : Λ →L[ℝ] Λ'} (h : ∀ l, X.IsHalfAt c P l P' (π l))
    {Y : LongNeck T' s T'' s' T r} (hY : ∀ x, Y.left x = X.left x) (hs : IsLaterTime c s₀ s)
    (hI : F'.toMetricBundle.IsIdentification F.toMetricBundle Y.left) {ϖ : Unit × Unit →L[ℝ] Unit} :
    Y.IsHalfProblem (P.problem fun _ _ => (0 : Unit × Unit)) (P'.problem fun _ _ => (0 : Unit)) π
      ϖ := by
  have h1 {x : L} (hx : s x < 2 * r) : s₀ x < 2 * (r + c) - c := by
    rcases lt_or_ge (s₀ x) c with h2 | h2
    · linarith [Y.pos]
    · linarith [hs.eq_sub x h2]
  have h2 (x : L) : max 0 (s x) = max c (s₀ x) - c := by
    rcases le_total c (s₀ x) with h3 | h3
    · rw [hs.eq_sub x h3, max_eq_right h3, max_eq_right (sub_nonneg.2 h3)]
    · rw [max_eq_left (hs.nonpos x h3), max_eq_left h3, sub_self]
  refine ⟨hI, fun l x hx => hY x ▸ (h l).metric_eq (h1 hx), fun l A A' x hA hA' hx hAA' => hY x ▸
    (h l).term_eq hA hA' (h1 hx) fun y hy => hY y ▸ hAA' y ?_, fun _ _ _ _ _ _ => rfl⟩
  rw [h2, h2, hy]

/-- **A neck whose ends begin later**, for joined data. -/
private theorem exists_later {X : LongNeck T' s₀ T'' s₀' T r} {P : Family F (Λ' × Λ'')}
    {P' : Family F' Λ'} {P'' : Family F'' Λ''} (h : ∀ l, X.IsHalfAt c P l P' l.1)
    (h' : ∀ l, X.swap.IsHalfAt c P l P'' l.2) (hc : 0 < c) (hr : c < r) (hX : X.JoinsEnds F W' W'')
    (hW : X.HasOuterEnds W' W'' W)
    (hs : IsEndTime (fun k => ((W'.late hc.le).toEnd (.inl k)).toEnd) s)
    (hs' : IsEndTime (fun k => ((W''.late hc.le).toEnd (.inl k)).toEnd) s') :
    ∃ Y : LongNeck T' s T'' s' T (r - c), Y.JoinsEnds F (W'.late hc.le) (W''.late hc.le) ∧
      Y.HasOuterEnds (W'.late hc.le) (W''.late hc.le) (W.late hc.le) ∧
      Y.IsGluedProblem (P.problem fun _ _ => (0 : Unit × Unit)) (P'.problem fun _ _ => (0 : Unit))
        (P''.problem fun _ _ => (0 : Unit)) := by
  obtain ⟨ρ, rfl⟩ : ∃ ρ, r = ρ + c := ⟨r - c, (sub_add_cancel r c).symm⟩
  rw [add_sub_cancel_right]
  have hρ : 0 < ρ := by linarith
  have h1 := hX.isEndTime_left.isLaterTime hc hs
  have h2 := hX.isEndTime_right.isLaterTime hc hs'
  have h3 := hX.later hρ hc hs hs'
  exact ⟨_, h3, hW.later hρ hc.le h1 h2 hs.toIsNeckTime hs'.toIsNeckTime,
    isHalfProblem_of_isHalfAt h (fun _ => rfl) h1 h3.isIdentification_left,
    isHalfProblem_of_isHalfAt (X := X.swap) h' (fun _ => rfl) h2 h3.isIdentification_right⟩

end LongNeck

end Neck

variable {L₁ : Type*} [TopologicalSpace L₁] [ChartedSpace H L₁] [IsManifold I ∞ L₁]
  [MeasurableSpace L₁] [BorelSpace L₁] [T2Space L₁] [SigmaCompactSpace L₁]
  {L₂ : Type*} [TopologicalSpace L₂] [ChartedSpace H L₂] [IsManifold I ∞ L₂]
  [MeasurableSpace L₂] [BorelSpace L₂] [T2Space L₂] [SigmaCompactSpace L₂]
  {L₃ : Type*} [TopologicalSpace L₃] [ChartedSpace H L₃] [IsManifold I ∞ L₃]
  [MeasurableSpace L₃] [BorelSpace L₃] [T2Space L₃] [SigmaCompactSpace L₃]
  {T₁ : MetricFrame I L₁ 4} {T₂ : MetricFrame I L₂ 4} {T₃ : MetricFrame I L₃ 4} {s₁ : L₁ → ℝ}
  {s₂ : L₂ → ℝ} {s₃ : L₃ → ℝ} {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂}
  {F₃ : QuaternionBundle T₃} {η η' κ κ' : Type*} {K : η → SliceDatum J} {K' : η' → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W₁ : F₁.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W₂ : F₂.Ends (Sum.elim K' K) (Sum.elim (fun _ => 1) fun _ => -1)}
  {W₃ : F₃.Ends (Sum.elim K' N') (Sum.elim (fun _ => -1) ε')} {ι : Type*} {l : Filter ι}
  {r r' : ι → ℝ} {R : ι → Type*} [∀ i, TopologicalSpace (R i)] [∀ i, ChartedSpace H (R i)]
  [∀ i, IsManifold I ∞ (R i)] [∀ i, MeasurableSpace (R i)] [∀ i, BorelSpace (R i)]
  [∀ i, T2Space (R i)] [∀ i, SigmaCompactSpace (R i)] {T' : ∀ i, MetricFrame I (R i) 4}
  {s' : ∀ i, R i → ℝ} {F' : ∀ i, QuaternionBundle (T' i)} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, T2Space (M i)]
  [∀ i, SigmaCompactSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {X : ∀ i, LongNeck T₁ s₁ (T' i) (s' i) (T i) (r i)} {Y : ∀ i, LongNeck T₂ s₂ T₃ s₃ (T' i) (r' i)}
  {W' : ∀ i, (F' i).Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Λ₁ Λ₂ Λ₃ : Type*} [NormedAddCommGroup Λ₁]
  [NormedSpace ℝ Λ₁] [NormedAddCommGroup Λ₂] [NormedSpace ℝ Λ₂] [NormedAddCommGroup Λ₃]
  [NormedSpace ℝ Λ₃] [FiniteDimensional ℝ Λ₁] [FiniteDimensional ℝ Λ₂] [FiniteDimensional ℝ Λ₃]
  {P₁ : Family F₁ Λ₁} {P₂ : Family F₂ Λ₂} {P₃ : Family F₃ Λ₃}
  {P' : ∀ i, Family (F' i) (Λ₂ × Λ₃)} {P : ∀ i, Family (F i) (Λ₁ × Λ₂ × Λ₃)}
  [Finite η] [Finite η'] [Finite κ] [Finite κ'] [I.Boundaryless] [J.Boundaryless]

/-- **Joined data** on two long necks. -/
theorem LongNeck.eventually_hasDimensionsFrom_of_isHalfAt (hr : Tendsto r l atTop)
    (hr' : Tendsto r' l atTop) (hX : ∀ i, (X i).JoinsEnds (F i) W₁ (W' i))
    (hX' : ∀ i, (X i).HasOuterEnds W₁ (W' i) (W i)) (hY : ∀ i, (Y i).JoinsEnds (F' i) W₂ W₃)
    (hY' : ∀ i, (Y i).HasOuterEnds W₂ W₃ (W' i)) (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hK : ∀ k, (K k).IsMorse) (hK' : ∀ k, (K' k).IsMorse) (hN : ∀ k, (N k).IsMorse)
    (hN' : ∀ k, (N' k).IsMorse)
    (hL₁ : ∀ U : Set L₁, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₁.time y)
    (hL₂ : ∀ U : Set L₂, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₂.time y)
    (hL₃ : ∀ U : Set L₃, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₃.time y) {c : ℝ}
    (h₁ : P₁.IsCylindrical W₁) (h₂ : P₂.IsCylindrical W₂) (h₃ : P₃.IsCylindrical W₃)
    (hP : ∀ i l, (X i).IsHalfAt c (P i) l P₁ l.1)
    (hP' : ∀ i l, (X i).swap.IsHalfAt c (P i) l (P' i) l.2)
    (hP₂ : ∀ i l, (Y i).IsHalfAt c (P' i) l P₂ l.1)
    (hP₃ : ∀ i l, (Y i).swap.IsHalfAt c (P' i) l P₃ l.2)
    {U₁ : Set Λ₁} {U₂ : Set Λ₂} {U₃ : Set Λ₃} (hU₁ : IsCompact U₁) (hU₂ : IsCompact U₂)
    (hU₃ : IsCompact U₃) {m₁ m₂ m₃ : ℤ} (hm₁ : P₁.HasDimensionsFrom W₁ U₁ m₁)
    (hm₂ : P₂.HasDimensionsFrom W₂ U₂ m₂) (hm₃ : P₃.HasDimensionsFrom W₃ U₃ m₃) :
    ∀ᶠ i in l, (P i).HasDimensionsFrom (W i) (U₁ ×ˢ U₂ ×ˢ U₃) (m₁ + m₂ + m₃) := by
  wlog hc : 0 < c generalizing c
  · exact this (fun i l => (hP i l).mono (le_max_left c 1)) (fun i l => (hP' i l).mono
      (le_max_left c 1)) (fun i l => (hP₂ i l).mono (le_max_left c 1)) (fun i l => (hP₃ i l).mono
        (le_max_left c 1)) (lt_max_of_lt_right one_pos)
  -- necks which are long enough
  let ψ : {i // c < r i ∧ c < r' i} → ι := Subtype.val
  have hψ : ∀ᶠ i in l, c < r i ∧ c < r' i :=
    (hr.eventually_gt_atTop c).and (hr'.eventually_gt_atTop c)
  obtain ⟨t₁, ht₁⟩ := (W₁.late hc.le).isEndSystem.exists_isEndTime (.inl : η → η ⊕ κ)
  obtain ⟨t₂, ht₂⟩ := (W₂.late hc.le).isEndSystem.exists_isEndTime (.inl : η' → η' ⊕ η)
  obtain ⟨t₃, ht₃⟩ := (W₃.late hc.le).isEndSystem.exists_isEndTime (.inl : η' → η' ⊕ κ')
  choose t' ht' using fun i =>
    ((W' i).late hc.le).isEndSystem.exists_isEndTime (.inl : η → η ⊕ κ')
  choose X' hX₁ hX₂ hX₃ using fun i : {i // c < r i ∧ c < r' i} =>
    exists_later (hP (ψ i)) (hP' (ψ i)) hc i.2.1 (hX (ψ i)) (hX' (ψ i)) ht₁ (ht' (ψ i))
  choose Y' hY₁ hY₂ hY₃ using fun i : {i // c < r i ∧ c < r' i} =>
    exists_later (hP₂ (ψ i)) (hP₃ (ψ i)) hc i.2.2 (hY (ψ i)) (hY' (ψ i)) ht₂ ht₃
  have h4 : IsDoubleStretching (comap ψ l) X' Y' (W₁.late hc.le) (W₂.late hc.le) (W₃.late hc.le)
      (fun i => (W' (ψ i)).late hc.le) (fun i => (W (ψ i)).late hc.le) P₁ P₂ P₃ (fun i => P' (ψ i))
        fun i => P (ψ i) :=
    { tendsto_left := tendsto_atTop_add_const_right _ _ (hr.comp tendsto_comap)
      tendsto_right := tendsto_atTop_add_const_right _ _ (hr'.comp tendsto_comap)
      joinsEnds_left := hX₁
      joinsEnds_right := hY₁
      hasOuterEnds_left := hX₂
      hasOuterEnds_right := hY₂
      isGluedProblem_left := hX₃
      isGluedProblem_right := hY₃
      isCylindrical₁ := h₁.late hc.le
      isCylindrical₂ := h₂.late hc.le
      isCylindrical₃ := h₃.late hc.le }
  have h5 := h4.eventually_hasDimensionsFrom hE hE' hK hK' hN hN'
    ((W₁.isShift_late hc.le).exists_time_pos hL₁) ((W₂.isShift_late hc.le).exists_time_pos hL₂)
    ((W₃.isShift_late hc.le).exists_time_pos hL₃) hU₁ hU₂ hU₃
    (hm₁.of_isShift (W₁.isShift_late hc.le)) (hm₂.of_isShift (W₂.isShift_late hc.le))
    (hm₃.of_isShift (W₃.isShift_late hc.le))
  filter_upwards [eventually_comap.1 h5, hψ] with i h6 hi
  exact (h6 ⟨i, hi⟩ rfl).of_isShift ((W i).isShift_late hc.le).symm

end FurtherProofs.InstantonKnot
