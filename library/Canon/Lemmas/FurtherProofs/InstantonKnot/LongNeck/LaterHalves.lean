/-
Data on the halves of a long neck between later ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Exhausting
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedSlicewise
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LaterNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LaterPieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LengthenedData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FieldSplitting

/-!
# Data on the halves of a neck between later ends

A family on a manifold with a long neck is joined from families on the halves, up to the last parts
of the halves.  Between later ends the neck is shorter, and there the families are the same on the
whole halves.  On the neck they are those of the slices.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.IsSliceHalfAt`: the data on the left half.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsHalfAt.isHalfProblem`: the halves of the shorter neck.
* `FurtherProofs.InstantonKnot.LongNeck.IsSliceHalfAt.isSlicewise`: the data on the neck.
* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.exists_later`: **the shorter neck**.
* `FurtherProofs.InstantonKnot.LongNeck.isSplitting_of_isSliceHalfAt`: the linearised equations
  split in the limit.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R]
  {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {s t : L → ℝ} {s' t' : R → ℝ} {r r' c : ℝ}
  {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  {P : Family F Λ} {l : Λ} {P' : Family F' Λ'} {l' : Λ'}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}

/-- **The half of a shorter neck.** -/
theorem IsHalfAt.isHalfProblem [Subsingleton Λ] {X : LongNeck T' s T'' s' T (r + c)}
    (h : X.IsHalfAt c P l P' l') {Y : LongNeck T' t T'' t' T r} (hY : ∀ x, Y.left x = X.left x)
    (hF : F'.toMetricBundle.IsIdentification F.toMetricBundle Y.left) (ht : IsLaterTime c s t)
    {π : Λ →L[ℝ] Λ'} (hπ : π l = l') {ϖ : Unit →L[ℝ] Unit} :
    Y.IsHalfProblem (P.problem fun _ _ => ()) (P'.problem fun _ _ => ()) π ϖ := by
  have hr := Y.pos
  have h1 {x : L} (hx : t x < 2 * r) : s x < 2 * (r + c) - c := by
    rcases le_total c (s x) with h2 | h2
    · linarith [ht.eq_sub x h2]
    · linarith
  have h2 (x : L) : max 0 (t x) = max c (s x) - c := by
    rcases le_total c (s x) with h3 | h3
    · rw [ht.eq_sub x h3, max_eq_right h3, max_eq_right (sub_nonneg.2 h3)]
    · rw [max_eq_left (ht.nonpos x h3), max_eq_left h3, sub_self]
  refine ⟨hF, fun m x hx => ?_, fun m A A' x hA hA' hx hAA' => ?_, fun _ _ _ _ _ _ => rfl⟩ <;>
    obtain rfl := Subsingleton.elim l m <;> rw [hY, hπ]
  · exact h.metric_eq (h1 hx)
  · exact h.term_eq hA hA' (h1 hx) fun y hy => hY y ▸ hAA' y (by rw [h2, h2, hy])

section Half

variable {δ : η → ℝ} {ε : κ → ℝ}

/-- On the left half the data are those of `P'`, up to its last part of the length `c`.  On the neck
the metric of `P'` is that of the slices, and so is its term after the time `c`. -/
structure IsSliceHalfAt (X : LongNeck T' s T'' s' T r)
    (W' : F'.Ends (Sum.elim K N) (Sum.elim δ ε)) (c : ℝ) (P : Family F Λ) (l : Λ)
    (P' : Family F' Λ') (l' : Λ') : Prop extends X.IsHalfAt c P l P' l' where
  metric_eq_one {x : L} : 0 < W'.time x → (P'.metric l').toFun x = 1
  isSliceTermAfter (k : η) : (W'.toEnd (.inl k)).IsSliceTermAfter (P'.term l') c

variable {W' : F'.Ends (Sum.elim K N) (Sum.elim δ ε)} {X : LongNeck T' s T'' s' T r}
  (h : X.IsSliceHalfAt W' c P l P' l')
include h

/-- **On the neck the data are those of the slices.** -/
theorem IsSliceHalfAt.isSlicewise [SigmaCompactSpace M] [T2Space M] [Subsingleton Λ'] (hc : 0 ≤ c)
    (ht : IsEndTime (fun k => ((W'.late hc).toEnd (.inl k)).toEnd) t)
    {Y : LongNeck T' t T'' t' T r'} {π : Λ →L[ℝ] Λ'} {ϖ : Unit →L[ℝ] Unit}
    (hY : Y.IsHalfProblem (P.problem fun _ _ => ()) (P'.problem fun _ _ => ()) π ϖ) :
    (P'.problem (Φ := Unit) fun _ _ => ()).IsSlicewise t := by
  have h1 (x : L) (hx : -1 < t x) : ∃ k, ∃ p : ℝ × (K k).Slice, c < δ k * p.1 ∧
      (W'.endAt (.inl k)).map p = x := by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (not_not.1 fun h1 => hx.ne' (ht.eq_neg_one x h1))
    have h2 := (W'.mem_target_late hc (.inl k)).1 hk
    refine ⟨k, _, ?_, (W'.endAt (.inl k)).map.right_inv h2.1⟩
    have h3 := (W'.endAt (.inl k)).map.map_target h2.1
    have h4 := W'.time_map (.inl k) (((W'.endAt (.inl k)).mem_source_map _).1 h3)
    rw [(W'.endAt (.inl k)).map.right_inv h2.1] at h4
    exact h2.2.trans_eq h4
  refine ⟨fun m x hx => ?_, fun m A B x hA hB hAB => ?_⟩ <;> obtain rfl := Subsingleton.elim l' m
  · obtain ⟨k, p, hp, rfl⟩ := h1 x (by linarith)
    exact h.metric_eq_one ((hc.trans_lt hp).trans_eq (W'.time_map (.inl k) (hc.trans_lt hp)).symm)
  · rcases lt_or_ge (t x) (2 * r') with hx | hx
    · exact (Subsingleton.elim (π l) l') ▸ hY.term_congr l hA hB hx hAB
    · obtain ⟨k, ⟨τ, y⟩, hp, rfl⟩ := h1 x (by linarith [Y.pos])
      have h2 (z : (K k).Slice) : t ((W'.endAt (.inl k)).map (τ, z)) =
          PropertyP.lateTime (δ k * (τ - δ k * c) - 1) := by
        have h3 : δ k * δ k = 1 := W'.sign_mul_self (.inl k)
        have h4 := ht.apply_map k (τ - δ k * c, z) <|
          (((W'.late hc).endAt (.inl k)).mem_source_map _).2 <| by
            show 0 < δ k * (τ - δ k * c)
            linear_combination hp + c * h3
        exact (congrArg (fun τ => t ((W'.endAt (.inl k)).map (τ, z)))
          (sub_add_cancel τ (δ k * c)).symm).trans h4
      have h3 : (W'.toEnd (.inl k)).slice A τ = (W'.toEnd (.inl k)).slice B τ := funext fun z =>
        congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ)
          (hAB ((W'.endAt (.inl k)).map (τ, z)) (congrArg (max 0) ((h2 z).trans (h2 y).symm)))
      exact (h.isSliceTermAfter k A hA τ y hp).trans
        ((congrArg (fun a => liftForm ((K k).term.toFun a y)) h3).trans
          (h.isSliceTermAfter k B hB τ y hp).symm)

end Half

variable [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I₁ L] [SigmaCompactSpace L] [T2Space L] [BoundarylessManifold I₂ R]
  [SigmaCompactSpace R] [T2Space R] {F'' : QuaternionBundle T''} {κ' : Type*}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ} {X : LongNeck T' s T'' s' T r}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}

/-- **The shorter neck between later ends.**  It is cut at nearly the same place. -/
theorem JoinsEnds.exists_later (hX : X.JoinsEnds F W' W'') (hc : 0 < c) (hr' : 0 < r')
    (hr : r' + c = r) (ht : IsEndTime (fun k => ((W'.late hc.le).toEnd (.inl k)).toEnd) t)
    (ht' : IsEndTime (fun k => ((W''.late hc.le).toEnd (.inl k)).toEnd) t') :
    ∃ Y : LongNeck T' t T'' t' T r', (∀ x, Y.left x = X.left x) ∧ (∀ x, Y.right x = X.right x) ∧
      Y.JoinsEnds F (W'.late hc.le) (W''.late hc.le) ∧
      (∀ {P : Family F Unit} {P' : Family F' Unit}, X.IsHalfAt c P () P' () →
        Y.IsHalfProblem (P.problem fun _ _ => ()) (P'.problem fun _ _ => ()) 0
          (0 : Unit →L[ℝ] Unit)) ∧
      (∀ {P : Family F Unit} {P'' : Family F'' Unit}, X.swap.IsHalfAt c P () P'' () →
        Y.swap.IsHalfProblem (P.problem fun _ _ => ()) (P''.problem fun _ _ => ()) 0
          (0 : Unit →L[ℝ] Unit)) ∧
      (c ≤ r' → ∀ {hF' : F'.imaginaryForms.IsIdentification F.imaginaryForms X.left}
        {hF'' : F''.imaginaryForms.IsIdentification F.imaginaryForms X.right}
        {hY' : F'.imaginaryForms.IsIdentification F.imaginaryForms Y.left}
        {hY'' : F''.imaginaryForms.IsIdentification F.imaginaryForms Y.right},
        (X.pieces (ImaginaryForm 4) hF' hF'').IsClose (Y.pieces (ImaginaryForm 4) hY' hY'')
          (2 * (2 * (neckSlope * (c / r')) + neckSlope / r + neckSlope / r'))) := by
  subst hr
  have h1 := hX.isEndTime_left.isLaterTime hc ht
  have h2 := hX.isEndTime_right.isLaterTime hc ht'
  have hY := hX.later hr' hc ht ht'
  refine ⟨X.later hr' hc.le h1 h2 ht.toIsNeckTime ht'.toIsNeckTime, fun _ => rfl, fun _ => rfl, hY,
    fun h => h.isHalfProblem (fun _ => rfl) hY.isIdentification_left h1 (Subsingleton.elim _ _),
    fun h => ?_, fun hcr => isClose_pieces_of_isLaterTime hc.le hcr rfl h1 h2 (fun _ _ => rfl)
      fun _ _ => rfl⟩
  exact h.isHalfProblem (X := X.swap) (Y := (X.later _ _ _ _ _ _).swap) (fun _ => rfl)
    hY.isIdentification_right h2 (Subsingleton.elim _ _)

omit [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L]
  [BorelSpace L] [BoundarylessManifold I₁ L] [SigmaCompactSpace L] [T2Space L] in
/-- The points of the neck are on the ends. -/
private theorem _root_.FurtherProofs.InstantonKnot.IsEndTime.time_pos {δ : η → ℝ}
    {W' : F'.Ends (Sum.elim K N) (Sum.elim δ ε)}
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s) {x : L} (hx : -1 < s x) :
    0 < W'.time x := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 (not_not.1 fun h1 => hx.ne' (hs.eq_neg_one x h1))
  have h1 := ((W'.endAt (.inl k)).mem_source_map _).1 ((W'.endAt (.inl k)).map.map_target hk)
  exact h1.trans_eq ((W'.time_map (.inl k) h1).symm.trans
    (congrArg W'.time ((W'.endAt (.inl k)).map.right_inv hk)))

section Longer

variable (hX : X.JoinsEnds F W' W'') (S : Slab r) {a : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
  (hS : c ≤ S.lower) (hS' : S.upper ≤ 2 * r - c) {Q : Family F Λ'} {m : Λ'}
  (hQ : ∀ y, (Q.metric m).toFun y = (X.longer S a).toFun y * (P.metric l).toFun y)
  (hQ' : ∀ A, F.IsConnection A → Q.term m A = P.term l A) {C : Set M} (hC : IsCompact C)
  (hG : ∀ y ∉ C, (X.longer S a).toFun y = 1)
include hc hS hS' hQ hQ'

omit [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I₂ R] [SigmaCompactSpace R] [T2Space R]
  [BoundarylessManifold I₁ L] in
/-- **The left half** of a neck which becomes longer. -/
theorem IsSliceHalfAt.lengthened_left {Λ₁ : Type*} [NormedAddCommGroup Λ₁] [NormedSpace ℝ Λ₁]
    {P' : Family F' Λ₁} {l' : Λ₁} (h : X.IsSliceHalfAt W' c P l P' l') :
    (hX.lengthened S ha).IsSliceHalfAt W' c (Q.stretch hC hG) m P' l' :=
  ⟨h.toIsHalfAt.lengthened_left hX S ha hc hS hS' hQ hQ' hC hG (fun _ hx => h.metric_eq_one
    (hX.isEndTime_left.time_pos (by linarith))) h.isSliceTermAfter, h.metric_eq_one,
      h.isSliceTermAfter⟩

omit [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L]
  [BorelSpace L] [BoundarylessManifold I₁ L] [SigmaCompactSpace L] [T2Space L]
  [BoundarylessManifold I₂ R] in
/-- **The right half** of a neck which becomes longer. -/
theorem IsSliceHalfAt.lengthened_right {Λ₂ : Type*} [NormedAddCommGroup Λ₂] [NormedSpace ℝ Λ₂]
    {P'' : Family F'' Λ₂} {l'' : Λ₂} (h : X.swap.IsSliceHalfAt W'' c P l P'' l'') :
    (hX.lengthened S ha).swap.IsSliceHalfAt W'' c (Q.stretch hC hG) m P'' l'' :=
  ⟨h.toIsHalfAt.lengthened_right hX S ha hc hS hS' hQ hQ' hC hG (fun _ hx => h.metric_eq_one
    (hX.isEndTime_right.time_pos (by linarith))) h.isSliceTermAfter, h.metric_eq_one,
      h.isSliceTermAfter⟩

end Longer

/-- Times before the last part of a shorter neck. -/
private theorem lt_of_isLaterTime {L : Type*} {u v : L → ℝ} (h : IsLaterTime c u v) (hc : 0 < c)
    (hr : c < r) {x : L} (hx : v x < 7 / 4 * (r - c)) : u x < 7 / 4 * r := by
  rcases le_total c (u x) with h1 | h1
  · linarith [h.eq_sub x h1]
  · linarith

/-- **The linearised equations split in the limit** as the neck becomes longer. -/
theorem isSplitting_of_isSliceHalfAt {ι : Type*} {l : Filter ι} {T : ι → MetricFrame I M 4}
    {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
    {P : ∀ i, Family (F i) Unit} {P' : Family F' Unit} {P'' : Family F'' Unit}
    (hr : Tendsto r l atTop) (hX : ∀ i, (X i).JoinsEnds (F i) W' W'') (hc : 0 < c)
    (hcr : ∀ i, c < r i) (h' : ∀ i, (X i).IsSliceHalfAt W' c (P i) () P' ())
    (h'' : ∀ i, (X i).swap.IsSliceHalfAt W'' c (P i) () P'' ())
    (hC : ∀ i, ∃ C, (F i).imaginaryForms.IsEmbedded C) (hC' : ∃ C, F'.imaginaryForms.IsEmbedded C)
    (hC'' : ∃ C, F''.imaginaryForms.IsEmbedded C) {A : M → FormSpace} {A' : L → FormSpace}
    {A'' : R → FormSpace} (hA : ∀ i, (F i).theory.IsField A) (hA' : F'.theory.IsField A')
    (hA'' : F''.theory.IsField A'')
    (hAA' : ∀ i x, s x < 7 / 4 * r i → A ((X i).left x) = A' x)
    (hAA'' : ∀ i x, s' x < 7 / 4 * r i → A ((X i).right x) = A'' x)
    {hL : ∀ i, F'.imaginaryForms.IsIdentification (F i).imaginaryForms (X i).left}
    {hR : ∀ i, F''.imaginaryForms.IsIdentification (F i).imaginaryForms (X i).right} :
    IsSplitting l (fun i => (X i).pieces (ImaginaryForm 4) (hL i) (hR i))
      (fun i => (P i).operator () A) ((P'.operator () A').prodMap (P''.operator () A'')) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact fun ε _ => .of_forall hι.elim
  obtain ⟨t, ht⟩ := (W'.late hc.le).isEndSystem.exists_isEndTime .inl
  obtain ⟨t', ht'⟩ := (W''.late hc.le).isEndSystem.exists_isEndTime .inl
  have h0 (i) := (hX i).exists_later hc (r' := r i - c) (sub_pos.2 (hcr i)) (sub_add_cancel _ _)
    ht ht'
  choose Y hYl hYr hY hP' hP'' hYX using h0
  have hr' : Tendsto (fun i => r i - c) l atTop := tendsto_atTop_add_const_right l (-c) hr
  have hp' (i) := hP' i (h' i).toIsHalfAt
  have hp'' (i) := hP'' i (h'' i).toIsHalfAt
  have h1 := (hX i₀).isEndTime_left.isLaterTime hc ht
  have h2 := (hX i₀).isEndTime_right.isLaterTime hc ht'
  refine IsSplitting.of_isClose (isSplitting_operator hp' hp'' hr'
      ((h' i₀).isSlicewise hc.le ht (hp' i₀)) ((h'' i₀).isSlicewise hc.le ht' (hp'' i₀)) hC hC' hC''
      (.of_forall hA) hA' hA'' tendsto_const_nhds tendsto_const_nhds (.of_forall fun i x hx =>
        (congrArg A (hYl i x)).trans (hAA' i x (lt_of_isLaterTime h1 hc (hcr i) hx)))
      (.of_forall fun i x hx =>
        (congrArg A (hYr i x)).trans (hAA'' i x (lt_of_isLaterTime h2 hc (hcr i) hx))))
    (isExhausting_pieces _ Y hr' ht.toIsNeckTime.contMDiff.continuous.measurable
      ht'.toIsNeckTime.contMDiff.continuous.measurable _ _) fun ε hε => ?_
  have h3 : Tendsto (fun i => 2 * (2 * (neckSlope * (c / (r i - c))) + neckSlope / r i +
      neckSlope / (r i - c))) l (𝓝 (2 * (2 * (neckSlope * 0) + 0 + 0))) :=
    (((((hr'.const_div_atTop c).const_mul _).const_mul _).add (hr.const_div_atTop _)).add
      (hr'.const_div_atTop _)).const_mul _
  rw [mul_zero, mul_zero, add_zero, add_zero, mul_zero] at h3
  filter_upwards [h3.eventually_le_const hε, hr'.eventually_ge_atTop c] with i h4 h5
  have h5 := hYX i h5 (hF' := hL i) (hF'' := hR i)
    (hY' := (hp' i).isIdentification_imaginaryForms)
    (hY'' := (hp'' i).isIdentification_imaginaryForms)
  have h6 {a b : ℝ} (h : a ≤ _ * b) (hb : 0 ≤ b) : a ≤ ε * b :=
    h.trans (mul_le_mul_of_nonneg_right h4 hb)
  exact ⟨fun u => h6 (h5.1 u) (norm_nonneg u), fun u => h6 (h5.2 u) (norm_nonneg u),
    fun u => h6 (h5.3 u) (norm_nonneg u), fun u => h6 (h5.4 u) (norm_nonneg u)⟩

end FurtherProofs.InstantonKnot.LongNeck
