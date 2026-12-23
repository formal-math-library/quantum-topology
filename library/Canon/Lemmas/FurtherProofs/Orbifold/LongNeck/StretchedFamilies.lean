/-
Families of equations on long necks which are glued from families on the halves.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Before
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CarriedSlices
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndMajorants
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.GluedProducts
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OuterFamily
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.StretchedBundle

/-!
# Families of equations on long necks

Ends of two four-orbifolds are joined in a long neck.  Cylindrical families of metrics and
perturbations on both of them are parts of a family on the whole.  It is cylindrical on the other
ends, and sliced if the given families are.

## Main results

* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.exists_perturbation`: single perturbations.
* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.exists_family`: families.
-/

open scoped Manifold ContDiff Topology
open Set Manifold
open FurtherProofs.PropertyP (FormSpace lateTime lateTime_nonpos lateTime_of_ge lateTime_pos_iff)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L] [I₁.Boundaryless] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I₂ R] [I₂.Boundaryless] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {s s₀ : L → ℝ} {s' s₀' : R → ℝ} {r a : ℝ} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}

omit [I₁.Boundaryless] in
/-- Before the start of all ends the time of some ends is negative. -/
theorem IsEndTime.neg_of_nonpos {V : F'.Ends N ε} {f : η → κ}
    (hs : IsEndTime (fun k => (V.toEnd (f k)).toEnd) s) {x : L} (hx : V.time x ≤ 0) : s x < 0 := by
  refine (hs.eq_neg_one x fun h => ?_).trans_lt (by norm_num)
  obtain ⟨k, hk⟩ := mem_iUnion.1 h
  have h1 := ((V.endAt (f k)).mem_source_map _).1 ((V.endAt (f k)).map.map_target hk)
  have h2 := V.time_map (f k) h1
  rw [(V.endAt (f k)).map.right_inv hk] at h2
  linarith

private theorem IsLaterTime.le_of_le {L : Type*} {s₀ s : L → ℝ} (hs : IsLaterTime a s₀ s)
    (hr : 0 < r) {x : L} (hx : s₀ x ≤ r + a) : s x ≤ r := by
  rcases le_total a (s₀ x) with h | h
  · linarith [hs.eq_sub x h]
  · exact (hs.nonpos x h).trans hr.le

namespace LongNeck

omit [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] in
/-- The time on the outer ends, on the left half. -/
private theorem max_time_left {X : LongNeck T' s T'' s' T r}
    {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {δ δ' : ℝ}
    {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => δ) ε)}
    {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => δ') ε')}
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s)
    (hs' : IsEndTime (fun k => (W''.toEnd (.inl k)).toEnd) s')
    (hW : ∀ (k : κ) (p : ℝ × (N k).Slice), 0 < ε k * p.1 →
      (W.endAt (.inl k)).map p = X.left ((W'.endAt (.inr k)).map p))
    (hW' : ∀ (k : κ') (p : ℝ × (N' k).Slice), 0 < ε' k * p.1 →
      (W.endAt (.inr k)).map p = X.right ((W''.endAt (.inr k)).map p))
    {σ : L → ℝ} (hσ : IsEndTime (fun k => (W'.toEnd (.inr k)).toEnd) σ) {x : L}
    (hx : s x < 2 * r) : max 3 (W.time (X.left x)) = max 0 (σ x) + 3 := by
  have h1 (k : κ) (p : ℝ × (N k).Slice) (hp : 0 < ε k * p.1) :
      max 3 (W.time (X.left ((W'.endAt (.inr k)).map p))) =
        max 0 (σ ((W'.endAt (.inr k)).map p)) + 3 := by
    have h2 : W.time (X.left ((W'.endAt (.inr k)).map p)) = ε k * p.1 :=
      (congrArg W.time (hW k p hp).symm).trans (W.time_map (.inl k) hp)
    have h3 : σ ((W'.endAt (.inr k)).map p) = lateTime (ε k * p.1 - 1) :=
      hσ.apply_map k p (((W'.endAt (.inr k)).mem_source_map p).2 hp)
    rw [h2, h3]
    rcases le_or_gt (ε k * p.1) 3 with h | h
    · rw [max_eq_left h, max_eq_left (lateTime_nonpos (by linarith)), zero_add]
    · rw [max_eq_right h.le, max_eq_right (lateTime_pos_iff.2 (by linarith)).le,
        lateTime_of_ge (by linarith)]
      ring
  by_cases h4 : ∃ k, ∃ p : ℝ × (N k).Slice, 0 < ε k * p.1 ∧ (W'.endAt (.inr k)).map p = x
  · obtain ⟨k, p, hp, rfl⟩ := h4
    exact h1 k p hp
  have h5 : W.time (X.left x) ≤ 3 := by
    by_contra! h
    obtain ⟨k | k, p, hp, h5⟩ := W.isEndSystem.exists_map_eq (three_pos.trans h)
    · have hp' : 0 < ε k * p.1 := ((W.endAt (.inl k)).mem_source_map p).1 hp
      refine h4 ⟨k, p, hp', X.left.injOn ?_ (X.isNeckHalf_left.source_eq.symm ▸ hx)
        ((hW k p hp').symm.trans h5)⟩
      rw [X.isNeckHalf_left.source_eq]
      exact (hs.apply_inr k hp').trans_lt (by linarith [X.pos])
    · have hp' : 0 < ε' k * p.1 := ((W.endAt (.inr k)).mem_source_map p).1 hp
      have h6 := hs'.apply_inr k hp'
      have h7 := X.isNeckHalf_right.apply_eq _ (h6.trans_lt (by linarith [X.pos]))
      rw [← hW' k p hp', h6] at h7
      have h8 := X.isNeckHalf_left.apply_eq x hx
      have h9 : X.time ((W.endAt (.inr k)).map p) = X.time (X.left x) := congrArg X.time h5
      linarith
  have h6 : σ x = -1 := hσ.eq_neg_one x fun h => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    have hp := (W'.endAt (.inr k)).map.map_target hk
    exact h4 ⟨k, _, ((W'.endAt (.inr k)).mem_source_map _).1 hp,
      (W'.endAt (.inr k)).map.right_inv hk⟩
  rw [max_eq_left h5, h6]
  norm_num

omit [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] in
/-- The terms on the halves of the shorter neck are those on the halves of the longer one. -/
theorem agreesOnHalf_of_isLaterTime {X : LongNeck T' s₀ T'' s₀' T (r + a)}
    (hs : IsLaterTime a s₀ s) (hr : 0 < r) {Q : (M → FormSpace) → M → FormSpace}
    {Q' : (L → FormSpace) → L → FormSpace}
    (h : ∀ {A A' x}, F.IsConnection A → F'.IsConnection A' → s x < 2 * r →
      (∀ y, max 0 (s y) = max 0 (s x) → A (X.left y) = A' y) → Q A (X.left x) = Q' A' x) :
    X.AgreesOnHalf F F' Q Q' := by
  intro A A' hA hA' hAA' x hx
  have h1 := hs.le_of_le hr hx
  refine h hA hA' (by linarith) fun y hy => hAA' y ?_
  have h2 : s y ≤ r := (le_max_right _ _).trans (hy.trans_le (max_le hr.le h1))
  rcases le_total a (s₀ y) with h3 | h3
  · linarith [hs.eq_sub y h3]
  · linarith

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E₁]
  [BorelSpace E₁] [MeasurableSpace L] [BorelSpace L] [MeasurableSpace E₂] [BorelSpace E₂]
  [MeasurableSpace R] [BorelSpace R] [Finite κ] [Finite κ'] [T2Space L] [T2Space R] {Λ' Λ'' : Type*}
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']
  {P' : Family F' Λ'} {P'' : Family F'' Λ''}

/-- Families which are cylindrical from the start of the ends on. -/
private theorem JoinsEnds.exists_family_aux [Finite η] {X : LongNeck T' s T'' s' T r}
    {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
    {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
    {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} (hX : X.JoinsEnds F W' W'')
    (hW : X.HasOuterEnds W' W'' W) (hr : 2 ≤ r) (h' : P'.IsCylindricalAfter W' 0)
    (h'' : P''.IsCylindricalAfter W'' 0) :
    ∃ P : Family F (Λ' × Λ''), X.IsGluedPerturbation P.fixedTerm h'.endwise.fixedTerm
        h''.endwise.fixedTerm ∧
      P.fixedTerm.majorant.bound = P'.fixedTerm.majorant.bound + P''.fixedTerm.majorant.bound ∧
      X.IsGluedProblem (P.problem fun _ _ => (0 : Unit × Unit)) (P'.problem fun _ _ => (0 : Unit))
        (P''.problem fun _ _ => (0 : Unit)) ∧ P.IsCylindricalAfter W 3 ∧
      ∀ {C}, P'.IsWithin {x | s x < r + 1 → X.left x ∈ C} →
        P''.IsWithin {x | s' x < r + 1 → X.right x ∈ C} → P.IsWithin C := by
  obtain ⟨σ, hσ⟩ := W'.isEndSystem.exists_isEndTime (.inr : κ → η ⊕ κ)
  obtain ⟨σ', hσ'⟩ := W''.isEndSystem.exists_isEndTime (.inr : κ' → η ⊕ κ')
  have hl := h''.isLocalOver_endwise hX.isEndTime_right
  obtain ⟨P, hP, hPb, hP', hc, hP'', hC⟩ := X.exists_family (P' := h'.endwise)
    (P'' := h''.endwise) hr
    hX.isIdentification_left hX.isIdentification_right
    (fun x hx => hX.isEndTime_left.neg_of_nonpos (h'.time_le hx))
    (fun x hx => hX.isEndTime_right.neg_of_nonpos (h''.time_le hx))
    (h'.isLocalOver_endwise hX.isEndTime_left) hl
    (hX.isCarriedBy (fun k => h'.isCylindricalAfter_endwise.isSliceTermAfter (.inl k))
      (fun k => h''.isCylindricalAfter_endwise.isSliceTermAfter (.inl k)) hl.fixedTerm)
  have h3 {x} (hx : s x < 2 * r) := max_time_left hX.isEndTime_left hX.isEndTime_right
    hW.apply_left hW.apply_right hσ hx
  have h4 {x} (hx : s' x < 2 * r) := max_time_left (X := X.swap) (W := W.swap) hX.isEndTime_right
    hX.isEndTime_left hW.apply_right hW.apply_left hσ' hx
  have h5 := hP'' (π := fun y => max 3 (W.time y))
    ⟨fun hx hz h => (h3 (by linarith)).trans ((congrArg (· + 3) h).trans (h3 (by linarith)).symm),
      fun hx hz h => (h4 (by linarith)).trans ((congrArg (· + 3) h).trans (h4 (by linarith)).symm)⟩
    (h'.isLocalOver_endwise hσ) (h''.isLocalOver_endwise hσ')
  have h6 (y) (hy : y ∈ P.core) : W.time y ≤ 3 := by
    obtain ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ := hc.subset hy
    · have h6 := h'.time_le hx
      refine max_eq_left_iff.1 ((h3 ?_).trans ?_)
      · linarith [hX.isEndTime_left.neg_of_nonpos h6, X.pos]
      · rw [max_eq_left (hσ.neg_of_nonpos h6).le, zero_add]
    · have h6 := h''.time_le hx
      refine max_eq_left_iff.1 ((h4 ?_).trans ?_)
      · linarith [hX.isEndTime_right.neg_of_nonpos h6, X.pos]
      · rw [max_eq_left (hσ'.neg_of_nonpos h6).le, zero_add]
  exact ⟨P, hP, hPb, hP', ⟨hP'.forall_metric h'.isStraight h''.isStraight, fun hy => h6 _ hy,
    hP'.isSliceTermAfter hX hW zero_le_three h6
      (fun k A hA t y ht => h'.term_map hA le_rfl (three_pos.trans ht) y)
      fun k A hA t y ht => h''.term_map hA le_rfl (three_pos.trans ht) y, h5.fixedTerm,
    h5.localTerm⟩, fun h h₁ => hC (h'.isWithin_endwise h) (h''.isWithin_endwise h₁)⟩

/-- **Perturbations on the halves** of a neck are parts of one perturbation, whose averages have the
sum of their bounds. -/
theorem JoinsEnds.exists_perturbation [J.Boundaryless] [Finite η]
    {X : LongNeck T' s₀ T'' s₀' T (r + a)}
    {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
    {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
    {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} (hX : X.JoinsEnds F W' W'')
    (hW : X.HasOuterEnds W' W'' W) (hr : 2 ≤ r) (ha : 0 < a) {P' : Perturbation F'}
    {P'' : Perturbation F''} (h' : (P'.family Λ').IsCylindricalAfter W' a)
    (h'' : (P''.family Λ'').IsCylindricalAfter W'' a) :
    ∃ P : Perturbation F, X.AgreesOnHalf F F' P.toFun P'.toFun ∧
      X.swap.AgreesOnHalf F F'' P.toFun P''.toFun ∧
      P.majorant.bound = P'.majorant.bound + P''.majorant.bound ∧
      (P.family Unit).IsCylindrical (W.late ha.le) := by
  have hr₀ := two_pos.trans_le hr
  obtain ⟨s, hs⟩ := (W'.late ha.le).isEndSystem.exists_isEndTime (.inl : η → η ⊕ κ)
  obtain ⟨s', hs'⟩ := (W''.late ha.le).isEndSystem.exists_isEndTime (.inl : η → η ⊕ κ')
  have hL := hX.isEndTime_left.isLaterTime ha hs
  have hR := hX.isEndTime_right.isLaterTime ha hs'
  obtain ⟨P, h1, h2, -, h3, -⟩ := (hX.later hr₀ ha hs hs').exists_family_aux
    (hW.later hr₀ ha.le hL hR hs.toIsNeckTime hs'.toIsNeckTime) hr (h'.late ha.le) (h''.late ha.le)
  set Y := X.later hr₀ ha.le hL hR hs.toIsNeckTime hs'.toIsNeckTime
  obtain ⟨R₁, hR₁, -⟩ := h3.isCylindrical.exists_isLocalOver
  exact ⟨P.fixedTerm, agreesOnHalf_of_isLaterTime hL hr₀ fun hA hA' hx =>
      h1.isCarriedBy_left.toFun_eq hA hA' (Y.isNeckHalf_left.source_eq.superset hx),
    agreesOnHalf_of_isLaterTime (X := X.swap) hR hr₀ fun hA hA' hx =>
      h1.isCarriedBy_right.toFun_eq hA hA' (Y.isNeckHalf_right.source_eq.superset hx), h2,
    fun _ _ => .one, h3.isCylindrical.isAdapted, R₁, hR₁, Empty.rec⟩

/-- **Families on the halves** of a neck are parts of one family. -/
theorem JoinsEnds.exists_family [J.Boundaryless] {η : Type} [Finite η] {K : η → SliceDatum J}
    [∀ k, ConnectedSpace (K k).Slice] {X : LongNeck T' s₀ T'' s₀' T (r + a)}
    {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
    {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
    {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} (hX : X.JoinsEnds F W' W'')
    (hW : X.HasOuterEnds W' W'' W) (hr : 2 ≤ r) (ha : 0 < a)
    (hs : IsEndTime (fun k => ((W'.late ha.le).toEnd (.inl k)).toEnd) s)
    (hs' : IsEndTime (fun k => ((W''.late ha.le).toEnd (.inl k)).toEnd) s')
    (h' : P'.IsCylindricalAfter W' a) (h'' : P''.IsCylindricalAfter W'' a) :
    ∃ P : Family F (Λ' × Λ''),
      (X.later (two_pos.trans_le hr) ha.le (hX.isEndTime_left.isLaterTime ha hs)
        (hX.isEndTime_right.isLaterTime ha hs') hs.toIsNeckTime hs'.toIsNeckTime).IsGluedProblem
          (P.problem fun _ _ => (0 : Unit × Unit)) (P'.problem fun _ _ => (0 : Unit))
            (P''.problem fun _ _ => (0 : Unit)) ∧
      P.IsCylindricalAfter (W.late ha.le) 3 ∧ (∀ R₁, P'.IsSlicedAfter W' 0 R₁ →
        P''.IsSlicedAfter W'' 0 R₁ → P.IsSlicedAfter W 0 R₁) ∧
      ∀ {C}, P'.IsWithin {x | s x < r + 1 → X.left x ∈ C} →
        P''.IsWithin {x | s' x < r + 1 → X.right x ∈ C} → P.IsWithin C := by
  have hr₀ := two_pos.trans_le hr
  have hL := hX.isEndTime_left.isLaterTime ha hs
  have hR := hX.isEndTime_right.isLaterTime ha hs'
  obtain ⟨P, h1, -, h2, h3, hC⟩ := (hX.later hr₀ ha hs hs').exists_family_aux
    (hW.later hr₀ ha.le hL hR hs.toIsNeckTime hs'.toIsNeckTime) hr (h'.late ha.le) (h''.late ha.le)
  set Y := X.later hr₀ ha.le hL hR hs.toIsNeckTime hs'.toIsNeckTime
  refine ⟨P, h2, h3, fun R₁ h4 h5 l => ?_, hC⟩
  obtain ⟨η', Ω', t', N', J', h6, h7, h8⟩ := h4 l.1
  obtain ⟨η'', Ω'', t'', N'', J'', h6', h7', h8'⟩ := h5 l.2
  obtain ⟨ι, Ω, t, P₀, J₀, h9, h10, -⟩ := hX.exists_isProductSystem hW (G := P.metric l)
    (fun x hx => h2.left.metric_eq l (by linarith [hL.le_of_le hr₀ hx]))
    (fun x hx => h2.right.metric_eq l (by linarith [hR.le_of_le hr₀ hx])) h6 h6'
  exact ⟨ι, Ω, t, P₀, J₀, h9, h10
    (agreesOnHalf_of_isLaterTime hL hr₀ fun hA hA' hx =>
      h1.isCarriedBy_left.toFun_eq hA hA' (Y.isNeckHalf_left.source_eq.superset hx))
    (agreesOnHalf_of_isLaterTime (X := X.swap) hR hr₀ fun hA hA' hx =>
      h1.isCarriedBy_right.toFun_eq hA hA' (Y.isNeckHalf_right.source_eq.superset hx)) h7 h7', h10
    (agreesOnHalf_of_isLaterTime hL hr₀ fun hA hA' hx => h2.left.term_eq l hA hA' hx)
    (agreesOnHalf_of_isLaterTime (X := X.swap) hR hr₀ fun hA hA' hx => h2.right.term_eq l hA hA' hx)
      h8 h8'⟩

end LongNeck

end FurtherProofs.Orbifold
