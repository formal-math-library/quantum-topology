/-
Families of metrics and perturbations on an orbifold which are joined in longer and longer necks.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.CylindricalData
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.FormerData
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JoinedData
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Lengthened
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.RegularEnds
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.StretchedFamilies

/-!
# Joined families over orbifolds

Cylindrical families of metrics and perturbations are given on both halves of a four-manifold with a
long neck.  For each metric for which the neck is longer they are joined to a family on the whole.
All these families are over one base: they are given in the frames of the first metric, and they
have the same late perturbation on the ends.

## Main result

* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.exists_joined`
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.InstantonKnot (Slab)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] {T : MetricFrame I M 4}
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s s₀ : L → ℝ} {s' s₀' : R → ℝ} {r c : ℝ}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {Λ Λ' Λ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] {P : Family F Λ} {l : Λ}
  {X : LongNeck T' s₀ T'' s₀' T r}

/-- Problems with the same metrics and the same terms at connections are equal on a half. -/
private theorem IsHalfProblem.congr [I.Boundaryless] [I₁.Boundaryless] {P₁ : Family F Λ}
    {Φ Φ' : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ']
    [NormedSpace ℝ Φ'] {C : Λ → (M → FormSpace) → Φ} {Q : Problem F'.theory Λ' Φ'} {π : Λ →L[ℝ] Λ'}
    {ϖ : Φ →L[ℝ] Φ'}
    (h : X.IsHalfProblem (P.problem C) Q π ϖ) (hP : ∀ l, P₁.CoincidesAt l P l) :
    X.IsHalfProblem (P₁.problem C) Q π ϖ where
  isIdentification := h.isIdentification
  metric_eq l _ hx := (congrFun (congrArg _ (hP l).1) _).trans (h.metric_eq l hx)
  term_eq l _ _ _ hA hA' hx hAA' := (congrFun ((hP l).2 _ hA) _).trans (h.term_eq l hA hA' hx hAA')
  condition_eq := h.condition_eq

variable [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L] [BorelSpace L] {P' : Family F' Λ'}
  {l' : Λ'}

/-- The metric on the left half is constant on the neck. -/
private theorem IsHalfAt.metric_eq_one (h : X.IsHalfAt c P l P' l') {δ : η → ℝ}
    {W' : F'.Ends (Sum.elim K N) (Sum.elim δ ε)}
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s₀) (hc : c < r)
    (h1 : ∀ x, 0 < W'.time x → (P'.metric l').toFun x = 1) {y : M} (hy : X.time y ≤ 0)
    (hy' : -r < X.time y) : (P.metric l).toFun y = 1 := by
  obtain ⟨h2, h3⟩ := X.apply_left_symm (y := y) (hy.trans_lt X.pos)
  rw [← X.left.right_inv h2, h.metric_eq (by linarith)]
  obtain ⟨k, hk⟩ := mem_iUnion.1 (by_contra fun h4 => by linarith [hs.eq_neg_one _ h4])
  exact h1 _ (W'.isEndSystem.iUnion_target.subset (mem_iUnion.2 ⟨.inl k, hk⟩))

variable [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R]
  {P'' : Family F'' Λ''} {l'' : Λ''} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}

/-- The metric of joined data is constant on the neck. -/
private theorem IsJoinedAt.metric_eq_one (h : X.IsJoinedAt P l P' l' P'' l'')
    (hX : X.JoinsEnds F W' W'') (h1' : ∀ x, 0 < W'.time x → (P'.metric l').toFun x = 1)
    (h1'' : ∀ x, 0 < W''.time x → (P''.metric l'').toFun x = 1) {y : M}
    (hy : X.time y ∈ Ioo (-r) r) : (P.metric l).toFun y = 1 := by
  obtain ⟨c, -, hc, h2, h3⟩ := h
  rcases le_total (X.time y) 0 with h4 | h4
  · exact h2.metric_eq_one hX.isEndTime_left hc h1' h4 hy.1
  · exact h3.metric_eq_one hX.isEndTime_right hc h1'' (neg_nonpos.2 h4) (neg_lt_neg hy.2)

/-- The metric of joined data is constant on the other ends. -/
theorem IsJoinedAt.metric_eq_one_of_time_pos (h : X.IsJoinedAt P l P' l' P'' l'')
    (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W)
    (h1' : ∀ x, 0 < W'.time x → (P'.metric l').toFun x = 1)
    (h1'' : ∀ x, 0 < W''.time x → (P''.metric l'').toFun x = 1) {y : M} (hy : 0 < W.time y) :
    (P.metric l).toFun y = 1 := by
  obtain ⟨c, -, hc, h2, h3⟩ := h
  obtain ⟨k | k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hy
  · have hp : 0 < ε k * p.1 := ((W.endAt (.inl k)).mem_source_map p).1 hp
    refine (congrArg (P.metric l).toFun (hW.apply_left k p hp)).trans ((h2.metric_eq ?_).trans
      (h1' _ (hp.trans_eq (W'.time_map (.inr k) hp).symm)))
    linarith [hX.isEndTime_left.apply_inr k hp, X.pos]
  · have hp : 0 < ε' k * p.1 := ((W.endAt (.inr k)).mem_source_map p).1 hp
    refine (congrArg (P.metric l).toFun (hW.apply_right k p hp)).trans ((h3.metric_eq ?_).trans
      (h1'' _ (hp.trans_eq (W''.time_map (.inr k) hp).symm)))
    linarith [hX.isEndTime_right.apply_inr k hp, X.pos]

variable [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] [J.Boundaryless] [Finite η]
  [Finite κ] [Finite κ'] [∀ k, ConnectedSpace (K k).Slice] [T2Space L] [T2Space R]

/-- Families on the halves of a neck of the length `r` are joined between later ends. -/
private theorem JoinsEnds.exists_family_of_eq (hX : X.JoinsEnds F W' W'')
    (hW : X.HasOuterEnds W' W'' W) {r' : ℝ} (hr : 2 ≤ r') (hc : 0 < c) (hr' : r' + c = r)
    (hs : IsEndTime (fun k => ((W'.late hc.le).toEnd (.inl k)).toEnd) s)
    (hs' : IsEndTime (fun k => ((W''.late hc.le).toEnd (.inl k)).toEnd) s')
    (h' : P'.IsCylindricalAfter W' c) (h'' : P''.IsCylindricalAfter W'' c) :
    ∃ (P : Family F (Λ' × Λ'')) (Y : LongNeck T' s T'' s' T r'),
      (∀ x, Y.left x = X.left x) ∧ (∀ x, Y.right x = X.right x) ∧
      Y.JoinsEnds F (W'.late hc.le) (W''.late hc.le) ∧
      Y.HasOuterEnds (W'.late hc.le) (W''.late hc.le) (W.late hc.le) ∧ P.IsCylindrical W ∧
      (∀ R₁, P'.IsSlicedAfter W' 0 R₁ → P''.IsSlicedAfter W'' 0 R₁ → P.IsSlicedAfter W 0 R₁) ∧
      (∀ {C}, P'.IsWithin {x | s x < r' + 1 → X.left x ∈ C} →
        P''.IsWithin {x | s' x < r' + 1 → X.right x ∈ C} → P.IsWithin C) ∧
      ∀ P₁ : Family F (Λ' × Λ''), (∀ l, P₁.CoincidesAt l P l) →
        Y.IsGluedProblem (P₁.problem fun _ _ => (0 : Unit × Unit))
          (P'.problem fun _ _ => (0 : Unit)) (P''.problem fun _ _ => (0 : Unit)) ∧
        ∀ l' l'', X.IsJoinedAt P₁ (l', l'') P' l' P'' l'' := by
  subst hr'
  obtain ⟨P, h1, h2, h3, hC⟩ := hX.exists_family hW hr hc hs hs' h' h''
  refine ⟨P, _, fun _ => rfl, fun _ => rfl, hX.later (two_pos.trans_le hr) hc hs hs',
    hW.later _ _ _ _ _ _, h2.isCylindrical.of_late hc.le, h3, hC, fun P₁ hP₁ => ?_⟩
  have h4 : IsGluedProblem _ (P₁.problem _) _ _ := ⟨h1.left.congr hP₁, h1.right.congr hP₁⟩
  exact ⟨h4, fun l' l'' => h4.isJoinedAt⟩

variable [T2Space M] {Q : Perturbation F} {R₀ R₁ a : ℝ}

/-- **Joined families.**  Cylindrical families on the halves are joined in all late necks to a
family on the whole, with the given fixed term. -/
theorem JoinsEnds.exists_joined (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W)
    (S : Slab r) (hR₀ : 0 < R₀) (hQ : ∀ x ∈ Q.support, R₀ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
    (hQ₁ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R₁) (hc : 0 < c)
    (hs : IsEndTime (fun k => ((W'.late hc.le).toEnd (.inl k)).toEnd) s)
    (hs' : IsEndTime (fun k => ((W''.late hc.le).toEnd (.inl k)).toEnd) s')
    (h' : P'.IsCylindricalAfter W' c) (h'' : P''.IsCylindricalAfter W'' c)
    (h1' : ∀ l x, 0 < W'.time x → (P'.metric l).toFun x = 1)
    (h1'' : ∀ l x, 0 < W''.time x → (P''.metric l).toFun x = 1) (ha : 0 ≤ a)
    (har : c + 2 ≤ r + a / 2) :
    ∃ (P : Family F (Λ' × Λ'')) (r' : ℝ)
      (Y : LongNeck T' s T'' s' (T.stretch (X.longer S a)) r'), r' = r + a / 2 - c ∧
        P.IsOver W Q ∧ (∀ l x, 0 < W.time x → (P.metric l).toFun x = 1) ∧
        (∀ R₂, P'.IsSlicedAfter W' 0 R₂ → P''.IsSlicedAfter W'' 0 R₂ → ∀ l,
          (P.metric l, P.term l) ∈ W.cylindricalData R₂) ∧
        (∀ {C}, P'.IsWithin {x | s x < r' + 1 → (hX.lengthened S ha).left x ∈ C} →
          P''.IsWithin {x | s' x < r' + 1 → (hX.lengthened S ha).right x ∈ C} →
            Q.IsWithin C → P.IsWithin C) ∧
        (∀ x, Y.left x = (hX.lengthened S ha).left x) ∧
        (∀ x, Y.right x = (hX.lengthened S ha).right x) ∧
        Y.JoinsEnds (F.stretch (X.longer S a)) (W'.late hc.le) (W''.late hc.le) ∧
        Y.HasOuterEnds (W'.late hc.le) (W''.late hc.le)
          ((W.stretch le_rfl (hX.longer_eq_one_of_time_pos S ha hW)).late hc.le) ∧
        ∀ {C : Set M} (hC : IsCompact C) (hG : ∀ y ∉ C, (X.longer S a).toFun y = 1),
          Y.IsGluedProblem ((P.stretch hC hG).problem fun _ _ => (0 : Unit × Unit))
            (P'.problem fun _ _ => (0 : Unit)) (P''.problem fun _ _ => (0 : Unit)) ∧
          ∀ l' l'', (hX.lengthened S ha).IsJoinedAt (P.stretch hC hG) (l', l'') P' l' P'' l'' := by
  have hG := hX.longer_eq_one_of_time_pos S ha hW
  have hX₁ := hX.joinsEnds_lengthened S ha
  have hW₁ := hX.hasOuterEnds_lengthened S ha hW
  obtain ⟨P₁, Y, hl, hr, hY, hY', h1, h2, hC, h3⟩ := hX₁.exists_family_of_eq hW₁
    (r' := r + a / 2 - c) (by linarith) hc (sub_add_cancel _ _) hs hs' h' h''
  have h0 := (h3 P₁ fun l => ⟨rfl, fun _ _ => rfl⟩).2
  -- the family in the given frames
  obtain ⟨P₂, h4, h5, h6, hC'⟩ := h1.exists_former fun l x => by
    by_cases hx : X.time x + r ∈ Ioo S.lower S.upper
    · rw [(h0 l.1 l.2).metric_eq_one hX₁ (h1' _) (h1'' _), one_mul]
      · exact (X.isNeckTime.posDef_slowed _ _ x).isStraight
      · have h7 : 0 < S.flow a (X.time x + r) :=
          (S.left a).lt_toFun le_rfl (S.nonneg.trans_lt hx.1)
        have h8 : S.flow a (X.time x + r) < S.upper + a :=
          ((S.left a).strictMono hx.2).trans_eq (S.flow_of_ge ha le_rfl)
        exact ⟨neg_lt_sub_iff_lt_add.2 (lt_add_of_pos_right _ h7), sub_lt_iff_lt_add.2
          (h8.trans_le (by linarith [S.le]))⟩
    · rw [X.longer_eq_one S ha hx, mul_one]
      exact h1.isStraight l x
  have h7 (l) {x} (hx : 0 < W.time x) : (P₂.metric l).toFun x = 1 := by
    rw [h5, hG x hx, mul_one]
    exact (h0 l.1 l.2).metric_eq_one_of_time_pos hX₁ hW₁ (h1' _) (h1'' _)
      (hx.trans_eq (sub_zero _).symm)
  -- the given fixed term
  obtain ⟨P, hP, h8, -, hC''⟩ := h4.exists_isOver_support_subset (R := R₀) (fun {x} hx => by
    filter_upwards [(isOpen_lt continuous_const W.isEndSystem.contMDiff.continuous).mem_nhds
      (hR₀.trans_le hx)] with y hy l using h7 l hy) hQ hQl hQ₁
  refine ⟨P, _, Y, rfl, hP, fun l x hx => (h8 l).1 ▸ h7 l hx, fun R₂ hs₁ hs₂ l => ?_,
    fun h h' => hC'' _ (hC' _ (hC h h')), hl, hr, hY, hY', fun hC hG' => h3 _ fun l =>
      ⟨MetricFrame.Stretch.ext (funext fun x => ?_), fun A hA => ?_⟩⟩
  · obtain ⟨η₁, Ω, t, N₁, J₁, h9, -, h10⟩ := h2 R₂ hs₁ hs₂ l
    exact (h8 l).1.symm ▸ QuaternionBundle.Ends.mem_cylindricalData_congr
      (z := (P₂.metric l, P₂.term l)) ⟨η₁, Ω, t, N₁, J₁, h9.of_stretch (h5 l),
        funext (h6 l) ▸ h10.of_stretch⟩ (h8 l).2
  · show (P.metric l).toFun x * ((X.longer S a).toFun x)⁻¹ = _
    rw [(h8 l).1, h5, Matrix.mul_nonsing_inv_cancel_right _ _ ((X.longer S a).det_pos x).ne'.isUnit]
  · rw [← (X.longer S a).components_components_inv A] at hA ⊢
    rw [P.term_stretch hC hG', (h8 l).2 _ ((F.isConnection_components _).1 hA), h6]

end FurtherProofs.Orbifold.LongNeck
