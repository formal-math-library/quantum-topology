/-
Families on orbifolds which are joined in longer and longer necks.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JoinedFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LaterPieces
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.UnionCuts

/-!
# Families on orbifolds joined in longer and longer necks

The metric on the neck of a four-orbifold may be changed so that the neck becomes longer.  In the
frames of the new metrics, families on the halves are joined in all late necks.

## Main definitions

* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.longerFrames`,
  `FurtherProofs.Orbifold.LongNeck.JoinsEnds.longerEnds`: families and ends in the frames of
  the new metric.
* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.longerPieces`: forms are cut in the middle of
  the longer neck.

## Main result

* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.exists_isStretching`,
  `FurtherProofs.Orbifold.LongNeck.JoinsEnds.exists_isStretching_lengthened`: **the joined
  families** on longer and longer necks.
-/

open scoped Topology
open Filter MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm IsExhausting Pieces Slab neckSlope)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
  [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {X : LongNeck T' s T'' s' T r} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}

section Frames

variable (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W) (S : Slab r) {a : ℝ}
  (ha : 0 ≤ a) {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The family `P` in the frames of the metric for which the neck is longer by `a`. -/
abbrev JoinsEnds.longerFrames (P : Family F Λ) : Family (F.stretch (X.longer S a)) Λ :=
  P.stretch (W.isEndSystem.isCompact_le 0) fun x hx =>
    hX.longer_eq_one_of_time_pos S ha hW x (not_le.1 hx)

/-- The ends in the frames of the metric for which the neck is longer by `a`. -/
abbrev JoinsEnds.longerEnds : (F.stretch (X.longer S a)).Ends (Sum.elim N N') (Sum.elim ε ε') :=
  W.stretch le_rfl (hX.longer_eq_one_of_time_pos S ha hW)

/-- Forms are cut in the middle of the longer neck. -/
def JoinsEnds.longerPieces : Pieces (F.stretch (X.longer S a)).imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 (T.stretch (X.longer S a)).volume)
    (F'.imaginaryForms.jets × F''.imaginaryForms.jets)
    (Lp (ImaginaryForm 4) 2 T'.volume × Lp (ImaginaryForm 4) 2 T''.volume) :=
  (hX.lengthened S ha).pieces (ImaginaryForm 4)
    (hX.joinsEnds_lengthened S ha).isIdentification_forms_left
    (hX.joinsEnds_lengthened S ha).isIdentification_forms_right

end Frames

/-- **The places of these cuts move away** as the neck grows. -/
theorem JoinsEnds.isExhausting_longerPieces (hX : X.JoinsEnds F W' W'') (S : Slab r) {ι : Type*}
    {l : Filter ι} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hl : Tendsto a l atTop) :
    IsExhausting l fun i => hX.longerPieces (a := a i) S (ha i) :=
  isExhausting_pieces _ _ (tendsto_atTop_add_const_left _ _ (hl.atTop_div_const two_pos))
    X.isNeckTime_left.contMDiff.continuous.measurable
    X.isNeckTime_right.contMDiff.continuous.measurable _ _

variable [Finite η] [Finite κ] [Finite κ'] [∀ k, ConnectedSpace (K k).Slice] {Λ' Λ'' : Type*}
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']
  {P' : Family F' Λ'} {P'' : Family F'' Λ''} {Q : Perturbation F}

/-- **Families are joined in all late necks.**  These are shorter by a time `c` at both ends than
the necks which became longer.  Forms are cut at nearly the same places. -/
theorem JoinsEnds.exists_isStretching_lengthened (hX : X.JoinsEnds F W' W'')
    (hW : X.HasOuterEnds W' W'' W) (S : Slab r) {ι : Type*} {l : Filter ι} {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hl : Tendsto a l atTop) {R₀ R₁ : ℝ} (hR₀ : 0 < R₀)
    (hQ : ∀ x ∈ Q.support, R₀ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
    (hQ₁ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R₁)
    (h' : P'.IsCylindrical W') (h'' : P''.IsCylindrical W'')
    (h1' : ∀ l x, 0 < W'.time x → (P'.metric l).toFun x = 1)
    (h1'' : ∀ l x, 0 < W''.time x → (P''.metric l).toFun x = 1) :
    ∃ (b c : ℝ) (hc : 0 ≤ c) (s₁ : L → ℝ) (s₁' : R → ℝ) (P : {i // b ≤ a i} → Family F (Λ' × Λ''))
      (r' : {i // b ≤ a i} → ℝ)
      (Y : ∀ i : {i // b ≤ a i}, LongNeck T' s₁ T'' s₁' (T.stretch (X.longer S (a i))) (r' i))
      (h : IsStretching (comap Subtype.val l) Y (W'.late hc) (W''.late hc)
        (fun i => (hX.longerEnds hW S (ha i)).late hc) P' P''
        (fun i => hX.longerFrames hW S (ha i) (P i)) (fun _ _ => ()) (fun _ _ => ())
          fun _ _ _ => ((), ())),
      (∀ i, (P i).IsOver W Q) ∧
      (∀ (i : {i // b ≤ a i}) l' l'', (hX.lengthened S (ha i)).IsJoinedAt
        (hX.longerFrames hW S (ha i) (P i)) (l', l'') P' l' P'' l'') ∧
      (∀ i, r' i + c = r + a i / 2 ∧ ∀ x, (Y i).left x = (hX.lengthened S (ha i)).left x) ∧
      ((∀ i x, (Y i).right x = (hX.lengthened S (ha i)).right x) ∧ IsLaterTime c s s₁ ∧
        IsLaterTime c s' s₁') ∧
      ∀ δ > 0, ∀ᶠ i : {i // b ≤ a i} in comap Subtype.val l,
        (hX.longerPieces S (ha i)).IsClose ((Y i).pieces (ImaginaryForm 4)
          (h.joinsEnds i).isIdentification_forms_left
          (h.joinsEnds i).isIdentification_forms_right) δ := by
  obtain ⟨c, hc', hc'', hc⟩ :=
    (h'.eventually.and (h''.eventually.and (eventually_gt_atTop 0))).exists
  obtain ⟨s₁, hs₁⟩ := (W'.late hc.le).isEndSystem.exists_isEndTime (.inl : η → η ⊕ κ)
  obtain ⟨s₁', hs₁'⟩ := (W''.late hc.le).isEndSystem.exists_isEndTime (.inl : η → η ⊕ κ')
  choose P r' Y hr' hP one sliced _ left right hY hY' glued using
    fun i : {i // 2 * (c + 2 - r) ≤ a i} =>
      hX.exists_joined hW S hR₀ hQ hQl hQ₁ hc hs₁ hs₁' hc' hc'' h1' h1'' (ha i)
        (by linarith [i.2])
  have hr (i) : r' i + c = r + a i / 2 := by rw [hr', sub_add_cancel]
  have hr'' : Tendsto r' (comap Subtype.val l) atTop := by
    have h1 : Tendsto (fun i => r + a i / 2 - c) l atTop := tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_left _ _ (hl.atTop_div_const two_pos))
    exact (h1.comp tendsto_comap).congr fun i => (hr' i).symm
  refine ⟨_, c, hc.le, s₁, s₁', P, r', Y, ⟨hr'', hY, hY', fun i => (glued i _ _).1,
    (hc'.late hc.le).isCylindrical, (hc''.late hc.le).isCylindrical,
    F'.theory.isCondition_of_subsingleton _, F''.theory.isCondition_of_subsingleton _,
    fun i => QuaternionBundle.theory _ |>.isCondition_of_subsingleton _⟩, hP,
    fun i => (glued i _ _).2, fun i => ⟨hr i, left i⟩,
    ⟨right, hX.isEndTime_left.isLaterTime hc hs₁, hX.isEndTime_right.isLaterTime hc hs₁'⟩,
    fun δ hδ => ?_⟩
  have h1 : Tendsto (fun i => 2 * (2 * (neckSlope * (c / r' i)) + neckSlope / (r' i + c) +
      neckSlope / r' i)) (comap Subtype.val l) (𝓝 (2 * (2 * (neckSlope * 0) + 0 + 0))) :=
    ((((tendsto_const_nhds.div_atTop hr'').const_mul _).const_mul _).add
      (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ c hr'')) |>.add
        (tendsto_const_nhds.div_atTop hr'')).const_mul _
  filter_upwards [h1.eventually_lt_const (by simpa using hδ), hr''.eventually_ge_atTop c]
    with i h2 h3
  rw [hr] at h2
  exact (isClose_pieces_of_isLaterTime hc.le h3 (hr i)
    (hX.isEndTime_left.isLaterTime hc hs₁) (hX.isEndTime_right.isLaterTime hc hs₁')
    (fun x _ => left i x) fun x _ => right i x).mono h2.le

/-- **Families are joined in all late necks.**  There the ends begin later by a time `c`, and forms
are cut at nearly the same places. -/
theorem JoinsEnds.exists_isStretching (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W)
    (S : Slab r) {ι : Type*} {l : Filter ι} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hl : Tendsto a l atTop) {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hQ : ∀ x ∈ Q.support, R₀ ≤ W.time x)
    (hQl : Q.IsLocalOver W.time) (hQ₁ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R₁)
    (h' : P'.IsCylindrical W') (h'' : P''.IsCylindrical W'')
    (h1' : ∀ l x, 0 < W'.time x → (P'.metric l).toFun x = 1)
    (h1'' : ∀ l x, 0 < W''.time x → (P''.metric l).toFun x = 1) :
    ∃ (b c : ℝ) (hc : 0 ≤ c) (s₁ : L → ℝ) (s₁' : R → ℝ) (P : {i // b ≤ a i} → Family F (Λ' × Λ''))
      (r' : {i // b ≤ a i} → ℝ)
      (Y : ∀ i : {i // b ≤ a i}, LongNeck T' s₁ T'' s₁' (T.stretch (X.longer S (a i))) (r' i))
      (h : IsStretching (comap Subtype.val l) Y (W'.late hc) (W''.late hc)
        (fun i => (hX.longerEnds hW S (ha i)).late hc) P' P''
        (fun i => hX.longerFrames hW S (ha i) (P i)) (fun _ _ => ()) (fun _ _ => ())
          fun _ _ _ => ((), ())),
      (∀ i, (P i).IsOver W Q) ∧
      (∀ (i : {i // b ≤ a i}) l' l'', (hX.lengthened S (ha i)).IsJoinedAt
        (hX.longerFrames hW S (ha i) (P i)) (l', l'') P' l' P'' l'') ∧
      ∀ δ > 0, ∀ᶠ i : {i // b ≤ a i} in comap Subtype.val l,
        (hX.longerPieces S (ha i)).IsClose ((Y i).pieces (ImaginaryForm 4)
          (h.joinsEnds i).isIdentification_forms_left
          (h.joinsEnds i).isIdentification_forms_right) δ := by
  obtain ⟨b, c, hc, s₁, s₁', P, r', Y, h, h1, h2, -, -, h3⟩ :=
    hX.exists_isStretching_lengthened hW S ha hl hR₀ hQ hQl hQ₁ h' h'' h1' h1''
  exact ⟨b, c, hc, s₁, s₁', P, r', Y, h, h1, h2, h3⟩

end FurtherProofs.Orbifold.LongNeck
