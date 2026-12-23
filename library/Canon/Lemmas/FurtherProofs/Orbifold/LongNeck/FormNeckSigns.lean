/-
The signs of long necks for signs which belong to two-forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.MetricFamily
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.FormSigns
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateSigns
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OneNeckSign
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.PairNeckSign
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.UniqueNeckSign
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.KeptComponents

/-!
# Signs of long necks from two-forms

On a long neck the signs of the linearised equations are the products of the signs on the halves, up
to one more sign for each length.  If the signs belong to two-forms which agree on the neck and do
not depend on the time there, this sign is one.

## Main definitions

* `FurtherProofs.Orbifold.LongNeck.AreStaticForms`: two-forms which agree on the whole neck and do
  not depend on the time there.

## Main results

* `FurtherProofs.Orbifold.LongNeck.AreStaticForms.isNeckSignFor`: the sign of long necks is one,
  for the metrics of the frames.
* `FurtherProofs.Orbifold.LongNeck.AreStaticForms.isNeckSign`: **the sign of long necks is one**.
-/

open scoped NNReal
open Set Filter MeasureTheory
open FurtherProofs.InstantonKnot
  (ImaginaryForm IsThin Orientation Slab corner neg_one_pow_mul_self)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

open QuaternionBundle OrbifoldSpace

/-- A time which starts later. -/
private theorem lt_of_isLaterTime {L : Type*} {s s₁ : L → ℝ} {c ρ a : ℝ} (h : IsLaterTime c s s₁)
    (hc : 0 ≤ c) (hρ : 0 < ρ) (ha : ρ + c = a) {x : L} (hx : s₁ x < 3 / 2 * ρ) : s x < 2 * a := by
  rcases le_total c (s x) with h1 | h1
  · have h2 := h.eq_sub x h1
    linarith
  · linarith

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
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {X : LongNeck T' s T'' s' T r} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {Q : Perturbation F} {Q' : Perturbation F'}
  {Q'' : Perturbation F''} {q : κ ⊕ κ' → ℕ} {q' : η ⊕ κ → ℕ} {q'' : η ⊕ κ' → ℕ}

/-- On the whole neck `X` the two-form `w` is `w'` and `w''`, and there it does not depend on the
time. -/
structure AreStaticForms (X : LongNeck T' s T'' s' T r)
    (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
    (W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')) (w' : F'.TwoForm)
    (w'' : F''.TwoForm) (w : F.TwoForm) : Prop where
  left (x : L) : s x < 2 * r → w.toFun (X.left x) = w'.toFun x
  right (x : R) : s' x < 2 * r → w.toFun (X.right x) = w''.toFun x
  static_left (k : η) (t t' : ℝ) (y : (K k).Slice) : 0 < t → 0 < t' →
    w'.toFun ((W'.endAt (.inl k)).map (t, y)) = w'.toFun ((W'.endAt (.inl k)).map (t', y))
  static_right (k : η) (t t' : ℝ) (y : (K k).Slice) : t < 0 → t' < 0 →
    w''.toFun ((W''.endAt (.inl k)).map (t, y)) = w''.toFun ((W''.endAt (.inl k)).map (t', y))

omit [T2Space M] [T2Space L] [T2Space R] in
/-- **Such two-forms agree on longer necks.** -/
private theorem AreStaticForms.lengthened {w' : F'.TwoForm} {w'' : F''.TwoForm} {w : F.TwoForm}
    (h : AreStaticForms X W' W'' w' w'' w) (hX : X.JoinsEnds F W' W'') (S : Slab r) {a : ℝ}
    (ha : 0 ≤ a) :
    (∀ x, s x < 2 * (r + a / 2) → w.toFun ((hX.lengthened S ha).left x) = w'.toFun x) ∧
      ∀ x, s' x < 2 * (r + a / 2) → w.toFun ((hX.lengthened S ha).right x) = w''.toFun x := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · refine longerHalf_mem (X := X) W'.disjoint_inl hX.isEndTime_left (κ := S.left a)
      (C := {y | w.toFun y = w'.toFun x}) (C' := {y | w'.toFun y = w'.toFun x})
      (fun k t t' y ht ht' h1 => ?_) (fun y hy h1 => (h.left y h1).trans hy) rfl ?_
    · have h2 {t : ℝ} (ht : 0 < (1 : ℝ) * t) : 0 < t := by linarith
      exact (h.static_left k t' t y (h2 ht') (h2 ht)).trans h1
    · rw [Slab.left_toFun, S.flow_of_ge ha S.le]
      linarith
  · refine longerHalf_mem (X := X.swap) W''.disjoint_inl hX.isEndTime_right (κ := S.right ha)
      (C := {y | w.toFun y = w''.toFun x}) (C' := {y | w''.toFun y = w''.toFun x})
      (fun k t t' y ht ht' h1 => ?_) (fun y hy h1 => (h.right y h1).trans hy) rfl ?_
    · have h2 {t : ℝ} (ht : 0 < (-1 : ℝ) * t) : t < 0 := by linarith
      exact (h.static_right k t' t y (h2 ht') (h2 ht)).trans h1
    · rw [Slab.right_toFun, sub_self, S.flow_of_le S.nonneg]
      linarith

/-- The parity of the linearised equations is the sum of the degrees of the limits. -/
private theorem parity_eq {κ : Type*} [Fintype κ] [DecidableEq κ] {N : κ → SliceDatum J}
    {ε : κ → ℝ} {W : F.Ends N ε} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {P : Family F Λ} (hP : P.IsCylindrical W)
    {D : ∀ k, (N k).NormalSigns} {r : κ → ℕ} {w : F.TwoForm} {o : ∀ x, P.Signs (W.withLimits x)}
    (h : W.IsOrientedBy D r w o) {l : Λ} {A : M → FormSpace}
    {B : ∀ k, {B // (N k).term.IsCritical B}} (hB : A ∈ W.near B) {p q : ℕ}
    {S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)}
    (hS : corner S = P.operator l A) (hi : S.IsInvertible) :
    ((p + q : ℕ) : ZMod 2) = ∑ k, (D k).degree (.inl (B k)) := by
  obtain ⟨σ, hσ, -⟩ := h
  have h1 := hP.operator_mem_labelClass (v := fun k => (D k).unitForm) (l := l)
    (P.isField_of_isInvertible hS hi) hB
  rw [← hS] at h1
  exact hσ.hasParity (fun k => .inl (B k)) (hP.metricAt l) h1 hi

omit [I.Boundaryless] [T2Space M] [J.Boundaryless] in
/-- The perturbation with the given metric. -/
private theorem exists_family_one {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} (hP : P.IsOver W Q) :
    ∃ P' : Family F Unit, P'.IsOver W Q ∧ ∀ m, P'.metric m = 1 := by
  obtain ⟨P', h1, -, h2, h3⟩ := Family.exists_of_metrics Q
    (MetricFrame.isSmoothFamily_const (P := Unit) (1 : T.Stretch)) isCompact_empty
    fun _ _ _ => rfl
  obtain ⟨R, h4, -⟩ := hP.exists_isLocalOver
  have h5 := hP.isAdapted
  rw [hP.fixedTerm_eq] at h4
  rw [Family.IsAdapted, hP.fixedTerm_eq] at h5
  refine ⟨P', ⟨⟨fun l x => (h3 l).1 ▸ .one, ?_, R, h1 ▸ h4, fun m => h2.elim m⟩, h1,
    fun l x _ => .of_forall fun y => (h3 l).1 ▸ rfl⟩, fun m => (h3 m).1⟩
  rwa [Family.IsAdapted, h1]

section Pair

variable [Fintype η] [Fintype κ] [Fintype κ'] [DecidableEq η] [DecidableEq κ] [DecidableEq κ']
  [∀ k, ConnectedSpace (K k).Slice] {DK : ∀ k, (K k).NormalSigns} {DN : ∀ k, (N k).NormalSigns}
  {DN' : ∀ k, (N' k).NormalSigns} {w' : F'.TwoForm} {w'' : F''.TwoForm} {w : F.TwoForm}
  {d : ∀ k, (Sum.elim N N' k).CriticalClass → ZMod 2}
  {d' : ∀ k, (Sum.elim K N k).CriticalClass → ZMod 2}
  {d'' : ∀ k, (Sum.elim K N' k).CriticalClass → ZMod 2} {o : ∀ k, (Sum.elim N N' k).Signs}
  {o' : ∀ k, (Sum.elim K N k).Signs} {o'' : ∀ k, (Sum.elim K N' k).Signs}

/-- **Signs which belong to two-forms multiply on longer and longer necks**, without a further
sign. -/
theorem AreStaticForms.isNeckSignFor (h : AreStaticForms X W' W'' w' w'' w)
    (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W) (S : Slab r) {ι : Type*}
    {l : Filter ι} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hl : Tendsto a l atTop) {ρ₀ ρ₁ : ℝ}
    (hρ₀ : 0 < ρ₀) (hQ : ∀ x ∈ Q.support, ρ₀ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
    (hQ₁ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun ρ₁) (hK : ∀ k, (K k).term.IsRegular)
    (hN : ∀ k, (N k).term.IsRegular) (hN' : ∀ k, (N' k).term.IsRegular)
    (hr : ∀ j k, Sum.elim ε ε' j = Sum.elim ε ε' k → q j = q k → j = k)
    (hq : IsFormDegree ε ε' q' q'' q fun a b c => (c + ∑ k, a k) * (c + ∑ k, b k))
    {σ : W.SignSystem Q q d o} {σ' : W'.SignSystem Q' q' d' o'}
    {σ'' : W''.SignSystem Q'' q'' d'' o''}
    (hσ : σ.BelongsTo (bothSigns DN DN') w) (hσ' : σ'.BelongsTo (bothSigns DK DN) w')
    (hσ'' : σ''.BelongsTo (bothSigns DK DN') w'')
    (hw : W.IsAtEnds (fun k => (bothSigns DN DN' k).unitForm) w)
    (hw' : W'.IsAtEnds (fun k => (bothSigns DK DN k).unitForm) w')
    (hw'' : W''.IsAtEnds (fun k => (bothSigns DK DN' k).unitForm) w'') {C : Set M} {c : ℝ≥0}
    (hwC : T.IsRoughTwoForm C c w.toFun)
    (hC : ∀ K, IsCompact K → IsThin T.cover (proj ⁻¹' (K ∩ C))) {Λ' Λ'' : Type}
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] [NormedAddCommGroup Λ'']
    [NormedSpace ℝ Λ''] [FiniteDimensional ℝ Λ''] {P' : Family F' Λ'} {P'' : Family F'' Λ''}
    (hP' : P'.IsOver W' Q') (hP'' : P''.IsOver W'' Q'') (h1' : ∀ m, P'.metric m = 1)
    (h1'' : ∀ m, P''.metric m = 1) :
    IsNeckSignFor hX hW S l ha σ σ' σ'' hP' hP'' fun _ => 1 := by
  classical
  rcases l.eq_or_neBot with rfl | hl0
  · exact fun _ _ _ _ _ _ _ => ⟨univ, univ_mem, univ, univ_mem,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨1, one_pos, eventually_bot⟩⟩
  obtain ⟨b, c₀, hc, s₁, s₁', P₀, r', Y, hY, hP₀, hj, hYl, ⟨hYr, hs₁, hs₁'⟩, hYc⟩ :=
    hX.exists_isStretching_lengthened hW S ha hl hρ₀ hQ hQl hQ₁ hP'.toIsCylindrical
      hP''.toIsCylindrical (fun m x _ => by rw [h1']; rfl) fun m x _ => by rw [h1'']; rfl
  have hb := hl.eventually_ge_atTop b
  have hl1 : (comap (Subtype.val : {i // b ≤ a i} → ι) l).NeBot :=
    hl0.comap_of_range_mem (hb.mono fun i hi => ⟨⟨i, hi⟩, rfl⟩)
  have hs (i : {i // b ≤ a i}) := (hY.isGluedProblem i).forall_metric
    hY.isCylindrical_left.isStraight hY.isCylindrical_right.isStraight
  have hcyl (i : {i // b ≤ a i}) := hX.isCylindrical_longerFrames hW S (ha i) hc
    (hP₀ i).toIsCylindrical (hs i) (hY.isAdapted i)
  have hm (i : {i // b ≤ a i}) (m) (x) :
      ((hX.longerFrames hW S (ha i) (P₀ i)).metric m).toFun x = 1 :=
    (hY.isGluedProblem i).forall_metric (p := (· = 1)) (fun m y => by rw [h1']; rfl)
      (fun m y => by rw [h1'']; rfl) m x
  have hG (i : {i // b ≤ a i}) (m) : (P₀ i).metric m = X.longer S (a i) :=
    MetricFrame.Stretch.ext (funext fun x => by
      have h1 : ((P₀ i).metric m).toFun x * ((X.longer S (a i)).toFun x)⁻¹ = 1 := hm i m x
      rw [← Matrix.mul_one ((P₀ i).metric m |>.toFun x), ← Matrix.nonsing_inv_mul _
        ((X.longer S (a i)).det_pos x).ne'.isUnit, ← Matrix.mul_assoc, h1, Matrix.one_mul])
  have ho' := (W'.isShift_late hc).isOrientedBy (hσ' hP')
  have ho'' := (W''.isShift_late hc).isOrientedBy (hσ'' hP'')
  choose v hv using fun i : {i // b ≤ a i} => QuaternionBundle.TwoForm.exists_stretch hwC hC
    (W.isEndSystem.isCompact_le 0) fun x hx =>
      hX.longer_eq_one_of_time_pos S (ha i) hW x (not_le.1 hx)
  have ho (i : {i // b ≤ a i}) := ((hX.longerEnds hW S (ha i)).isShift_late hc).isOrientedBy
    (Ends.SignSystem.isOrientedBy_stretch (hv i) (hX.longer_eq_one_of_time_pos S (ha i) hW)
      (Sum.rec hN hN') hr hw hwC hC (hP₀ i) (hG i) σ (hσ (hP₀ i)))
  have hv' (i : {i // b ≤ a i}) : ((hX.longerEnds hW S (ha i)).late hc).IsAtEnds
      (fun k => (bothSigns DN DN' k).unitForm) (v i) :=
    ((hX.longerEnds hW S (ha i)).isShift_late hc).isAtEnds
      (hw.inFrames (hv i) (hX.longer_eq_one_of_time_pos S (ha i) hW))
  have hvY (i : {i // b ≤ a i}) : AreGluedForms (Y i) w' w'' (v i) := by
    obtain ⟨h2, h3⟩ := h.lengthened hX S (ha i)
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [hv, (hYl i).2]
      exact h2 x (lt_of_isLaterTime hs₁ hc (Y i).pos (hYl i).1 hx)
    · rw [hv, hYr]
      exact h3 x (lt_of_isLaterTime hs₁' hc (Y i).pos (hYl i).1 hx)
  have h0 : (fun i => if hi : b ≤ a i then (fun _ : {i // b ≤ a i} => (1 : ℤ)) ⟨i, hi⟩ else 1) =
      fun _ => 1 := funext fun i => by split_ifs <;> rfl
  rw [← h0]
  intro P hP hjP
  refine isNeckSignFor_of_isGlued (χ := fun _ => 1) hl hc hP₀ hj (fun l' l'' B B' hB => ?_) hP hjP
  obtain ⟨U', hU', U'', hU'', h1⟩ := hY.exists_isGlued_of_isOrientedBy hK hN hN' hq hcyl (h1' 0)
    (h1'' 0) (fun i => MetricFrame.Stretch.ext (funext (hm i 0))) ho' ho'' ho
    ((W'.isShift_late hc).isAtEnds hw') ((W''.isShift_late hc).isAtEnds hw'') hv' (.of_forall hvY)
    l' l'' hB
  refine ⟨U', hU', U'', hU'', ?_⟩
  obtain ⟨i₀⟩ : Nonempty {i // b ≤ a i} := (comap Subtype.val l).nonempty_of_neBot
  have h2 := (h1.of_isClose (isExhausting_pieces (ImaginaryForm 4) Y hY.tendsto
    (Y i₀).isNeckTime_left.contMDiff.continuous.measurable
    (Y i₀).isNeckTime_right.contMDiff.continuous.measurable _ _)
    fun δ hδ => (hYc δ hδ).mono fun _ h => h.symm).swap
      (hX.isExhausting_longerPieces S _ (hl.comp tendsto_comap))
      (a := fun _ => ∑ k, (bothSigns DK DN k).degree (.inl (B k)))
      (b := fun _ => ∑ k, (bothSigns DK DN' k).degree (.inl (B' k)))
      (fun z p q S hS hi => parity_eq hY.isCylindrical_left ho' z.2.2 hS hi)
      (fun z p q S hS hi => parity_eq hY.isCylindrical_right ho'' z.2.2 hS hi)
  refine h2.of_eq rfl (funext fun i => funext₂ fun _ _ => ?_)
  have h3 : ∑ k, (DK k).degree (.inl (B' (.inl k))) = ∑ k, (DK k).degree (.inl (B (.inl k))) :=
    Finset.sum_congr rfl fun k _ => congrArg (fun B => (DK k).degree (.inl B)) (hB k).symm
  have h4 : (∑ k, (bothSigns DK DN k).degree (.inl (B k))) *
      ∑ k, (bothSigns DK DN' k).degree (.inl (B' k)) =
        (∑ k, (DK k).degree (.inl (B (.inl k))) + ∑ k, (DN k).degree (.inl (B (.inr k)))) *
          (∑ k, (DK k).degree (.inl (B (.inl k))) + ∑ k, (DN' k).degree (.inl (B' (.inr k)))) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    exact congrArg₂ (· * ·) rfl (congrArg₂ (· + ·) h3 rfl)
  rw [h4]
  exact neg_one_pow_mul_self _

/-- **The sign of longer and longer necks is one** for signs which belong to two-forms. -/
theorem AreStaticForms.isNeckSign (h : AreStaticForms X W' W'' w' w'' w)
    {hX : X.JoinsEnds F W' W''} {hW : X.HasOuterEnds W' W'' W} {S : Slab r} {ι : Type*}
    {l : Filter ι} {a : ι → ℝ} {ha : ∀ i, 0 ≤ a i} (hl : Tendsto a l atTop) {ρ₀ ρ₁ : ℝ}
    (hρ₀ : 0 < ρ₀) (hQ : ∀ x ∈ Q.support, ρ₀ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
    (hQ₁ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun ρ₁) (hK : ∀ k, (K k).term.IsRegular)
    (hN : ∀ k, (N k).term.IsRegular) (hN' : ∀ k, (N' k).term.IsRegular)
    (hr : ∀ j k, Sum.elim ε ε' j = Sum.elim ε ε' k → q j = q k → j = k)
    (hq : IsFormDegree ε ε' q' q'' q fun a b c => (c + ∑ k, a k) * (c + ∑ k, b k))
    {σ : W.SignSystem Q q d o} {σ' : W'.SignSystem Q' q' d' o'}
    {σ'' : W''.SignSystem Q'' q'' d'' o''}
    (hσ : σ.BelongsTo (bothSigns DN DN') w) (hσ' : σ'.BelongsTo (bothSigns DK DN) w')
    (hσ'' : σ''.BelongsTo (bothSigns DK DN') w'')
    (hw : W.IsAtEnds (fun k => (bothSigns DN DN' k).unitForm) w)
    (hw' : W'.IsAtEnds (fun k => (bothSigns DK DN k).unitForm) w')
    (hw'' : W''.IsAtEnds (fun k => (bothSigns DK DN' k).unitForm) w'') {C : Set M} {c : ℝ≥0}
    (hwC : T.IsRoughTwoForm C c w.toFun)
    (hC : ∀ K, IsCompact K → IsThin T.cover (proj ⁻¹' (K ∩ C))) {χ : ι → ℤ}
    (hχ : IsNeckSign hX hW S l ha σ σ' σ'' χ) : IsNeckSign hX hW S l ha σ σ' σ'' fun _ => 1 := by
  intro Λ' Λ'' _ _ _ _ _ _ P' P'' hP' hP'' i' i''
  by_cases h0 : ∃ (B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B})
    (B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}), ∀ k, B (.inl k) = B' (.inl k)
  · obtain ⟨B, B', hB⟩ := h0
    obtain ⟨p', hp', j'⟩ := exists_family_one hP'
    obtain ⟨p'', hp'', j''⟩ := exists_family_one hP''
    have k' (m x) (_ : 0 < W'.time x) : (p'.metric m).toFun x = 1 := by rw [j']; rfl
    have k'' (m x) (_ : 0 < W''.time x) : (p''.metric m).toFun x = 1 := by rw [j'']; rfl
    have h1 : IsNeckSignFor hX hW S l ha σ σ' σ'' hp' hp'' fun _ => 1 :=
      h.isNeckSignFor hX hW S ha hl hρ₀ hQ hQl hQ₁ hK hN hN' hr hq hσ hσ' hσ'' hw hw' hw'' hwC hC
        hp' hp'' j' j''
    have h2 : IsNeckSignFor hX hW S l ha σ σ' σ'' hp' hp'' χ := hχ hp' hp'' k' k''
    have h3 : IsNeckSignFor hX hW S l ha σ σ' σ'' hP' hP'' χ := hχ hP' hP'' i' i''
    exact h3.congr (h2.eventuallyEq hl hρ₀ hQ hQl hQ₁ hK hN hN' k' k'' h1 hB)
  · exact fun _ _ _ _ B B' hB => (h0 ⟨B, B', hB⟩).elim

end Pair

end FurtherProofs.Orbifold.LongNeck
