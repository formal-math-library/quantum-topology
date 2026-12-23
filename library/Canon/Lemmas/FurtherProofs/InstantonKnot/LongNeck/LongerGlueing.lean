/-
Operators which are glued over longer necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ConstantNecks
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.FrameSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.HoledPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LaterHalves
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NearZeros
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.TripleGlueing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FieldCorners

/-!
# Glued operators on longer necks

A manifold has a neck which becomes longer.  Invertible operators over the halves are glued to an
operator over the whole.  If they live before the place where the metric changes, then the glued
operator is the same for all lengths, up to its corner.  In the frames of the longer neck its bounds
do not depend on the length.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.lengthened_left_eq`,
  `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.lengthened_right_eq`: the halves do not change
  before this place.
* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.isInvertibleBy_longer`: **glued operators are
  invertible**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

section Before

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {s : L → ℝ}
  {s' : R → ℝ} {r a : ℝ} {X : LongNeck T' s T'' s' T r}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} (hX : X.JoinsEnds F W' W'')
  (S : Slab r) (ha : 0 ≤ a)

/-- **Before the slab** the left half does not change. -/
theorem JoinsEnds.lengthened_left_eq {x : L} (hx : s x ≤ S.lower) :
    (hX.lengthened S ha).left x = X.left x ∧ (X.longer S a).toFun (X.left x) = 1 := by
  refine ⟨congrArg X.left (moveEnds_eq_self W'.disjoint_inl hX.isEndTime_left ?_),
    X.longer_eq_one S ha fun h => h.1.not_ge ?_⟩
  · show S.flow (-a) (s x) = s x
    exact S.flow_of_le hx
  · rwa [X.isNeckHalf_left.apply_eq x (hx.trans_lt (S.lt.trans_le S.le)), sub_add_cancel]

/-- **After the slab** the right half does not change. -/
theorem JoinsEnds.lengthened_right_eq {x : R} (hx : s' x ≤ 2 * r - S.upper) :
    (hX.lengthened S ha).right x = X.right x ∧ (X.longer S a).toFun (X.right x) = 1 := by
  refine ⟨congrArg X.right (moveEnds_eq_self W''.disjoint_inl hX.isEndTime_right ?_),
    X.longer_eq_one S ha fun h => h.2.not_ge ?_⟩
  · have h : (S.right ha).toFun (s' x) = s' x := by
      rw [Slab.right_toFun, S.flow_of_ge ha (by linarith)]
      ring
    show (S.right ha).invFun (s' x) = s' x
    conv_lhs => rw [← h, (S.right ha).left_inv]
  · linarith [X.isNeckHalf_right.apply_eq x (by linarith [S.nonneg, S.lt])]

end Before

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R]
  [T2Space R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {s : L → ℝ}
  {s' : R → ℝ} {r a c k : ℝ} {X : LongNeck T' s T'' s' T r}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η] [Finite κ] [Finite κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {P Q : Family F Unit} {P' : Family F' Unit}
  {P'' : Family F'' Unit} {B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B}}
  {B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}} {A' : L → FormSpace} {A'' : R → FormSpace}
  {p q p' q' : ℕ} {S' : F'.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 T'.volume × (Fin q → ℝ)}
  {S'' : F''.imaginaryForms.jets × (Fin p' → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 T''.volume × (Fin q' → ℝ)} {K' : Set L} {K'' : Set R} {G : Set M}

/-- Times before the middle of a longer neck. -/
private theorem _root_.FurtherProofs.InstantonKnot.IsLaterTime.lt_of_lt_half {V : Type*}
    {u v : V → ℝ} (h : IsLaterTime c u v) {S : Slab r} (ha : 0 ≤ a) (hS : c ≤ S.lower)
    (hS' : S.upper ≤ 2 * r - c) (hc : 0 < c) {x : V} (hx : u x < r / 2) :
    v x < (r + a / 2 - c) / 2 := by
  rcases le_total c (u x) with h4 | h4
  · linarith [h.eq_sub x h4]
  · linarith [h.nonpos x h4, S.lt]

/-- Times before the last part of a longer neck. -/
private theorem _root_.FurtherProofs.InstantonKnot.IsLaterTime.lt_of_lt_late {V : Type*}
    {u v : V → ℝ} (h : IsLaterTime c u v) {S : Slab r} (ha : 0 ≤ a) (hS : c ≤ S.lower)
    (hS' : S.upper ≤ 2 * r - c) (hc : 0 < c) {x : V} (hx : v x < 7 / 4 * (r + a / 2 - c)) :
    u x < 2 * (r + a / 2) := by
  rcases le_total c (u x) with h5 | h5
  · linarith [h.eq_sub x h5, S.lt]
  · linarith [S.lt]

omit [FiniteDimensional ℝ E₁] in
/-- Forms of class `L²_1` are in `L⁴`. -/
private theorem exists_isEmbedded {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
    (W : F.Ends N ε) : ∃ C, F.imaginaryForms.IsEmbedded C :=
  W.isEndSystem.exists_isSobolevPiece_univ.imp' _ fun _ => F.imaginaryForms.isEmbedded

omit [J.Boundaryless] [Finite η] [Finite κ] [Finite κ'] in
/-- **The longer neck** between later ends. -/
private theorem JoinsEnds.exists_later_lengthened (hX : X.JoinsEnds F W' W'') (S : Slab r)
    (ha : 0 ≤ a) (hc : 0 < c) (hS : c ≤ S.lower) (hS' : S.upper ≤ 2 * r - c)
    (h' : X.IsSliceHalfAt W' c P () P' ()) (h'' : X.swap.IsSliceHalfAt W'' c P () P'' ())
    (hQ : X.IsLengthOf S (P.metric ()) (P.term ()) a Q) (hG : IsCompact G)
    (hGX : ∀ y ∉ G, (X.longer S a).toFun y = 1) (hB : ∀ k, B (.inl k) = B' (.inl k))
    (hA' : W'.IsConstant B A') (hA'' : W''.IsConstant B' A'')
    (hK' : ∀ x ∈ K', s x < r / 2 ∧ s x < S.lower)
    (hK'' : ∀ x ∈ K'', s' x < r / 2 ∧ s' x < 2 * r - S.upper) :
    ∃ (t : L → ℝ) (t' : R → ℝ)
      (Y : LongNeck T' t T'' t' (T.stretch (X.longer S a)) (r + a / 2 - c)),
      (X.AgreeOn Y K' ∧ X.swap.AgreeOn Y.swap K'') ∧
      (Y.IsHalfProblem ((Q.stretch hG hGX).problem fun _ _ => ()) (P'.problem fun _ _ => ()) 0
          (0 : Unit →L[ℝ] Unit) ∧
        Y.swap.IsHalfProblem ((Q.stretch hG hGX).problem fun _ _ => ()) (P''.problem fun _ _ => ())
          0 (0 : Unit →L[ℝ] Unit)) ∧
      ((P'.problem (Φ := Unit) fun _ _ => ()).IsSlicewise t ∧
        (P''.problem (Φ := Unit) fun _ _ => ()).IsSlicewise t') ∧
      ((∀ x, t x < 7 / 4 * (r + a / 2 - c) → X.glue A' A'' (Y.left x) = A' x) ∧
        ∀ x, t' x < 7 / 4 * (r + a / 2 - c) → X.glue A' A'' (Y.right x) = A'' x) ∧
      (∀ x ∈ K', t x < (r + a / 2 - c) / 2) ∧ ∀ x ∈ K'', t' x < (r + a / 2 - c) / 2 := by
  have hXa := hX.joinsEnds_lengthened S ha
  have e' := h'.lengthened_left hX S ha hc.le hS hS' (fun y => congrArg (·.toFun y) hQ.metric_eq)
    (fun _ => hQ.term_eq) hG hGX
  have e'' := h''.lengthened_right hX S ha hc.le hS hS' (fun y => congrArg (·.toFun y) hQ.metric_eq)
    (fun _ => hQ.term_eq) hG hGX
  obtain ⟨t, ht⟩ := (W'.late hc.le).isEndSystem.exists_isEndTime .inl
  obtain ⟨t', ht'⟩ := (W''.late hc.le).isEndSystem.exists_isEndTime .inl
  obtain ⟨Y, hYl, hYr, -, hp', hp'', -⟩ := hXa.exists_later hc (r' := r + a / 2 - c)
    (by linarith [S.lt]) (sub_add_cancel _ _) ht ht'
  have h1 := hX.isEndTime_left.isLaterTime hc ht
  have h2 := hX.isEndTime_right.isLaterTime hc ht'
  have h3 := hX.glue_lengthened hB hA' hA'' S ha
  refine ⟨t, t', Y, ⟨fun x hx => ⟨(hK' x hx).1, h1.lt_of_lt_half ha hS hS' hc (hK' x hx).1, ?_⟩,
    fun x hx => ⟨(hK'' x hx).1, h2.lt_of_lt_half ha hS hS' hc (hK'' x hx).1, ?_⟩⟩,
    ⟨hp' e'.toIsHalfAt, hp'' e''.toIsHalfAt⟩, ⟨e'.isSlicewise hc.le ht (hp' e'.toIsHalfAt),
      e''.isSlicewise hc.le ht' (hp'' e''.toIsHalfAt)⟩, ⟨fun x hx => ?_, fun x hx => ?_⟩,
    fun x hx => h1.lt_of_lt_half ha hS hS' hc (hK' x hx).1,
    fun x hx => h2.lt_of_lt_half ha hS hS' hc (hK'' x hx).1⟩
  · filter_upwards [X.isNeckTime_left.contMDiff.continuous.continuousAt.eventually_lt_const
      (hK' x hx).2] with y hy
    exact (hX.lengthened_left_eq S ha hy.le).imp_left (hYl y).trans
  · filter_upwards [X.isNeckTime_right.contMDiff.continuous.continuousAt.eventually_lt_const
      (hK'' x hx).2] with y hy
    exact (hX.lengthened_right_eq S ha hy.le).imp_left (hYr y).trans
  · rw [← h3, hYl, hXa.glue_left hB hA' hA'' (h1.lt_of_lt_late ha hS hS' hc hx)]
  · rw [← h3, hYr, hXa.glue_right hB hA' hA'' (h2.lt_of_lt_late ha hS hS' hc hx)]

/-- **Operators which are glued over a longer neck** are invertible.  In its frames the bounds do
not depend on the length. -/
theorem JoinsEnds.isInvertibleBy_longer (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W)
    (S : Slab r) (ha : 0 ≤ a) (hc : 0 < c) (hS : c ≤ S.lower) (hS' : S.upper ≤ 2 * r - c)
    (h' : X.IsSliceHalfAt W' c P () P' ()) (h'' : X.swap.IsSliceHalfAt W'' c P () P'' ())
    (hQ : X.IsLengthOf S (P.metric ()) (P.term ()) a Q) (hG : IsCompact G)
    (hGX : ∀ y ∉ G, (X.longer S a).toFun y = 1) (hB : ∀ k, B (.inl k) = B' (.inl k))
    (hA' : W'.IsConstant B A') (hA'' : W''.IsConstant B' A'')
    (c' : corner S' = P'.operator () A') (c'' : corner S'' = P''.operator () A'')
    (i' : IsInvertibleBy S' k) (i'' : IsInvertibleBy S'' k) (l' : LivesIn K' S')
    (l'' : LivesIn K'' S'') (hK' : ∀ x ∈ K', s x < r / 2 ∧ s x < S.lower)
    (hK'' : ∀ x ∈ K'', s' x < r / 2 ∧ s' x < 2 * r - S.upper) (hk : 4 ≤ k)
    (hr : 8 * neckSlope ≤ r + a / 2 - c)
    (hkr : 640 * k ^ 2 * neckSlope * symbolBound ≤ r + a / 2 - c)
    {hL : F'.imaginaryForms.IsIdentification F.imaginaryForms X.left}
    {hR : F''.imaginaryForms.IsIdentification F.imaginaryForms X.right} :
    IsInvertibleBy (carried (Q.frameJets hG hGX) (Q.frameValues hG hGX)
      ((X.swap.pieces (ImaginaryForm 4) hR hL).glued (Q.operator () (X.glue A' A''))
        (together S'' S'))) (2 * k ^ 3) := by
  obtain ⟨t, t', Y, h1, h2, h3, h4, h5⟩ := hX.exists_later_lengthened S ha hc hS hS' h' h'' hQ hG
    hGX hB hA' hA'' hK' hK''
  have f' := P'.isField_of_isInvertible (z := ((), A')) c' i'.isInvertible
  have f'' := P''.isField_of_isInvertible (z := ((), A'')) c'' i''.isInvertible
  have h6 := Q.carried_glued hG hGX h1.2 (show X.swap.swap.AgreeOn Y.swap.swap K' from h1.1)
    (hL := hR) (hR := hL) (hL₁ := h2.2.isIdentification_imaginaryForms)
    (hR₁ := h2.1.isIdentification_imaginaryForms) l'' l' () (X.glue A' A'')
  rw [h6, hX.components_glue hB hA' hA'' S ha]
  refine isInvertibleBy_glued (X := Y.swap) h2.2 (Y.swap_swap.symm ▸ h2.1) h3.2 h3.1
    (exists_isEmbedded (W.stretch le_rfl (hX.longer_eq_one_of_time_pos S ha hW)))
    (exists_isEmbedded W'') (exists_isEmbedded W') ?_ f'' f' h4.2 h4.1 c'' c' i'' i' l'' l' h5.2
      h5.1 hk hr hkr
  rw [← hX.glue_lengthened hB hA' hA'' S ha]
  exact (hX.lengthened S ha).isField_glue (hX.isIdentification_lengthened_left S ha)
    (hX.isIdentification_lengthened_right S ha) f' f''

end FurtherProofs.InstantonKnot.LongNeck
