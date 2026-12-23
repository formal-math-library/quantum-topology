/-
Operators which are glued over a neck of an orbifold, while the metric changes on its right half.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.ChangedFrames
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OperatorSigns

/-!
# Glued operators and other metrics on one half over orbifolds

The metric of an orbifold with a neck changes on the right half only, away from the neck.  Cutting
and glueing do not feel this.  So an operator which is glued over a longer neck is invertible if the
one on the right half is so in the frames of the other metric, with bounds which do not depend on
this metric.  This is used if the right half has a long neck, too.

## Main results

* `FurtherProofs.Orbifold.Family.isCarriedAlong_frame`: sections in other frames.
* `FurtherProofs.Orbifold.LongNeck.IsStretchedRight.carried_glued`: **glued operators** in
  the frames of the other metric.
* `FurtherProofs.Orbifold.LongNeck.IsStretchedRight.isInvertible_glued`: **they are
  invertible** if the neck is long.
* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.livesIn_longer`: the further unknowns and
  equations of a glued operator.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (ImaginaryForm IsInvertibleBy Slab carried carried_together corner
  corner_carried neckSlope toForm together)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {G : T.Stretch}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- At the regular points the one-forms are written in the frames of the metric `G`. -/
private theorem Family.variation_stretch (P : Family F Λ) {C : Set X} (hC : IsCompact C)
    (hG : ∀ x ∉ C, G.toFun x = 1) {x : X} (hx : lift (I := I) x ∈ regular) (a : ImaginaryForm 4) :
    (F.isEquivalence_stretch hC hG).variation x a = G.formMap x a := by
  have h1 : (P.metric 0).toFun x * (G.toFun x)⁻¹ * (F.isEquivalence_stretch hC hG).matrix x *
      ((P.metric 0).toFun x)⁻¹ = 1 := P.turn_stretch hC hG 0 hx
  have h2 := ((P.metric 0).det_pos x).ne'.isUnit
  have h3 := (G.det_pos x).ne'.isUnit
  have h4 : (F.isEquivalence_stretch hC hG).matrix x = G.toFun x := by
    have h5 := congrArg (fun B => G.toFun x * (((P.metric 0).toFun x)⁻¹ * (B *
      (P.metric 0).toFun x))) h1
    simpa only [Matrix.nonsing_inv_mul_cancel_right _ _ h2, Matrix.mul_assoc, one_mul,
      Matrix.nonsing_inv_mul_cancel_left _ _ h2, Matrix.mul_nonsing_inv_cancel_left _ _ h3,
      Matrix.nonsing_inv_mul _ h2, mul_one] using h5
  refine toForm.injective (PiLp.ext fun i => ?_)
  rw [QuaternionBundle.IsEquivalence.toForm_variation, h4, G.toForm_formMap,
    InstantonKnot.formMap_apply]
  simp [MetricFrame.Stretch.componentMap]

/-- **Sections in the frames of another metric** have the same values, up to the frames. -/
theorem Family.isCarriedAlong_frame (P : Family F Λ) {C : Set X} (hC : IsCompact C)
    (hG : ∀ x ∉ C, G.toFun x = 1) :
    IsCarriedAlong (P.frameJets hC hG) (P.frameValues hC hG) id G.formMap fun _ => .id ℝ _ where
  tendsto_ae := fun s hs => ((F.isEquivalence_stretch hC hG).ae_iff (· ∈ s)).2 hs
  jetValue_eq J := by
    have h0 : (F.stretch G).imaginaryForms.jetValue (P.frameJets hC hG J) =ᵐ[(T.stretch G).volume]
        fun x => (F.isEquivalence_stretch hC hG).variation x (F.imaginaryForms.jetValue J x) :=
      (P.isImage_stretch hC hG).jetValue_jets P.continuous_metric
        (P.stretch hC hG).continuous_metric J
    have h1 : ∀ᵐ x ∂(T.stretch G).volume, lift (I := I) x ∈ regular := by
      refine (T.stretch G).ae_volume_iff.2 ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (T.stretch G).volume_cover_compl_regular]
        with y hy using lift_mem_regular_iff.2 (not_not.1 hy)
    filter_upwards [h0, h1] with x h2 h3 using h2.trans (P.variation_stretch hC hG h3 _)
  apply_eq f := ((F.isEquivalence_stretch hC hG).ae_iff
    (fun x => P.frameValues hC hG f x = f x)).2 (P.coeFn_frameValues hC hG f)

namespace LongNeck

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
  [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ}
  {s' : R → ℝ} {r : ℝ} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {Z : LongNeck T' s T'' s' T r} {G' : T''.Stretch} {Λ'' : Type*} [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] (h : Z.IsStretchedRight G G') (P : Family F Λ) (P'' : Family F'' Λ'')
  {C : Set X} (hC : IsCompact C) (hG : ∀ x ∉ C, G.toFun x = 1) {C' : Set R} (hC' : IsCompact C')
  (hG' : ∀ x ∉ C', G'.toFun x = 1) {hL : F'.imaginaryForms.IsIdentification F.imaginaryForms Z.left}
  {hR : F''.imaginaryForms.IsIdentification F.imaginaryForms Z.right}
  {hL' : F'.imaginaryForms.IsIdentification (F.stretch G).imaginaryForms h.neck.left}
  {hR' : (F''.stretch G').imaginaryForms.IsIdentification (F.stretch G).imaginaryForms h.neck.right}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [MeasurableSpace E₂] [BorelSpace E₂] [I₂.Boundaryless] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] in
/-- Forms with the same components. -/
private theorem formMap_eq {x : X} {y : R} (hxy : G.toFun x = G'.toFun y) :
    G.formMap x = G'.formMap y := by
  refine ContinuousLinearMap.ext fun a => toForm.injective (PiLp.ext fun i => ?_)
  rw [G.toForm_formMap, G'.toForm_formMap]
  simp [MetricFrame.Stretch.componentMap, hxy]

/-- Cutting and glueing in the frames of a metric which changes on the right half only. -/
private theorem IsStretchedRight.isCarried_pieces :
    (Z.swap.pieces (ImaginaryForm 4) hR hL).IsCarried
      (h.neck.swap.pieces (ImaginaryForm 4) hR' hL') (P.frameJets hC hG) (P.frameValues hC hG)
      ((P''.frameJets hC' hG').prodCongr (.refl ℝ F'.imaginaryForms.jets))
      ((P''.frameValues hC' hG').prodCongr (.refl ℝ (Lp (ImaginaryForm 4) 2 T'.volume))) := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I X
  have := OrbifoldSpace.sigmaCompactSpace_quotient I₁ L
  have := OrbifoldSpace.sigmaCompactSpace_quotient I₂ R
  refine LongNeck.isCarried_pieces (P.isCarriedAlong_frame hC hG)
    (P''.isCarriedAlong_frame hC' hG') (φ'' := id) (A'' := fun _ => .id ℝ _)
    (B'' := fun _ => .id ℝ _) ⟨tendsto_id, fun _ => .rfl, fun _ => .rfl⟩ (fun _ => rfl)
    (fun _ => rfl) (fun x hx => ⟨rfl, ?_, rfl⟩) fun x hx => ⟨rfl, ?_, rfl⟩
  · exact formMap_eq (h.right x (Z.isNeckHalf_right.source_eq.superset
      (show s' x < 2 * r by linarith [Z.pos])))
  · refine ContinuousLinearMap.ext fun a => toForm.injective ?_
    exact (G.toForm_formMap _ a).trans (G.components_of_eq_one (fun _ => toForm a)
      (h.left x (Z.isNeckHalf_left.source_eq.superset (show s x < 2 * r by linarith [Z.pos]))))

/-- **Glued operators** in the frames of a metric which changes on the right half only. -/
theorem IsStretchedRight.carried_glued [FiniteDimensional ℝ Λ] {p q p' q' : ℕ}
    (S' : F'.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T'.volume × (Fin q → ℝ))
    (S'' : F''.imaginaryForms.jets × (Fin p' → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T''.volume × (Fin q' → ℝ)) (l : Λ) {A : X → FormSpace}
    (hA : F.theory.IsField A) : carried (P.frameJets hC hG) (P.frameValues hC hG)
      ((Z.swap.pieces (ImaginaryForm 4) hR hL).glued (P.operator l A) (together S'' S')) =
      (h.neck.swap.pieces (ImaginaryForm 4) hR' hL').glued
        ((P.stretch hC hG).operator l (G.components A))
        (together (carried (P''.frameJets hC' hG') (P''.frameValues hC' hG') S'') S') := by
  have h2 : carried (.refl ℝ F'.imaginaryForms.jets) (.refl ℝ (Lp (ImaginaryForm 4) 2 T'.volume))
      S' = S' := ContinuousLinearMap.ext fun _ => rfl
  have h3 := carried_together (P''.frameJets hC' hG') (P''.frameValues hC' hG')
    (.refl ℝ F'.imaginaryForms.jets) (.refl ℝ (Lp (ImaginaryForm 4) 2 T'.volume)) S'' S'
  rw [h2] at h3
  exact ((h.isCarried_pieces P P'' hC hG hC' hG').glued_eq _ _).symm.trans
    (congrArg₂ (h.neck.swap.pieces (ImaginaryForm 4) hR' hL').glued
      (P.operator_stretch hC hG l hA).symm h3.symm)

section Invertible

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type} [Finite η] [Finite κ] [Finite κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {Q : Family F Unit} {P₀ : Family F Unit}
  {P' : Family F' Unit} {P₀'' : Family F'' Unit}
  {B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B}}
  {B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}} {A' : L → FormSpace} {A'' : R → FormSpace}
  {p q p' q' : ℕ}
  {S' : F'.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume × (Fin q → ℝ)}
  {S'' : F''.imaginaryForms.jets × (Fin p' → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T''.volume ×
    (Fin q' → ℝ)} {K' : Set L} {K'' : Set R} {S : Slab r} {a c k : ℝ}

omit [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R] [T2Space R]
  [J.Boundaryless] [Finite η] [Finite κ'] in
/-- Constant connections do not change. -/
private theorem isConstant_stretch (hA : W''.IsConstant B' A'') (hG : G'.components A'' = A'')
    (h : ∀ x, 0 < W''.time x → G'.toFun x = 1) : (W''.stretch le_rfl h).IsConstant B' A'' where
  isConnection := hG ▸ (F''.isConnection_components G').2 hA.isConnection
  apply_map k t y ht := by
    rw [W''.stretch_map, mul_zero, add_zero, hA.apply_map k t y ht]

omit [MeasurableSpace E₁] [BorelSpace E₁] [I₁.Boundaryless] [MeasurableSpace L] [BorelSpace L]
  [T2Space L] [J.Boundaryless] [Finite η] [Finite κ] [Finite κ'] in
/-- The data on the right half, where the metric changes. -/
private theorem isSliceHalfAt_stretch (h : Z.IsStretchedRight G G') (hc : 0 ≤ c) (hcr : c < r)
    (hG : ∀ x, 0 < W.time x → G.toFun x = 1) (hG' : ∀ x, 0 < W''.time x → G'.toFun x = 1)
    (h'' : Z.swap.IsSliceHalfAt W'' c P₀ () P₀'' ()) :
    h.neck.swap.IsSliceHalfAt (W''.stretch le_rfl hG') c
      (P₀.stretch (W.isEndSystem.isCompact_le 0) fun x hx => hG x (not_le.1 hx)) ()
      (P₀''.stretch (W''.isEndSystem.isCompact_le 0) fun x hx => hG' x (not_le.1 hx)) () where
  toIsHalfAt := h''.toIsHalfAt.stretchRight_swap h _ _ hc hcr _ _
  metric_eq_one {x} hx := by
    have hx' : 0 < W''.time x := (show 0 < W''.time x - 0 from hx).trans_eq (sub_zero _)
    show (P₀''.metric ()).toFun x * (G'.toFun x)⁻¹ = 1
    rw [hG' x hx', h''.metric_eq_one hx', inv_one, mul_one]
  isSliceTermAfter k := by
    have h1 := W''.isSliceTermAfter_stretch le_rfl hG' (h''.isSliceTermAfter k)
    rw [sub_zero, max_eq_left hc] at h1
    intro A hA t y ht
    refine Eq.trans ?_ (h1 A hA t y ht)
    conv_lhs => rw [← G'.components_components_inv A]
    exact congrFun (P₀''.term_stretch _ _ () _) _

/-- The linearised equation on the right half. -/
private theorem corner_carried_frame {C' : Set R} (hC' : IsCompact C')
    (hG' : ∀ x ∉ C', G'.toFun x = 1) (g'' : G'.components A'' = A'')
    (f'' : F''.theory.IsField A'') (c'' : corner S'' = P₀''.operator () A'') :
    corner (carried (P₀''.frameJets hC' hG') (P₀''.frameValues hC' hG') S'') =
      (P₀''.stretch hC' hG').operator () A'' := by
  rw [corner_carried, c'']
  exact (P₀''.operator_stretch hC' hG' () f'').symm.trans (congrArg _ g'')

variable
  {U : (F''.stretch G').imaginaryForms.jets × (Fin p' → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2
    (T''.stretch G').volume × (Fin q' → ℝ)}

/-- **Operators which are glued over a longer neck** are invertible, if the one on the right half is
so in the frames of another metric. -/
theorem IsStretchedRight.isInvertible_glued (h : Z.IsStretchedRight G G')
    (hX : Z.JoinsEnds F W' W'') (hW : Z.HasOuterEnds W' W'' W) (S : Slab r) (ha : 0 ≤ a)
    (hc : 0 < c) (hS : c ≤ S.lower) (hS' : S.upper ≤ 2 * r - c)
    (hG : ∀ x, 0 < W.time x → G.toFun x = 1) (hG' : ∀ x, 0 < W''.time x → G'.toFun x = 1)
    (h' : Z.IsSliceHalfAt W' c P₀ () P' ()) (h'' : Z.swap.IsSliceHalfAt W'' c P₀ () P₀'' ())
    (hQ : Z.IsLengthOf S (P₀.metric ()) (P₀.term ()) a Q) (hB : ∀ k, B (.inl k) = B' (.inl k))
    (hA' : W'.IsConstant B A') (hA'' : W''.IsConstant B' A'') (g'' : G'.components A'' = A'')
    (g : G.components (Z.glue A' A'') = Z.glue A' A'') (c' : corner S' = P'.operator () A')
    (c'' : corner S'' = P₀''.operator () A'')
    (hU : U = carried
      (P₀''.frameJets (W''.isEndSystem.isCompact_le 0) fun x hx => hG' x (not_le.1 hx))
      (P₀''.frameValues (W''.isEndSystem.isCompact_le 0) fun x hx => hG' x (not_le.1 hx)) S'')
    (i' : IsInvertibleBy S' k) (i'' : IsInvertibleBy U k) (l' : LivesIn K' S') (l'' : LivesIn K'' U)
    (hK' : ∀ x ∈ K', s x < r / 2 ∧ s x < S.lower)
    (hK'' : ∀ x ∈ K'', s' x < r / 2 ∧ s' x < 2 * r - S.upper) (hk : 4 ≤ k)
    (hr : 8 * neckSlope ≤ r + a / 2 - c)
    (hkr : 640 * k ^ 2 * neckSlope * symbolBound ≤ r + a / 2 - c)
    {hL : F'.imaginaryForms.IsIdentification F.imaginaryForms Z.left}
    {hR : F''.imaginaryForms.IsIdentification F.imaginaryForms Z.right} :
    ((Z.swap.pieces (ImaginaryForm 4) hR hL).glued (Q.operator () (Z.glue A' A''))
      (together S'' S')).IsInvertible := by
  have hcr : c < r := by linarith [S.lt]
  have f' := P'.isField_of_isInvertible (z := ((), A')) c' i'.isInvertible
  have f'' := P₀''.isField_of_isInvertible (z := ((), A'')) c''
    (isInvertible_of_carried (hU ▸ i''.isInvertible))
  have hX₁ := hX.stretchRight h hG'
  have hC := W.isEndSystem.isCompact_le 0
  have hGC (x) (hx : x ∉ {x | W.time x ≤ 0}) : G.toFun x = 1 := hG x (not_le.1 hx)
  have hC' := W''.isEndSystem.isCompact_le 0
  have hGC' (x) (hx : x ∉ {x | W''.time x ≤ 0}) : G'.toFun x = 1 := hG' x (not_le.1 hx)
  have e' : h.neck.IsSliceHalfAt W' c (P₀.stretch hC hGC) () P' () :=
    ⟨h'.toIsHalfAt.stretchRight h hC hGC hc.le hcr, h'.metric_eq_one, h'.isSliceTermAfter⟩
  have eQ : h.neck.IsLengthOf S ((P₀.stretch hC hGC).metric ()) ((P₀.stretch hC hGC).term ()) a
      (Q.stretch hC hGC) := by
    have h1 := IsLengthOf.stretchRight h hC hGC hX hG' ha hQ
    refine ⟨h1.metric_eq, fun {A} hA => (h1.term_eq hA).trans ?_⟩
    conv_rhs => rw [← G.components_components_inv A, P₀.term_stretch hC hGC]
  have h1 := hX₁.isInvertibleBy_longer (hW.stretchRight h hG' hG) S ha hc hS hS' e'
    (isSliceHalfAt_stretch h hc.le hcr hG hG' h'') eQ
    ((W.stretch le_rfl hG).isEndSystem.isCompact_le 0) (fun x hx => hX₁.longer_eq_one_of_time_pos S
      ha (hW.stretchRight h hG' hG) x (not_le.1 hx)) hB hA' (isConstant_stretch hA'' g'' hG') c'
    (hU ▸ corner_carried_frame hC' hGC' g'' f'' c'')
    i' i'' l' l'' hK' hK'' hk hr hkr (hL := hX₁.isIdentification_forms_left)
    (hR := hX₁.isIdentification_forms_right)
  have h2 := isInvertible_of_carried h1.isInvertible
  refine isInvertible_of_carried (a := Q.frameJets hC hGC) (b := Q.frameValues hC hGC) ?_
  rw [h.carried_glued Q P₀'' hC hGC hC' hGC' _ _ _
    (Z.isField_glue hX.isIdentification_left hX.isIdentification_right f' f'')
    (hL' := hX₁.isIdentification_forms_left) (hR' := hX₁.isIdentification_forms_right), ← hU, g]
  exact h2

omit [Finite η] [Finite κ] [Finite κ'] in
/-- The further unknowns and equations of a glued operator, in the frames of the longer neck. -/
theorem JoinsEnds.livesIn_longer (hX : Z.JoinsEnds F W' W'') (S : Slab r) (ha : 0 ≤ a)
    (hC : IsCompact C) (hGC : ∀ x ∉ C, (Z.longer S a).toFun x = 1) (l' : LivesIn K' S')
    (l'' : LivesIn K'' S'') (hK' : ∀ x ∈ K', s x < r / 2 ∧ s x < S.lower)
    (hK'' : ∀ x ∈ K'', s' x < r / 2 ∧ s' x < 2 * r - S.upper)
    {hL : F'.imaginaryForms.IsIdentification F.imaginaryForms Z.left}
    {hR : F''.imaginaryForms.IsIdentification F.imaginaryForms Z.right} {A : X → FormSpace}
    (hA : F.theory.IsField A)
    {U : (F.stretch (Z.longer S a)).imaginaryForms.jets × (Fin (p' + p) → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 (T.stretch (Z.longer S a)).volume × (Fin (q' + q) → ℝ)}
    (hU : U = carried (Q.frameJets hC hGC) (Q.frameValues hC hGC)
      ((Z.swap.pieces (ImaginaryForm 4) hR hL).glued (Q.operator () A) (together S'' S'))) :
    LivesIn (Z.right '' K'' ∪ Z.left '' K') U := by
  have h0 := hX.agreeOn_lengthened S ha hK' hK''
  have h1 := Q.carried_glued hC hGC h0.2
    (show Z.swap.swap.AgreeOn (hX.lengthened S ha).swap.swap K' from h0.1) l'' l' () hA
    (hL := hR) (hR := hL)
    (hL₁ := (hX.joinsEnds_lengthened S ha).isIdentification_forms_right)
    (hR₁ := (hX.joinsEnds_lengthened S ha).isIdentification_forms_left)
  rw [hU.trans h1]
  refine ((hX.lengthened S ha).swap.livesIn_glued _ _ l'' l' _).mono (union_subset_union ?_ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, ((h0.2 x hx).2.2.self_of_nhds.1).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, ((h0.1 x hx).2.2.self_of_nhds.1).symm⟩

end Invertible

end LongNeck

end FurtherProofs.Orbifold
