/-
The signs of glued operators on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LongerGlueing
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.UniversalSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SameMetric

/-!
# The signs of glued operators on long necks

The linearised equations over the halves of a long neck have borders which make them invertible, and
the borders live before the neck.  If the neck is long, then the linearised equation over the whole
with the glued border has the product of their signs, up to the sign of the neck.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.eventually_isInvertible_glued`: the glued
  operators are invertible.
* `FurtherProofs.InstantonKnot.LongNeck.IsNeckSign.eventually_sign_glued`: **the signs of glued
  operators**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

open QuaternionBundle.Ends

/-- The operator which is carried over by isomorphisms is invertible only if the given one is. -/
theorem isInvertible_of_carried {E F E' F' U V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V] {a : E ≃L[ℝ] E'} {b : F ≃L[ℝ] F'}
    {S : E × U →L[ℝ] F × V} (h : (carried a b S).IsInvertible) : S.IsInvertible := by
  refine (congrArg ContinuousLinearMap.IsInvertible ?_).mp
    (isInvertible_carried (a := a.symm) (b := b.symm) h)
  ext x <;> simp [carried]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R]
  [T2Space R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {s : L → ℝ} {s' : R → ℝ} {r c : ℝ} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type} [Finite η] [Finite κ] [Finite κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {X : LongNeck T' s T'' s' T r}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}
  {Q : Perturbation F} {Q' : Perturbation F'} {Q'' : Perturbation F''}
  {u : κ ⊕ κ' → ℕ} {u' : η ⊕ κ → ℕ} {u'' : η ⊕ κ' → ℕ}
  {d : ∀ k, (Sum.elim N N' k).CriticalClass → ZMod 2}
  {d' : ∀ k, (Sum.elim K N k).CriticalClass → ZMod 2}
  {d'' : ∀ k, (Sum.elim K N' k).CriticalClass → ZMod 2} {o : ∀ k, (Sum.elim N N' k).Signs}
  {o' : ∀ k, (Sum.elim K N k).Signs} {o'' : ∀ k, (Sum.elim K N' k).Signs}
  {hX : X.JoinsEnds F W' W''} {hW : X.HasOuterEnds W' W'' W} {S : Slab r} {ι : Type*}
  {l : Filter ι} {a : ι → ℝ} {ha : ∀ i, 0 ≤ a i} {σ : W.SignSystem Q u d o}
  {σ' : W'.SignSystem Q' u' d' o'} {σ'' : W''.SignSystem Q'' u'' d'' o''} {χ : ι → ℤ}
  {P : Family F Unit} {D : ι → Family F Unit} {P' : Family F' Unit} {P'' : Family F'' Unit}
  {B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B}}
  {B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}} {A' : L → FormSpace} {A'' : R → FormSpace}
  {p q p' q' : ℕ} {S' : F'.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 T'.volume × (Fin q → ℝ)}
  {S'' : F''.imaginaryForms.jets × (Fin p' → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 T''.volume × (Fin q' → ℝ)} {K' : Set L} {K'' : Set R}

omit [FiniteDimensional ℝ E₁] in
/-- Forms of class `L²_1` are in `L⁴`. -/
private theorem exists_isEmbedded {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
    (W : F.Ends N ε) : ∃ C, F.imaginaryForms.IsEmbedded C :=
  W.isEndSystem.exists_isSobolevPiece_univ.imp' _ fun _ => F.imaginaryForms.isEmbedded

/-- The linearised equations split as the neck becomes longer. -/
private theorem isSplitting_longer (hl : Tendsto a l atTop) (hc : 0 < c) (hS : c ≤ S.lower)
    (hS' : S.upper ≤ 2 * r - c) (h' : X.IsSliceHalfAt W' c P () P' ())
    (h'' : X.swap.IsSliceHalfAt W'' c P () P'' ())
    (hD : ∀ i, X.IsLengthOf S (P.metric ()) (P.term ()) (a i) (D i))
    (hB : ∀ k, B (.inl k) = B' (.inl k)) (hA' : W'.IsConstant B A') (hA'' : W''.IsConstant B' A'')
    (f' : F'.theory.IsField A') (f'' : F''.theory.IsField A'') :
    IsSplitting l (fun i => (hX.lengthened S (ha i)).pieces (ImaginaryForm 4)
      (hX.joinsEnds_lengthened S (ha i)).isIdentification_forms_left
      (hX.joinsEnds_lengthened S (ha i)).isIdentification_forms_right)
      (fun i => (hX.longerFrames hW S (ha i) (D i)).operator () (X.glue A' A''))
        ((P'.operator () A').prodMap (P''.operator () A'')) := by
  have hcr : c < r := by linarith [S.lt]
  have hG := W.isEndSystem.isCompact_le 0
  have hGX (i) (x) (hx : x ∉ {x | W.time x ≤ 0}) : (X.longer S (a i)).toFun x = 1 :=
    hX.longer_eq_one_of_time_pos S (ha i) hW x (not_le.1 hx)
  refine isSplitting_of_isSliceHalfAt
    (tendsto_atTop_add_const_left _ _ (hl.atTop_div_const two_pos))
    (fun i => hX.joinsEnds_lengthened S (ha i)) hc
    (fun i => hcr.trans_le (le_add_of_nonneg_right (div_nonneg (ha i) two_pos.le)))
    (fun i => h'.lengthened_left hX S (ha i) hc.le hS hS'
      (fun y => congrArg (·.toFun y) (hD i).metric_eq) (fun _ => (hD i).term_eq) hG (hGX i))
    (fun i => h''.lengthened_right hX S (ha i) hc.le hS hS'
      (fun y => congrArg (·.toFun y) (hD i).metric_eq) (fun _ => (hD i).term_eq) hG (hGX i))
    (fun i => exists_isEmbedded (hX.longerEnds hW S (ha i))) (exists_isEmbedded W')
    (exists_isEmbedded W'') (fun i => ?_) f' f'' (fun i x hx => ?_) fun i x hx => ?_
  · rw [← hX.components_glue hB hA' hA'' S (ha i)]
    exact (F.isField_components hG (hGX i)).2
      (X.isField_glue hX.isIdentification_left hX.isIdentification_right f' f'')
  · rw [← hX.glue_lengthened hB hA' hA'' S (ha i)]
    exact (hX.joinsEnds_lengthened S (ha i)).glue_left hB hA' hA'' (by linarith [X.pos, ha i])
  · rw [← hX.glue_lengthened hB hA' hA'' S (ha i)]
    exact (hX.joinsEnds_lengthened S (ha i)).glue_right hB hA' hA'' (by linarith [X.pos, ha i])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁]
  [BorelSpace E₁] [I₁.Boundaryless] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [I₂.Boundaryless]
  [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R] [T2Space R] [J.Boundaryless] [Finite η]
  [Finite κ] [Finite κ'] in
/-- **Before the slab** the longer neck has the same halves. -/
theorem JoinsEnds.agreeOn_lengthened (hX : X.JoinsEnds F W' W'') (S : Slab r) {b : ℝ} (hb : 0 ≤ b)
    (hK' : ∀ x ∈ K', s x < r / 2 ∧ s x < S.lower)
    (hK'' : ∀ x ∈ K'', s' x < r / 2 ∧ s' x < 2 * r - S.upper) :
    X.AgreeOn (hX.lengthened S hb) K' ∧ X.swap.AgreeOn (hX.lengthened S hb).swap K'' := by
  refine ⟨fun x hx => ⟨(hK' x hx).1, by linarith [(hK' x hx).1], ?_⟩,
    fun x hx => ⟨(hK'' x hx).1, by linarith [(hK'' x hx).1], ?_⟩⟩
  · filter_upwards [X.isNeckTime_left.contMDiff.continuous.continuousAt.eventually_lt_const
      (hK' x hx).2] with y hy using hX.lengthened_left_eq S hb hy.le
  · filter_upwards [X.isNeckTime_right.contMDiff.continuous.continuousAt.eventually_lt_const
      (hK'' x hx).2] with y hy using hX.lengthened_right_eq S hb hy.le

omit [Finite η] in
/-- The sign of a glued operator in the frames of a longer neck. -/
private theorem sign_longer {b : ℝ} (hb : 0 ≤ b) {D : Family F Unit} (hDQ : D.IsOver W Q)
    {A : M → FormSpace} (hXA : (X.longer S b).components A = A)
    {x : ∀ k, (Sum.elim N N' k).CriticalClass} (hA : A ∈ W.withLimits x)
    (hA' : A ∈ (hX.longerEnds hW S hb).withLimits x) (hf : F.theory.IsField A) (l' : LivesIn K' S')
    (l'' : LivesIn K'' S'')
    (hK' : ∀ x ∈ K', s x < r / 2 ∧ s x < S.lower)
    (hK'' : ∀ x ∈ K'', s' x < r / 2 ∧ s' x < 2 * r - S.upper)
    {hL : F'.imaginaryForms.IsIdentification F.imaginaryForms X.left}
    {hR : F''.imaginaryForms.IsIdentification F.imaginaryForms X.right}
    (hU : ContDiff ℝ ∞ fun _ : Unit × Unit => ()) :
    (hX.longerSigns hW S hb σ (hDQ.comp hU) x).sign ⟨(((), ()), A), hA'⟩
      (((hX.lengthened S hb).pieces (ImaginaryForm 4)
        (hX.joinsEnds_lengthened S hb).isIdentification_forms_left
        (hX.joinsEnds_lengthened S hb).isIdentification_forms_right).swap.glued
          ((hX.longerFrames hW S hb (D.comp hU)).operator ((), ()) A) (together S'' S')) =
      (σ.signs hDQ x).sign ⟨((), A), hA⟩
        ((X.swap.pieces (ImaginaryForm 4) hR hL).glued (D.operator () A) (together S'' S')) := by
  have k' := (hX.agreeOn_lengthened S hb hK' hK'').1
  have k'' := (hX.agreeOn_lengthened S hb hK' hK'').2
  have h1 := σ.sign_stretch_glued (W.isEndSystem.isCompact_le 0)
    (fun x hx => hX.longer_eq_one_of_time_pos S hb hW x (not_le.1 hx)) k''
    (show X.swap.swap.AgreeOn (hX.lengthened S hb).swap.swap K' from k') (hL := hR) (hR := hL)
    (hL₁ := (hX.joinsEnds_lengthened S hb).isIdentification_forms_right)
    (hR₁ := (hX.joinsEnds_lengthened S hb).isIdentification_forms_left) l'' l' (hDQ.comp hU)
    (hX.longer_eq_one_of_time_pos S hb hW) (l := ((), ())) hA (hXA.symm ▸ hA')
  simp only [hXA] at h1
  rw [pieces_swap] at h1
  obtain ⟨_, hC⟩ := exists_isEmbedded W
  have h2 := D.agreesAt_comp hU ((), ())
  refine h1.trans ((σ.sign_eq (hDQ.comp hU) hDQ h2 x hA _).trans ?_)
  rw [h2.operator_eq hf hC]

/-- **Operators which are glued over long necks** are invertible. -/
theorem JoinsEnds.eventually_isInvertible_glued (hX : X.JoinsEnds F W' W'')
    (hW : X.HasOuterEnds W' W'' W) (ha : ∀ i, 0 ≤ a i) (hl : Tendsto a l atTop) (hc : 0 < c)
    (hS : c ≤ S.lower) (hS' : S.upper ≤ 2 * r - c) (h' : X.IsSliceHalfAt W' c P () P' ())
    (h'' : X.swap.IsSliceHalfAt W'' c P () P'' ())
    (hD : ∀ i, X.IsLengthOf S (P.metric ()) (P.term ()) (a i) (D i))
    (hB : ∀ k, B (.inl k) = B' (.inl k)) (hA' : W'.IsConstant B A') (hA'' : W''.IsConstant B' A'')
    (c' : corner S' = P'.operator () A') (c'' : corner S'' = P''.operator () A'')
    (i' : S'.IsInvertible) (i'' : S''.IsInvertible) (l' : LivesIn K' S') (l'' : LivesIn K'' S'')
    (hK' : ∀ x ∈ K', s x < r / 2 ∧ s x < S.lower)
    (hK'' : ∀ x ∈ K'', s' x < r / 2 ∧ s' x < 2 * r - S.upper)
    {hL : F'.imaginaryForms.IsIdentification F.imaginaryForms X.left}
    {hR : F''.imaginaryForms.IsIdentification F.imaginaryForms X.right} :
    ∀ᶠ i in l, ((X.swap.pieces (ImaginaryForm 4) hR hL).glued ((D i).operator () (X.glue A' A''))
      (together S'' S')).IsInvertible := by
  obtain ⟨k', hk'⟩ := exists_isInvertibleBy i'
  obtain ⟨k'', hk''⟩ := exists_isInvertibleBy i''
  set k := max 4 (max k' k'')
  have h1 : Tendsto (fun i => r + a i / 2 - c) l atTop := tendsto_atTop_add_const_right _ _
    (tendsto_atTop_add_const_left _ _ (hl.atTop_div_const two_pos))
  filter_upwards [h1.eventually_ge_atTop (8 * neckSlope),
    h1.eventually_ge_atTop (640 * k ^ 2 * neckSlope * symbolBound)] with i h2 h3
  exact isInvertible_of_carried (hX.isInvertibleBy_longer hW S (ha i) hc hS hS' h' h'' (hD i)
    (W.isEndSystem.isCompact_le 0) (fun x hx => hX.longer_eq_one_of_time_pos S (ha i) hW x
      (not_le.1 hx)) hB hA' hA'' c' c'' (hk'.mono ((le_max_left _ _).trans (le_max_right _ _)))
    (hk''.mono ((le_max_right _ _).trans (le_max_right _ _))) l' l'' hK' hK'' (le_max_left _ _) h2
    h3).isInvertible

/-- The sign of a glued operator at the constant connections with the limits `B` and `B'`. -/
private theorem eventually_sign_glued_of_limits (hχ : IsNeckSign hX hW S l ha σ σ' σ'' χ)
    (hl : Tendsto a l atTop) (hc : 0 < c) (hS : c ≤ S.lower) (hS' : S.upper ≤ 2 * r - c)
    (h' : X.IsSliceHalfAt W' c P () P' ()) (h'' : X.swap.IsSliceHalfAt W'' c P () P'' ())
    (hD : ∀ i, X.IsLengthOf S (P.metric ()) (P.term ()) (a i) (D i)) (hDQ : ∀ i, (D i).IsOver W Q)
    (hP' : P'.IsOver W' Q') (hP'' : P''.IsOver W'' Q'') (hB : ∀ k, B (.inl k) = B' (.inl k))
    (hA' : W'.IsConstant B A') (hA'' : W''.IsConstant B' A'')
    (c' : corner S' = P'.operator () A') (c'' : corner S'' = P''.operator () A'')
    (i' : S'.IsInvertible) (i'' : S''.IsInvertible) (l' : LivesIn K' S')
    (l'' : LivesIn K'' S'') (hK' : ∀ x ∈ K', s x < r / 2 ∧ s x < S.lower)
    (hK'' : ∀ x ∈ K'', s' x < r / 2 ∧ s' x < 2 * r - S.upper)
    {hL : F'.imaginaryForms.IsIdentification F.imaginaryForms X.left}
    {hR : F''.imaginaryForms.IsIdentification F.imaginaryForms X.right}
    (hA : X.glue A' A'' ∈ W.withLimits fun k => ⟦outerLimits B B' k⟧) :
    ∀ᶠ i in l, (σ.signs (hDQ i) _).sign ⟨((), X.glue A' A''), hA⟩
      ((X.swap.pieces (ImaginaryForm 4) hR hL).glued ((D i).operator () (X.glue A' A''))
        (together S'' S')) = (-1) ^ (p' * (p + q)) * χ i *
          ((σ''.signs hP'' _).sign ⟨((), A''), W''.near_subset _ hA''.mem_near⟩ S'' *
            (σ'.signs hP' _).sign ⟨((), A'), W'.near_subset _ hA'.mem_near⟩ S') := by
  have f' := P'.isField_of_isInvertible (z := ((), A')) c' i'
  have f'' := P''.isField_of_isInvertible (z := ((), A'')) c'' i''
  have hf := X.isField_glue hX.isIdentification_left hX.isIdentification_right f' f''
  have hU : ContDiff ℝ ∞ fun _ : Unit × Unit => () := contDiff_const
  have hG := W.isEndSystem.isCompact_le 0
  have hGX (i) (x) (hx : x ∉ {x | W.time x ≤ 0}) : (X.longer S (a i)).toFun x = 1 :=
    hX.longer_eq_one_of_time_pos S (ha i) hW x (not_le.1 hx)
  have e' (i) := h'.lengthened_left hX S (ha i) hc.le hS hS'
    (fun y => congrArg (·.toFun y) (hD i).metric_eq) (fun _ => (hD i).term_eq) hG (hGX i)
  have e'' (i) := h''.lengthened_right hX S (ha i) hc.le hS hS'
    (fun y => congrArg (·.toFun y) (hD i).metric_eq) (fun _ => (hD i).term_eq) hG (hGX i)
  obtain ⟨U', hU', U'', hU'', h2⟩ := hχ hP' hP'' (fun _ _ => h'.metric_eq_one)
    (fun _ _ => h''.metric_eq_one) (fun i => (hDQ i).comp hU)
    (.of_forall fun i l' l'' => ⟨c, hc.le, by linarith [S.lt, ha i],
      ⟨(e' i).metric_eq, (e' i).term_eq⟩, ⟨(e'' i).metric_eq, (e'' i).term_eq⟩⟩) () () B B' hB
  obtain ⟨δ, hδ, h3⟩ := h2 ⟨((), A''), mem_of_mem_nhds hU'', hA''.mem_near⟩
    ⟨((), A'), mem_of_mem_nhds hU', hA'.mem_near⟩ p' q' p q S'' S' c'' c' i'' i'
  filter_upwards [h3, isSplitting_longer (hX := hX) (hW := hW) (ha := ha) hl hc hS hS' h' h'' hD hB
    hA' hA'' f' f'' δ hδ] with i h5 h6
  have h8 := (hX.hasOuterEnds_lengthened S (ha i) hW).isConstant_glue
    (hX.joinsEnds_lengthened S (ha i)) hB hA' hA''
  rw [hX.glue_lengthened hB hA' hA'' S (ha i)] at h8
  have h7 := hX.components_glue hB hA' hA'' S (ha i)
  obtain ⟨_, hC⟩ := exists_isEmbedded (hX.longerEnds hW S (ha i))
  have h9 : (hX.longerFrames hW S (ha i) ((D i).comp hU)).AgreesAt ((), ())
    (hX.longerFrames hW S (ha i) (D i)) () := ⟨rfl, rfl⟩
  have h10 := h9.operator_eq (h7 ▸ (F.isField_components hG (hGX i)).2 hf) hC
  exact (sign_longer (hX := hX) (hW := hW) (ha i) (hDQ i) h7 hA
    ((hX.longerEnds hW S (ha i)).near_subset _ h8.mem_near) hf l' l'' hK' hK'' hU).symm.trans
      (h5 ⟨(((), ()), X.glue A' A''), ⟨mem_of_mem_nhds hU', mem_of_mem_nhds hU''⟩, h8.mem_near⟩
        ((congrArg (fun T => Pieces.IsSplit _ T _ δ) h10).mpr h6.swap))

/-- **The sign of a glued operator** for late lengths of the neck. -/
theorem IsNeckSign.eventually_sign_glued (hχ : IsNeckSign hX hW S l ha σ σ' σ'' χ)
    (hl : Tendsto a l atTop) (hc : 0 < c) (hS : c ≤ S.lower) (hS' : S.upper ≤ 2 * r - c)
    (h' : X.IsSliceHalfAt W' c P () P' ()) (h'' : X.swap.IsSliceHalfAt W'' c P () P'' ())
    (hD : ∀ i, X.IsLengthOf S (P.metric ()) (P.term ()) (a i) (D i)) (hDQ : ∀ i, (D i).IsOver W Q)
    (hP' : P'.IsOver W' Q') (hP'' : P''.IsOver W'' Q'') (hB : ∀ k, B (.inl k) = B' (.inl k))
    (hA' : W'.IsConstant B A') (hA'' : W''.IsConstant B' A'')
    (c' : corner S' = P'.operator () A') (c'' : corner S'' = P''.operator () A'')
    (i' : S'.IsInvertible) (i'' : S''.IsInvertible) (l' : LivesIn K' S')
    (l'' : LivesIn K'' S'') (hK' : ∀ x ∈ K', s x < r / 2 ∧ s x < S.lower)
    (hK'' : ∀ x ∈ K'', s' x < r / 2 ∧ s' x < 2 * r - S.upper)
    {hL : F'.imaginaryForms.IsIdentification F.imaginaryForms X.left}
    {hR : F''.imaginaryForms.IsIdentification F.imaginaryForms X.right} {x x' x''}
    (hx : X.glue A' A'' ∈ W.withLimits x) (hx' : A' ∈ W'.withLimits x')
    (hx'' : A'' ∈ W''.withLimits x'') :
    ∀ᶠ i in l, (σ.signs (hDQ i) x).sign ⟨((), X.glue A' A''), hx⟩
      ((X.swap.pieces (ImaginaryForm 4) hR hL).glued ((D i).operator () (X.glue A' A''))
        (together S'' S')) = (-1) ^ (p' * (p + q)) * χ i *
          ((σ''.signs hP'' x'').sign ⟨((), A''), hx''⟩ S'' *
            (σ'.signs hP' x').sign ⟨((), A'), hx'⟩ S') := by
  obtain rfl := eq_of_mem_withLimits (W'.near_subset _ hA'.mem_near) hx'
  obtain rfl := eq_of_mem_withLimits (W''.near_subset _ hA''.mem_near) hx''
  obtain rfl := eq_of_mem_withLimits
    (W.near_subset _ (hW.isConstant_glue hX hB hA' hA'').mem_near) hx
  exact eventually_sign_glued_of_limits hχ hl hc hS hS' h' h'' hD hDQ hP' hP'' hB hA' hA'' c' c'' i'
    i'' l' l'' hK' hK'' hx

end FurtherProofs.InstantonKnot.LongNeck
