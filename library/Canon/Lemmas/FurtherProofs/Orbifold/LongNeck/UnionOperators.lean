/-
Operators with given limits over unions of four-orbifolds along long necks.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JoinedTerms
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.UnionCuts
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.GivenLimits

/-!
# Operators over unions with given limits

Some ends of two four-orbifolds are joined in longer and longer necks.  Let operators over the two
orbifolds have limits at the ends which agree on the joined ends.  They are glued to operators over
the whole orbifolds with the limits at the other ends.

## Main result

* `FurtherProofs.Orbifold.LongNeck.isGlueingAlong_operators`: **operators with given limits** over
  unions.
-/

open scoped Manifold Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot
  (AreJoinedLimits ImaginaryForm IsExhausting IsGlueingAlong IsSplitting Pieces core imaginary
  imaginaryPair imaginarySymbol pairsIn translate valuesIn)
open FurtherProofs.PropertyP (approximable)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

namespace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)

private theorem isSplitting_principalPart (k : κ) : IsSplitting atTop (W.pieces k)
    (fun _ => F.principalPart) (F.principalPart.prodMap
      ((N k).bundle.cylinder.imaginaryForms.diracOperator imaginarySymbol 0)) :=
  W.isEndSystem.isSplitting_diracOperator_zero (Φ := fun k => (W.toEnd k).toEnd)
    (F' := fun k => (N k).bundle.cylinder.imaginaryForms)
    (fun k c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    (fun k => (W.endAt k).isIdentification.forms.restrict _ _) k

private theorem isSplitting_of_mem_approximable
    {C : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hC : C ∈ approximable F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)) (k : κ) :
    IsSplitting atTop (W.pieces k) (fun _ => C) (C.prodMap 0) :=
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M
  W.isEndSystem.isSplitting_of_isSmallFarOut
    (Φ := fun k => (W.toEnd k).toEnd) (F' := (N k).bundle.cylinder.imaginaryForms)
    (fun c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    ((W.endAt k).isIdentification.forms.restrict _ _) (isSmallFarOut_of_mem_approximable _ hC)

variable [Fintype κ]

/-- Terms of order zero are limits of operators of finite rank off the ends. -/
theorem comp_core_mem
    (t : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) (a : Ioi (0 : ℝ)) :
    (t ∘L F.imaginaryForms.jetValue) ∘L core W.pieces a ∈
      approximable F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume) :=
  W.isEndSystem.comp_core_mem (Φ := fun k => (W.toEnd k).toEnd)
    (F' := fun k => (N k).bundle.cylinder.imaginaryForms)
    (fun k c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    (fun k => (W.endAt k).isIdentification.forms.restrict _ _) t a

variable (β : ∀ k, (N k).ZeroTerm)

private theorem exists_sum_eq (a : Ioi (0 : ℝ)) :
    ∃ t : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume,
      ∑ k, (W.pieces k a).attach ((N k).valueTerm (.const ℝ (β k)) ∘L
        (N k).bundle.cylinder.imaginaryForms.jetValue) = t ∘L F.imaginaryForms.jetValue := by
  refine ⟨∑ k, (W.isEndSystem.neck k a.2).swap.isSharedCutoff.symm.cutLp (ImaginaryForm 4) ∘L
    (N k).valueTerm (.const ℝ (β k)) ∘L
      (W.isEndSystem.neck k a.2).swap.isSharedCutoff.cutLp (ImaginaryForm 4), ?_⟩
  rw [ContinuousLinearMap.finsetSum_comp]
  exact Finset.sum_congr rfl fun k _ => (W.isEndSystem.neck k a.2).attach_comp_jetValue _ _ _

/-- Terms over the cylinders which are attached to the ends give an operator with these limits. -/
private theorem eventually_mem : ∀ᶠ a in atTop, F.principalPart + ∑ k, (W.pieces k a).attach
    ((N k).valueTerm (.const ℝ (β k)) ∘L (N k).bundle.cylinder.imaginaryForms.jetValue) ∈
      W.operators β := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M
  have h1 := W.isEndSystem.eventually_add_sum_attach_mem (Φ := fun k => (W.toEnd k).toEnd)
    (F' := fun k => (N k).bundle.cylinder.imaginaryForms) (G := F.imaginaryForms)
    (fun k c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    (fun k => (W.endAt k).isIdentification.forms.restrict _ _) (γ := imaginarySymbol)
    (F := fun k => (N k).bundle.imaginaryPairs) (β := β)
    (L := (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary)))
    (L' := (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4))
  unfold operators
  simp only [W.line_eq]
  exact h1

/-- **Some operator with given limits** is the principal part and a term of order zero. -/
theorem exists_add_mem_operators :
    ∃ t : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume,
      F.principalPart + t ∘L F.imaginaryForms.jetValue ∈ W.operators β := by
  obtain ⟨a, ha⟩ := (W.eventually_mem β).exists
  obtain ⟨t, ht⟩ := W.exists_sum_eq β a
  exact ⟨t, ht ▸ ha⟩

end QuaternionBundle.Ends

namespace LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
  [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ}
  {s' : R → ℝ} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {η κ κ' : Type*}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}

/-- Terms of order zero on joined ends commute with cutting in the neck. -/
private theorem commutes {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
    [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {r : ℝ}
    {X : LongNeck T' s T'' s' T r} (hX : X.JoinsEnds F W' W'') (k : η) {β β' : (K k).ZeroTerm}
    (hβ : β' = β) (a : Ioi (0 : ℝ)) (ha : 3 * a ≤ r) :
    (X.pieces (ImaginaryForm 4) hX.isIdentification_forms_left
      hX.isIdentification_forms_right).Commutes
        (((W'.pieces (.inl k) a).attach ((K k).valueTerm (.const ℝ β) ∘L
          (K k).bundle.cylinder.imaginaryForms.jetValue)).prodMap
            ((W''.pieces (.inl k) a).attach ((K k).valueTerm (.const ℝ β') ∘L
              (K k).bundle.cylinder.imaginaryForms.jetValue))) := by
  subst hβ
  have h1 : X.AreSides (W'.isEndSystem.neck (.inl k) a.2) (W''.isEndSystem.neck (.inl k) a.2)
      ((Homeomorph.addRight (1 * (4 * a - 2 * r))).prodCongr (.refl (K k).Slice)) :=
    W'.isEndSystem.areSides_neck W''.isEndSystem (f₁ := Sum.inl) (f₂ := Sum.inl) hX.isEndTime_left
      hX.isEndTime_right (k := k) (k' := k) (σ := id) rfl (fun p hp => by
        have h1 : 1 * p.1 ∈ Ioo 3 (2 * r + 3) := hp
        rw [one_mul] at h1
        refine (hX.apply_neck k p.1 p.2 h1).trans ?_
        show _ = X.right ((W''.endAt (.inl k)).map (p.1 - 1 * (2 * r + 6), p.2))
        rw [one_mul]) a.2 ha (D := W''.isEndSystem.neck (.inl k) a.2) (fun _ => rfl) (fun _ => rfl)
          fun _ => rfl
  have h2 : (K k).valueTerm (.const ℝ β') =
      (K k).bundle.imaginaryPairs.lineTerm (Ψ := (W'.toEnd (.inl k)).toEnd)
        (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary))
        (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4)
          β' := by
    unfold SliceDatum.valueTerm MetricBundle.lineTerm
    rfl
  have h3 (c : ℝ) : (K k).bundle.cylinder.imaginaryForms.IsIdentification
      (K k).bundle.cylinder.imaginaryForms (translate (K k).Slice c) :=
    ((K k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _
  rw [h2]
  exact h1.commutes (Ψ := (W'.toEnd (.inl k)).toEnd) (by norm_num) (by norm_num)
    (K k).bundle.imaginaryPairs _ _ β' (F' := (K k).bundle.cylinder.imaginaryForms) h3
    hX.isIdentification_forms_left hX.isIdentification_forms_right
    (W'.isEndSystem.isIdentification_neck_left (.inl k) a.2 F'.imaginaryForms)
    (W'.isEndSystem.isIdentification_neck_right (.inl k) a.2 h3
      ((W'.endAt (.inl k)).isIdentification.forms.restrict _ _))
    (W''.isEndSystem.isIdentification_neck_left (.inl k) a.2 F''.imaginaryForms)
    (W''.isEndSystem.isIdentification_neck_right (.inl k) a.2 h3
      ((W''.endAt (.inl k)).isIdentification.forms.restrict _ _))

variable {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, OrbifoldSpace I (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {ρ : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (ρ i)}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {β : ∀ k, (Sum.elim K N k).ZeroTerm}
  {β' : ∀ k, (Sum.elim K N' k).ZeroTerm} {β'' : ∀ k, (Sum.elim N N' k).ZeroTerm}

omit [J.Boundaryless] in
private theorem isExhausting (hρ : Tendsto ρ l atTop) (hX : ∀ i, (X i).JoinsEnds (F i) W' W'') :
    IsExhausting l fun i => (X i).pieces (ImaginaryForm 4) (hX i).isIdentification_forms_left
      (hX i).isIdentification_forms_right := by
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
  · rw [l.filter_eq_bot_of_isEmpty]
    exact ⟨⟨0, eventually_bot⟩, fun _ => tendsto_bot, fun _ => tendsto_bot⟩
  · exact isExhausting_pieces (ImaginaryForm 4) X hρ
      (X i).isNeckTime_left.contMDiff.continuous.measurable
      (X i).isNeckTime_right.contMDiff.continuous.measurable _ _

/-- **Operators with given limits** over unions. -/
theorem isGlueingAlong_operators [Fintype η] [Fintype κ] [Fintype κ'] (hρ : Tendsto ρ l atTop)
    (hX : ∀ i, (X i).JoinsEnds (F i) W' W'') (hW : ∀ i, (X i).HasOuterEnds W' W'' (W i))
    (h : AreJoinedLimits β β' β'')
    (hβ : ∀ k, ((Sum.elim K N k).line (.const ℝ (β k))).IsInvertible)
    (hβ' : ∀ k, ((Sum.elim K N' k).line (.const ℝ (β' k))).IsInvertible) :
    IsGlueingAlong l (fun i => (X i).pieces (ImaginaryForm 4)
        (hX i).isIdentification_forms_left (hX i).isIdentification_forms_right)
      (fun i => (W i).operators β'') (W'.operators β) (W''.operators β') := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient I₁ L
  have := OrbifoldSpace.sigmaCompactSpace_quotient I₂ R
  have (i : ι) := OrbifoldSpace.sigmaCompactSpace_quotient I (M i)
  obtain ⟨a, ha, ha'⟩ := ((W'.eventually_mem β).and (W''.eventually_mem β')).exists
  obtain ⟨t₁, h₁⟩ := W'.exists_sum_eq β a
  obtain ⟨t₂, h₂⟩ := W''.exists_sum_eq β' a
  have hβ'' (k : κ ⊕ κ') : ((Sum.elim N N' k).line (.const ℝ (β'' k))).IsInvertible := by
    rcases k with k | k
    · exact (congrArg (fun z => ((N k).line (.const ℝ z)).IsInvertible) (h.left k)).mpr
        (hβ (.inr k))
    · exact (congrArg (fun z => ((N' k).line (.const ℝ z)).IsInvertible) (h.right k)).mpr
        (hβ' (.inr k))
  refine (areUnions hρ hX hW).isGlueingAlong (isExhausting hρ hX)
    (LongNeck.isSplitting_diracOperator_zero X hρ _ _)
    (D₀ := fun S => S.bundle.cylinder.imaginaryForms.diracOperator imaginarySymbol 0) ?_ ?_ ?_ ha
    ha' ?_ ?_ ?_ ?_ ?_ (fun i => (W i).isOperatorClass_operators hβ'')
    (W'.isOperatorClass_operators hβ) (W''.isOperatorClass_operators hβ')
  · exact fun i k => (W i).isSplitting_principalPart k
  · exact fun k => W'.isSplitting_principalPart (.inr k)
  · exact fun k => W''.isSplitting_principalPart (.inr k)
  · exact fun k => congrArg (fun z => (N k).line (.const ℝ z)) (h.left k)
  · exact fun k => congrArg (fun z => (N' k).line (.const ℝ z)) (h.right k)
  · exact fun k => (hρ.eventually_ge_atTop (3 * a)).mono fun i hi =>
      commutes (hX i) k (h.joined k) a hi
  · refine fun i => .of_forall fun b => ?_
    obtain ⟨t, ht⟩ := (X i).exists_eq_comp_jetValue (W := ImaginaryForm 4)
      (hX i).isIdentification_forms_left (hX i).isIdentification_forms_right t₁ t₂
    rw [h₁, h₂, ht]
    exact (W i).comp_core_mem t b
  · exact fun i k C hC => (W i).isSplitting_of_mem_approximable hC k

end LongNeck

end FurtherProofs.Orbifold
