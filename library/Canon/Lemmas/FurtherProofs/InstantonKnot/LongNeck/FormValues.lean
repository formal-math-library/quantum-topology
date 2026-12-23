/-
Values of products of forms at solutions on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.BasicWedge
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NearPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.OuterLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SliceValues

/-!
# Values of products of forms on long necks

On longer and longer necks let solutions tend to glued ones, up to gauge equivalence.  Then the
value of a product of forms on the halves tends to the product of the values.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.tendsto_value`: solutions which tend to glued
  ones.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.tendsto_value_nearPair`: all solutions near a
  pair.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.tendsto_value_zero` and
  `FurtherProofs.InstantonKnot.LongNeck.IsStretching.tendsto_value_nearPair_zero`: the same for
  forms whose degrees are not the numbers of parameters on the halves.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A B : M → FormSpace}

/-- The condition of the slice of the given metric. -/
private theorem deformation_zero_eq (hB : F.IsConnection B) (h : F.theory.fixing 1 A B = 0)
    (x : M) : F.deformation A B x 0 = 0 := by
  have h1 := congrFun h x
  rw [QuaternionBundle.fixing_eq, QuaternionBundle.deformation_stretch isOpen_univ
    (fun _ _ => rfl) (mem_univ _) A (hB.1.isSmoothAt x), scalarPart_apply] at h1
  exact congrArg (fun v : FormSpace => v 0) h1

/-- **Gauge equivalent solutions** have the same value. -/
private theorem value_eq [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {P : Perturbation F} {k : ℕ}
    (h : P.IsRegularPoint k A) (hA : F.theory.IsField A) (hB : F.theory.IsField B)
    (hAB : F.IsGaugeEquivalent B A) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
    {S : Set (M → FormSpace)} {o : (P.family Unit).Signs S} (ho : o.IsInvariant) (hAS : A ∈ S)
    (hBS : B ∈ S) {𝒟 : Set (M → FormSpace)} {Ω : SectionForm M FormSpace k} (hΩ : F.IsBasic 𝒟 Ω)
    (h𝒟 : A ∈ 𝒟) : P.problem.value o.sgn (Ω.onPairs Unit) ((), A) =
      P.problem.value o.sgn (Ω.onPairs Unit) ((), B) := by
  obtain ⟨g, hg⟩ := QuaternionBundle.exists_boundedGaugeGroup hA hB hAB.symm
  have h1 : F.gaugeTransform (fun x => (g⁻¹.1.1 x)⁻¹) A = B :=
    (congrArg (F.gaugeTransform · A) (funext fun x => inv_inv _)).trans hg
  subst h1
  exact (Perturbation.value_gaugeTransform h hA hC g⁻¹ ho hAS hBS hΩ h𝒟).symm

end

namespace LongNeck

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*}
  [TopologicalSpace L] [ChartedSpace H₁ L] [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {a : L → FormSpace} {b : R → FormSpace} {A : ∀ i, M i → FormSpace}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*}

omit [FiniteDimensional ℝ E] in
/-- Connections which converge on the left half belong there to each neighbourhood of the limit. -/
private theorem HasSmoothLimit.eventually_exists_mem {N : κ → SliceDatum J} {ε : κ → ℝ}
    {W : F'.Ends N ε} {f : η → κ} {𝒟 : Set (L → FormSpace)} (hA : HasSmoothLimit l X F' A a)
    (hr : Tendsto r l atTop) (hs : IsEndTime (fun k => (W.toEnd (f k)).toEnd) s)
    (h𝒟 : F'.IsNeighbourhood 𝒟 a) (c : ℝ) :
    ∀ᶠ i in l, ∃ A' ∈ 𝒟, F'.IsConnection A' ∧ ∀ x, W.time x < c → A i ((X i).left x) = A' x := by
  obtain ⟨a', ha', hAa, hlim⟩ := hA
  obtain ⟨C, hC, m, δ, hδ, h⟩ := h𝒟
  filter_upwards [hlim C hC m δ hδ, hAa, hr.eventually_gt_atTop (2 * c), hr.eventually_gt_atTop 0]
    with i h1 h2 h3 h4
  exact ⟨a' i, h _ (ha' i) h1, ha' i, fun x hx => h2 x (hs.lt_of_lt (half_pos h4) (by linarith))⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E₁] [BorelSpace E₁]
  [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L] [SigmaCompactSpace L] [T2Space L]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R]
  [BoundarylessManifold I₂ R] [SigmaCompactSpace R] [T2Space R] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {F : ∀ i, QuaternionBundle (T i)} {P' : Perturbation F'}
  {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)} {k j : ℕ} [J.Boundaryless] [Finite η]
  [Finite κ] [Finite κ'] {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')}
  {Ω' : SectionForm L FormSpace k} {Ψ' : SectionForm L FormSpace (k + 1)}
  {Ω'' : SectionForm R FormSpace j} {Ψ'' : SectionForm R FormSpace (j + 1)}
  {B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B}}
  {B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}}
  {S' : Set (L → FormSpace)} {S'' : Set (R → FormSpace)}
  {S : ∀ i, Set (M i → FormSpace)} {σ : ∀ i, ((P i).family Unit).Signs (S i)}
  (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
    (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
  (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4)
  (ha : P'.problem.IsSolution ((), a)) (hb : P''.problem.IsSolution ((), b))
  (hab : W'.AreMatched W'' a b) (hk : P'.IsRegularPoint k a) (hj : P''.IsRegularPoint j b)
include h hE₁ hE₂ ha hb hab hk hj

set_option linter.unusedSectionVars false in
/-- The values at solutions in the slices of glued solutions and at their transforms. -/
private theorem IsStretching.eventually_value_eq {p q : ℕ} (hpq : k + j = p + q)
    {Ω' : SectionForm L FormSpace p} {Ψ' : SectionForm L FormSpace (p + 1)}
    {Ω'' : SectionForm R FormSpace q} {Ψ'' : SectionForm R FormSpace (q + 1)}
    (hΩ' : F'.IsIntegrand S' Ω' Ψ') (hΩ'' : F''.IsIntegrand S'' Ω'' Ψ'') (haS : a ∈ S')
    (hbS : b ∈ S'') {x : ∀ i, (F i).imaginaryForms.jets} (hx : Tendsto (fun i => ‖x i‖) l (𝓝 0))
    {w : ∀ i, M i → ImaginaryForm 4} (hw : ∀ i, (F i).imaginaryForms.IsJet (x i).1 (w i))
    (h0 : ∀ᶠ i in l, (P i).problem.IsSolution ((), (X i).glue a b + fun y => toForm (w i y)) ∧
      ∀ y, (F i).deformation ((X i).glue a b) (fun y => toForm (w i y)) y 0 = 0)
    (hσ : ∀ i, (σ i).IsInvariant)
    (hA : ∀ᶠ i in l, ((F i).theory.IsField (A i) ∧ A i ∈ S i) ∧
      (X i).glue a b + (fun y => toForm (w i y)) ∈ S i ∧
        (F i).IsGaugeEquivalent (A i) ((X i).glue a b + fun y => toForm (w i y))) :
    ∀ᶠ i in l, (P i).problem.value (σ i).sgn (((X i).wedge Ω' Ω'').onPairs Unit)
      ((), (X i).glue a b + fun y => toForm (w i y)) =
        (P i).problem.value (σ i).sgn (((X i).wedge Ω' Ω'').onPairs Unit) ((), A i) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact eventually_bot
  have i₀ : ι := hl.nonempty.some
  obtain ⟨𝒟', -, hB', -, hn'⟩ := hΩ'.exists_isExtDeriv
  obtain ⟨𝒟'', -, hB'', -, hn''⟩ := hΩ''.exists_isExtDeriv
  obtain ⟨K', hK', hs', -⟩ := hΩ'.exists_isCompact
  obtain ⟨K'', hK'', hs'', -⟩ := hΩ''.exists_isCompact
  obtain ⟨c', hc'⟩ := hK'.bddAbove_image W'.isEndSystem.contMDiff.continuous.continuousOn
  obtain ⟨c'', hc''⟩ := hK''.bddAbove_image W''.isEndSystem.contMDiff.continuous.continuousOn
  obtain ⟨c, hc⟩ := exists_gt (max 0 (max c' c''))
  simp only [max_lt_iff] at hc
  obtain ⟨C', hC'⟩ := W'.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨C'', hC''⟩ := W''.isEndSystem.exists_isSobolevPiece_univ
  have h1 := h.hasSmoothLimit ha hb hx hE₁ hE₂ hw (fun _ => rfl) h0
  obtain ⟨-, hAa, hAb⟩ := h1
  have h1 := hAa.eventually_exists_mem h.tendsto (h.joinsEnds i₀).isEndTime_left (hn' a haS) c
  have h2 := hAb.eventually_exists_mem h.tendsto (h.joinsEnds i₀).isEndTime_right (hn'' b hbS) c
  have h3 := h.eventually_isRegularPoint (A := fun i => (X i).glue a b + fun y => toForm (w i y))
    ha hb hab hx (h0.mono fun i hi => ⟨⟨w i, hw i, rfl⟩, hi.1.isField⟩) hk hj
    (X i₀).isNeckTime_left.contMDiff.continuous.measurable
    (X i₀).isNeckTime_right.contMDiff.continuous.measurable (F'.imaginaryForms.isEmbedded hC')
    (F''.imaginaryForms.isEmbedded hC'')
  rw [hpq] at h3
  filter_upwards [h0, hA, h1, h2, h3, h.tendsto.eventually_ge_atTop 2,
    h.tendsto.eventually_ge_atTop c] with i h0 hA h1 h2 h3 h4 h5
  obtain ⟨C, hC⟩ := (W i).isEndSystem.exists_isSobolevPiece_univ
  exact value_eq h3 h0.1.isField hA.1.1 hA.2.2 ((F i).imaginaryForms.isEmbedded hC) (hσ i) hA.2.1
    hA.1.2 ((h.joinsEnds i).isBasic_wedge hc.1 h4 h5 hB' hB'' hs' hs''
      (fun x hx => (hc' (mem_image_of_mem _ hx)).trans_lt hc.2.1)
      fun x hx => (hc'' (mem_image_of_mem _ hx)).trans_lt hc.2.2) ⟨h1, h2⟩

set_option linter.unusedSectionVars false in
/-- Solutions which tend to glued ones are equivalent to solutions in the slices of these, with the
same values. -/
private theorem IsStretching.exists_slice_value (hC' : ∃ C, F'.HasGap a C)
    (hC'' : ∃ C, F''.HasGap b C) (hB : a ∈ W'.near B) (hB' : b ∈ W''.near B') {p q : ℕ}
    (hpq : k + j = p + q) {Ω' : SectionForm L FormSpace p} {Ψ' : SectionForm L FormSpace (p + 1)}
    {Ω'' : SectionForm R FormSpace q} {Ψ'' : SectionForm R FormSpace (q + 1)}
    (hΩ' : F'.IsIntegrand S' Ω' Ψ') (hΩ'' : F''.IsIntegrand S'' Ω'' Ψ'') (haS : a ∈ S')
    (hbS : b ∈ S'') {o : ∀ i x, ((P i).family Unit).Signs ((W i).withLimits x)}
    (ho : ∀ i x, (o i x).IsInvariant)
    (hA : ∀ᶠ i in l, (P i).problem.IsSolution ((), A i) ∧
      A i ∈ (W i).withLimits fun k => ⟦outerLimits B B' k⟧)
    (hAc : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ i in l, ∃ u ∈ (F i).gaugeGroup,
      (T i).IsClose univ ((F i).gaugeTransform u (A i)) ((X i).glue a b) δ) :
    ∃ (x : ∀ i, (F i).imaginaryForms.jets) (w : ∀ i, M i → ImaginaryForm 4),
      (∀ i, (F i).imaginaryForms.IsJet (x i).1 (w i)) ∧ Tendsto (fun i => ‖x i‖) l (𝓝 0) ∧
      (∀ᶠ i in l, (P i).problem.IsSolution ((), (X i).glue a b + fun y => toForm (w i y)) ∧
        ∀ y, (F i).deformation ((X i).glue a b) (fun y => toForm (w i y)) y 0 = 0) ∧
      (∀ᶠ i in l,
        (X i).glue a b + (fun y => toForm (w i y)) ∈ (W i).near (outerLimits B B')) ∧
      ∀ᶠ i in l, (P i).problem.value (o i fun k => ⟦outerLimits B B' k⟧).sgn
          (((X i).wedge Ω' Ω'').onPairs Unit) ((), (X i).glue a b + fun y => toForm (w i y)) =
        (P i).problem.value (o i fun k => ⟦outerLimits B B' k⟧).sgn
          (((X i).wedge Ω' Ω'').onPairs Unit) ((), A i) := by
  have h1 := h.exists_slice (z' := ((), a)) (z'' := ((), b)) (z := fun i => (((), ()), A i))
    ⟨ha.1, ha.2, rfl⟩ ⟨hb.1, hb.2, rfl⟩ hab hC' hC'' (hA.mono fun i hi => ⟨hi.1.1, hi.1.2, rfl⟩)
    tendsto_const_nhds hAc
  obtain ⟨x, w, hw, hx, h1⟩ := h1
  have h0 : ∀ᶠ i in l, (P i).problem.IsSolution ((), (X i).glue a b + fun y => toForm (w i y)) ∧
      ∀ y, (F i).deformation ((X i).glue a b) (fun y => toForm (w i y)) y 0 = 0 :=
    h1.mono fun i hi => ⟨⟨hi.2.1.1, hi.2.1.2, rfl⟩, deformation_zero_eq
      ((F i).isConnection_toForm (hw i).isSmooth) hi.2.2⟩
  have h2 : ∀ᶠ i in l,
      (X i).glue a b + (fun y => toForm (w i y)) ∈ (W i).near (outerLimits B B') := by
    have h2 := h.eventually_isClose (z' := ((), a)) (z'' := ((), b)) ⟨ha.1, ha.2, rfl⟩
      ⟨hb.1, hb.2, rfl⟩ hab hC' hC'' (x := fun i => (((), ()), x i))
      (z := fun i => (((), ()), (X i).glue a b + fun y => toForm (w i y)))
      (hx.congr fun i => by simp [Prod.norm_mk])
      (h0.mono fun i hi => ⟨⟨w i, hw i, rfl⟩, hi.1.isField⟩) one_pos
    filter_upwards [h0, h2] with i h0 h2
    have h3 := (h0.1.isField.1.1.sub ((X i).isConnection_glue
      (h.joinsEnds i).isIdentification_left (h.joinsEnds i).isIdentification_right
      ha.isField.1 hb.isField.1).1).stronglyMeasurable
    exact (h.hasOuterEnds i).mem_near (h.joinsEnds i) hB hB' ⟨⟨h3.aestronglyMeasurable,
      (h2.eLpNorm_le 2 (.inl rfl)).trans_lt ENNReal.coe_lt_top⟩, h2.exists_norm_le⟩
  refine ⟨x, w, hw, hx, h0, h2, h.eventually_value_eq hE₁ hE₂ ha hb hab hk hj hpq hΩ' hΩ'' haS hbS
    hx hw h0 (fun i => ho i fun k => ⟦outerLimits B B' k⟧) ?_⟩
  filter_upwards [hA, h1, h2] with i hA h1 h2
  exact ⟨⟨hA.1.isField, hA.2⟩, (W i).near_subset _ h2, h1.1⟩

set_option linter.unusedSectionVars false in
/-- **The values of products of forms** at solutions which tend to glued ones. -/
theorem IsStretching.tendsto_value (hC' : ∃ C, F'.HasGap a C) (hC'' : ∃ C, F''.HasGap b C)
    (hB : a ∈ W'.near B) (hB' : b ∈ W''.near B')
    (hΩ' : F'.IsIntegrand S' Ω' Ψ') (hΩ'' : F''.IsIntegrand S'' Ω'' Ψ'') (haS : a ∈ S')
    (hbS : b ∈ S'') {o' : ∀ x, (P'.family Unit).Signs (W'.withLimits x)}
    {o'' : ∀ x, (P''.family Unit).Signs (W''.withLimits x)}
    {o : ∀ i x, ((P i).family Unit).Signs ((W i).withLimits x)} {χ : ι → ℤ}
    (ho : ∀ i x, (o i x).IsInvariant)
    (hχ : Orientation.IsGlued l (fun i => (X i).pieces (ImaginaryForm 4)
      (h.isGluedProblem i).left.isIdentification_imaginaryForms
      (h.isGluedProblem i).right.isIdentification_imaginaryForms) (fun i _ _ => χ i)
      (fun i => (W i).nearSigns (o i) univ (outerLimits B B')) (W'.nearSigns o' univ B)
      (W''.nearSigns o'' univ B'))
    (hA : ∀ᶠ i in l, (P i).problem.IsSolution ((), A i) ∧
      A i ∈ (W i).withLimits fun k => ⟦outerLimits B B' k⟧)
    (hAc : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ i in l, ∃ u ∈ (F i).gaugeGroup,
      (T i).IsClose univ ((F i).gaugeTransform u (A i)) ((X i).glue a b) δ) :
    Tendsto (fun i => coordinateSign (k + j) * (P i).problem.value
        (o i fun k => ⟦outerLimits B B' k⟧).sgn (((X i).wedge Ω' Ω'').onPairs Unit) ((), A i) -
      χ i * (coordinateSign k * P'.problem.value (o' fun k => ⟦B k⟧).sgn (Ω'.onPairs Unit) ((), a) *
        (coordinateSign j * P''.problem.value (o'' fun k => ⟦B' k⟧).sgn (Ω''.onPairs Unit)
          ((), b)))) l (𝓝 0) := by
  obtain ⟨x, w, hw, hx, h0, h2, h3⟩ := h.exists_slice_value hE₁ hE₂ ha hb hab hk hj hC' hC'' hB hB'
    rfl hΩ' hΩ'' haS hbS ho hA hAc
  obtain ⟨𝒟', hd', -, -, hn'⟩ := hΩ'.exists_isExtDeriv
  obtain ⟨𝒟'', hd'', -, -, hn''⟩ := hΩ''.exists_isExtDeriv
  obtain ⟨K', hK', hs', -⟩ := hΩ'.exists_isCompact
  obtain ⟨K'', hK'', hs'', -⟩ := hΩ''.exists_isCompact
  let z' : T'.FieldSpace {z : Unit × (L → FormSpace) | z.1 ∈ univ ∧ z.2 ∈ W'.near B} :=
    ⟨((), a), trivial, hB⟩
  let z'' : T''.FieldSpace {z : Unit × (R → FormSpace) | z.1 ∈ univ ∧ z.2 ∈ W''.near B'} :=
    ⟨((), b), trivial, hB'⟩
  have e1 : (o' fun k => ⟦B k⟧).sgn ((), a) (P'.problem.framedLinearization ((), a) k) =
      (W'.nearSigns o' univ B).signOf z' (P'.problem.framedLinearization ((), a) k) :=
    dif_pos (W'.near_subset B hB)
  have e2 : (o'' fun k => ⟦B' k⟧).sgn ((), b) (P''.problem.framedLinearization ((), b) j) =
      (W''.nearSigns o'' univ B').signOf z'' (P''.problem.framedLinearization ((), b) j) :=
    dif_pos (W''.near_subset B' hB')
  have h4 := h.tendsto_value_slice (σ := fun i => (o i fun k => ⟦outerLimits B B' k⟧).sgn) ha hb hab
    hk hj hx hE₁ hE₂ hw (fun _ => rfl) h0 hd' hd'' hK' hK'' hs' hs'' (hn' a haS) (hn'' b hbS) hχ
    (z' := z') (z'' := z'') rfl rfl e1 e2
    (h2.mono fun i hi => ⟨⟨((), _), trivial, hi⟩, rfl, dif_pos ((W i).near_subset _ hi)⟩)
  refine h4.congr' (h3.mono fun i hi => ?_)
  rw [hi]

set_option linter.unusedSectionVars false in
/-- **The values of products of forms of other degrees** at solutions which tend to glued ones. -/
theorem IsStretching.tendsto_value_zero (hC' : ∃ C, F'.HasGap a C) (hC'' : ∃ C, F''.HasGap b C)
    (hB : a ∈ W'.near B) (hB' : b ∈ W''.near B') {p q : ℕ} (hpq : k + j = p + q) (hp : k ≠ p)
    {Ω' : SectionForm L FormSpace p} {Ψ' : SectionForm L FormSpace (p + 1)}
    {Ω'' : SectionForm R FormSpace q} {Ψ'' : SectionForm R FormSpace (q + 1)}
    (hΩ' : F'.IsIntegrand S' Ω' Ψ') (hΩ'' : F''.IsIntegrand S'' Ω'' Ψ'') (haS : a ∈ S')
    (hbS : b ∈ S'') {o : ∀ i x, ((P i).family Unit).Signs ((W i).withLimits x)}
    (ho : ∀ i x, (o i x).IsInvariant)
    (hA : ∀ᶠ i in l, (P i).problem.IsSolution ((), A i) ∧
      A i ∈ (W i).withLimits fun k => ⟦outerLimits B B' k⟧)
    (hAc : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ i in l, ∃ u ∈ (F i).gaugeGroup,
      (T i).IsClose univ ((F i).gaugeTransform u (A i)) ((X i).glue a b) δ) :
    Tendsto (fun i => (P i).problem.value (o i fun k => ⟦outerLimits B B' k⟧).sgn
      (((X i).wedge Ω' Ω'').onPairs Unit) ((), A i)) l (𝓝 0) := by
  obtain ⟨x, w, hw, hx, h0, h2, h3⟩ := h.exists_slice_value hE₁ hE₂ ha hb hab hk hj hC' hC'' hB hB'
    hpq hΩ' hΩ'' haS hbS ho hA hAc
  obtain ⟨𝒟', hd', -, -, hn'⟩ := hΩ'.exists_isExtDeriv
  obtain ⟨𝒟'', hd'', -, -, hn''⟩ := hΩ''.exists_isExtDeriv
  obtain ⟨K', hK', hs', -⟩ := hΩ'.exists_isCompact
  obtain ⟨K'', hK'', hs'', -⟩ := hΩ''.exists_isCompact
  exact (h.tendsto_value_slice_zero ha hb hab hk hj hx hE₁ hE₂ hw (fun _ => rfl) h0 hpq hp hd' hd''
    hK' hK'' hs' hs'' (hn' a haS) (hn'' b hbS)
    (o := fun i => (W i).nearSigns (o i) univ (outerLimits B B'))
    (h2.mono fun i hi => ⟨⟨((), _), trivial, hi⟩, rfl, dif_pos ((W i).near_subset _ hi)⟩)).congr' h3

set_option linter.unusedSectionVars false in
/-- **The values of products of forms** at the solutions near a pair. -/
theorem IsStretching.tendsto_value_nearPair (hC' : ∃ C, F'.HasGap a C) (hC'' : ∃ C, F''.HasGap b C)
    (hB : a ∈ W'.near B) (hB' : b ∈ W''.near B')
    (hΩ' : F'.IsIntegrand S' Ω' Ψ') (hΩ'' : F''.IsIntegrand S'' Ω'' Ψ'') (haS : a ∈ S')
    (hbS : b ∈ S'') {o' : ∀ x, (P'.family Unit).Signs (W'.withLimits x)}
    {o'' : ∀ x, (P''.family Unit).Signs (W''.withLimits x)}
    {o : ∀ i x, ((P i).family Unit).Signs ((W i).withLimits x)} {χ : ι → ℤ}
    (ho : ∀ i x, (o i x).IsInvariant)
    (hχ : Orientation.IsGlued l (fun i => (X i).pieces (ImaginaryForm 4)
      (h.isGluedProblem i).left.isIdentification_imaginaryForms
      (h.isGluedProblem i).right.isIdentification_imaginaryForms) (fun i _ _ => χ i)
      (fun i => (W i).nearSigns (o i) univ (outerLimits B B')) (W'.nearSigns o' univ B)
      (W''.nearSigns o'' univ B')) :
    Tendsto (fun A : Σ i, M i → FormSpace => coordinateSign (k + j) * (P A.1).problem.value
        (o A.1 fun k => ⟦outerLimits B B' k⟧).sgn (((X A.1).wedge Ω' Ω'').onPairs Unit) ((), A.2) -
      χ A.1 * (coordinateSign k * P'.problem.value (o' fun k => ⟦B k⟧).sgn (Ω'.onPairs Unit)
        ((), a) * (coordinateSign j * P''.problem.value (o'' fun k => ⟦B' k⟧).sgn (Ω''.onPairs Unit)
          ((), b))))
      (nearPair l F X (a, b) ⊓ 𝓟 {A | ((), A.2) ∈ (P A.1).problem.solutions
        {z | z.2 ∈ (W A.1).withLimits fun k => ⟦outerLimits B B' k⟧}}) (𝓝 0) := by
  have h1 := tendsto_nearPair.1 (tendsto_id'.2 (inf_le_left : nearPair l F X (a, b) ⊓ 𝓟 {A |
    ((), A.2) ∈ (P A.1).problem.solutions
      {z | z.2 ∈ (W A.1).withLimits fun k => ⟦outerLimits B B' k⟧}} ≤ _))
  obtain ⟨h1, -, h2⟩ := h1
  exact IsStretching.tendsto_value (M := fun A : Σ i, M i → FormSpace => M A.1)
    (T := fun A => T A.1) (F := fun A => F A.1) (P := fun A => P A.1) (X := fun A => X A.1)
    (W := fun A => W A.1) (r := fun A => r A.1) (A := fun A => A.2) (h.comp h1) hE₁ hE₂ ha hb hab hk
    hj hC' hC'' hB hB' hΩ' hΩ'' haS hbS (o' := o') (o'' := o'') (o := fun A => o A.1)
    (χ := fun A => χ A.1) (fun A => ho A.1) (fun z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ i₁ i₂ =>
      (hχ z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ i₁ i₂).imp fun ε hε => ⟨hε.1, h1.eventually hε.2⟩)
    (mem_inf_of_right fun A hA => hA) h2

set_option linter.unusedSectionVars false in
/-- **The values of products of forms of other degrees** at the solutions near a pair. -/
theorem IsStretching.tendsto_value_nearPair_zero (hC' : ∃ C, F'.HasGap a C)
    (hC'' : ∃ C, F''.HasGap b C) (hB : a ∈ W'.near B) (hB' : b ∈ W''.near B') {p q : ℕ}
    (hpq : k + j = p + q) (hp : k ≠ p)
    {Ω' : SectionForm L FormSpace p} {Ψ' : SectionForm L FormSpace (p + 1)}
    {Ω'' : SectionForm R FormSpace q} {Ψ'' : SectionForm R FormSpace (q + 1)}
    (hΩ' : F'.IsIntegrand S' Ω' Ψ') (hΩ'' : F''.IsIntegrand S'' Ω'' Ψ'') (haS : a ∈ S')
    (hbS : b ∈ S'') {o : ∀ i x, ((P i).family Unit).Signs ((W i).withLimits x)}
    (ho : ∀ i x, (o i x).IsInvariant) :
    Tendsto (fun A : Σ i, M i → FormSpace => (P A.1).problem.value
        (o A.1 fun k => ⟦outerLimits B B' k⟧).sgn (((X A.1).wedge Ω' Ω'').onPairs Unit) ((), A.2))
      (nearPair l F X (a, b) ⊓ 𝓟 {A | ((), A.2) ∈ (P A.1).problem.solutions
        {z | z.2 ∈ (W A.1).withLimits fun k => ⟦outerLimits B B' k⟧}}) (𝓝 0) := by
  have h1 := tendsto_nearPair.1 (tendsto_id'.2 (inf_le_left : nearPair l F X (a, b) ⊓ 𝓟 {A |
    ((), A.2) ∈ (P A.1).problem.solutions
      {z | z.2 ∈ (W A.1).withLimits fun k => ⟦outerLimits B B' k⟧}} ≤ _))
  obtain ⟨h1, -, h2⟩ := h1
  exact IsStretching.tendsto_value_zero (M := fun A : Σ i, M i → FormSpace => M A.1)
    (T := fun A => T A.1) (F := fun A => F A.1) (P := fun A => P A.1) (X := fun A => X A.1)
    (W := fun A => W A.1) (r := fun A => r A.1) (A := fun A => A.2) (h.comp h1) hE₁ hE₂ ha hb hab hk
    hj hC' hC'' hB hB' hpq hp hΩ' hΩ'' haS hbS (o := fun A => o A.1) (fun A => ho A.1)
    (mem_inf_of_right fun A hA => hA) h2

end LongNeck

end FurtherProofs.InstantonKnot
