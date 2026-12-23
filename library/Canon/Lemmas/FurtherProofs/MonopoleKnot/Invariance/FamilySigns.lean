/-
Signs of the monopoles of a family on the levels of a condition.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.LevelNumber
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SolutionSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.BoundedSolutions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.Equivariance
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.SliceSpaces
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Ends

/-!
# The signs of a family of monopoles

Orientations of the linearised equations of a family give signs to the monopoles with all
conditions.  Gauge transformations carry the linearised problems and their signs along.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.Signs.isSign`: the signs of the monopoles on a
  level.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.Signs.IsInvariant.sgn_eq`: equivalent monopoles.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.Signs.isRegular_level_div`: multiples of a
  condition.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.Signs.IsInvariant.isEquivariant`: gauge
  transformations.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Module Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The signs of an operator with a multiple of a condition. -/
private theorem signOf_withCondition_smul {X F Λ Φ Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] [TopologicalSpace Z] {D : Z → X →L[ℝ] F}
    (o : Orientation D) {z : Z} {L : Λ × X →L[ℝ] F × Φ} (hz : .fst ℝ F Φ ∘L L ∘L .inr ℝ Λ X = D z)
    {l : Λ × X →L[ℝ] ℝ} (hl : (withCondition L l).IsInvertible) {c : ℝ} (hc : 0 < c) :
    (withCondition L (c • l)).IsInvertible ∧
      o.signOf z (withCondition L (c • l)) = o.signOf z (withCondition L l) := by
  have h2 := isInvertible_withCondition_iff.1 hl
  obtain ⟨k, hk, hk0, h3⟩ := (o.isSignRule hz).exists_sign_eq (isRegular_of_isInvertible_prod h2)
  have h4 : (L.prod (c • l)).IsInvertible := (isRegular_of_isInvertible_prod h2).isInvertible hk
    (mul_ne_zero hc.ne' (apply_ne_zero_of_isInvertible h2 hk hk0))
  refine ⟨isInvertible_withCondition_iff.2 h4, (h3 _ h4).trans (Eq.trans ?_ (h3 _ h2).symm)⟩
  rw [smul_apply, smul_eq_mul, sign_mul, sign_pos hc, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- **The difference of two transforms** is the transform of the difference. -/
theorem difference_turn (g : boundedGaugeGroup T) (u v : M → PairSpace) :
    S.theory.difference (turn g u) (turn g v) = turnLp g (S.theory.difference u v) := by
  have h1 (x : M) : turn g v x - turn g u x = turnPair (g.1 x) (v x - u x) := by
    rw [turn_apply, turn_apply, sub_sub_sub_cancel_right, map_sub]
  by_cases h : ∃ w : Lp PairSpace 2 T.volume,
      (fun p => S.theory.inclusion (w p)) =ᵐ[T.volume] v - u
  · obtain ⟨w, hw⟩ := h
    rw [Theory.difference_eq hw]
    refine Theory.difference_eq ?_
    filter_upwards [hw, coeFn_turnLp g w] with x hx hx'
    exact hx'.trans ((congrArg _ hx).trans (h1 x).symm)
  · have h' : ¬∃ w : Lp PairSpace 2 T.volume,
        (fun p => S.theory.inclusion (w p)) =ᵐ[T.volume] turn g v - turn g u := by
      rintro ⟨w, hw⟩
      refine h ⟨turnLp g⁻¹ w, ?_⟩
      filter_upwards [hw, coeFn_turnLp g⁻¹ w] with x hx hx'
      refine hx'.trans ((congrArg _ (hx.trans (h1 x))).trans ?_)
      exact turnPair_inv_turnPair _ _
    rw [Theory.difference, dif_neg h', Theory.difference, dif_neg h, map_zero]

variable {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {τ : M → ℝ}
  {e : κ → T.End J}

omit [NormedSpace ℝ Λ] [NormedSpace ℝ Φ] in
/-- **Near bounded monopoles** are near in the space of fields. -/
theorem continuous_boundedPair [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    (he : IsEndSystem τ e) {P : Problem S.theory Λ Φ} {K V : Set (Λ × (M → PairSpace))}
    [P.IsInvariant K] (hK : ∀ y : boundedSolutions P K, boundedPair y ∈ V) :
    Continuous (X := boundedSolutions P K) (Y := T.FieldSpace V)
      fun y => ⟨boundedPair y, hK y⟩ := by
  obtain ⟨D, hD⟩ := he.exists_isSobolevPiece_univ
  refine continuous_iff_continuousAt.2 fun z => tendsto_iff_edist_tendsto_0.2 ?_
  obtain ⟨B, δ, hδ, hB⟩ := SpincBundle.exists_isSecondJet he.isSecondExhaustion z.2 hD
  have h1 : Tendsto (fun y => (max 1 ((D + 1) * B) : ℝ≥0∞) * edist y z) (𝓝 z) (𝓝 0) := by
    have h2 : Tendsto (fun y => edist y z) (𝓝 z) (𝓝 0) :=
      tendsto_iff_edist_tendsto_0.1 tendsto_id
    simpa using ENNReal.Tendsto.const_mul h2 (.inr (by finiteness))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (.of_forall fun _ =>
    zero_le) ?_
  filter_upwards [Metric.eball_mem_nhds z (ENNReal.coe_pos.2 hδ)] with y (hy : edist y z < δ)
  have h2 : S.distance y.1.field z.1.field ≤ edist y z := le_max_right _ _
  have h3 : z.1.field + (y.1.field - z.1.field) = y.1.field := add_sub_cancel _ _
  obtain ⟨j, hj, hjB⟩ := hB (y.1.field - z.1.field)
    (y.1.isSolution.isField.1.sub z.1.isSolution.isField.1) (by rw [h3]; exact h2.trans hy.le)
  rw [h3] at hjB
  refine max_le ((le_max_left _ _).trans (le_mul_of_one_le_left' (le_max_left _ _))) ?_
  have h4 : (1 : ℝ≥0∞) ≤ D + 1 := le_add_self
  have h5 : (D + 1) * ‖j‖ₑ ≤ (max 1 ((D + 1) * B) : ℝ≥0∞) * edist y z :=
    (mul_le_mul' le_rfl (hjB.trans (mul_le_mul' le_rfl h2))).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul' (le_max_right _ _) le_rfl))
  refine (MetricFrame.sectionDist_eq (T := T) (A := y.1.field) (B := z.1.field)
    hj.fst.isSmooth.stronglyMeasurable.aestronglyMeasurable).trans_le (max_le ?_ ?_)
  · exact (hj.eLpNorm_two_le.1.trans (le_mul_of_one_le_left' h4)).trans h5
  · exact (hj.eLpNorm_four_le hD).1.trans h5

namespace SpincBundle.Family

variable {P : S.Family Λ} {C : Λ → (M → PairSpace) → Φ} {V : Set (M → PairSpace)}

/-- The linearised equation in the direction of the fields does not depend on the conditions. -/
theorem fst_comp_eq_fieldOperator {z : Λ × (M → PairSpace)}
    {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (h : (P.problem C).IsLinearization z L) (hz : S.theory.IsField z.2) :
    .fst ℝ _ Φ ∘L L ∘L .inr ℝ Λ _ = (P.problem fun _ _ => ()).fieldOperator z := by
  have h1 : (P.problem fun _ _ => ()).IsLinearization z
      ((ContinuousLinearMap.fst ℝ _ Φ ∘L L).prod 0) :=
    fun l J w hJ => ⟨(h l J w hJ).1, hasDerivAt_const _ _⟩
  exact (h1.fieldOperator_eq hz).symm

variable [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ]

/-- **A multiple of a condition** has the same regular monopoles with the value zero, with the same
signs. -/
theorem Signs.isRegular_level_div (o : P.Signs V) {u : Λ → (M → PairSpace) → ℝ}
    (hu : S.theory.IsCondition u) {c : ℝ} (hc : 0 < c) {z : Λ × (M → PairSpace)}
    (hz : z ∈ P.solutions V) (hr : ((P.problem C).level u 0).IsRegular z) :
    ((P.problem C).level (fun l A => u l A / c) 0).IsRegular z ∧
      o.sgn (Ψ := Φ × ℝ) z (((P.problem C).level (fun l A => u l A / c) 0).linearization z) =
        o.sgn (Ψ := Φ × ℝ) z (((P.problem C).level u 0).linearization z) := by
  obtain ⟨L, hL, hi⟩ := hr
  have hA : S.theory.IsField z.2 := hz.1.isField
  obtain ⟨k, hk, hku⟩ := hu.exists_contDiff hA
  have hd := hk.differentiable two_ne_zero (z.1, 0)
  have h1 := hL.of_level.level hku hd 0
  have h2 := hL.of_level.level (u := fun l A => u l A / c) (c := c⁻¹ • k)
    (fun l J w hJ => by rw [hku l J w hJ, div_eq_inv_mul]; rfl) (hd.const_smul c⁻¹) 0
  rw [fderiv_const_smul hd] at h2
  let y : T.FieldSpace (P.solutions V) := ⟨z, hz⟩
  have h3 (A : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ × ℝ) :
      o.sgn z A = o.signOf y A := dif_pos hz
  obtain ⟨h4, h5⟩ := signOf_withCondition_smul o (z := y)
    (fst_comp_eq_fieldOperator hL.of_level hA) (hL.eq h1 ▸ hi) (inv_pos.2 hc)
  refine ⟨⟨_, h2, h4⟩, ?_⟩
  rw [h2.linearization_eq, h1.linearization_eq]
  exact (h3 _).trans (h5.trans (h3 _).symm)

variable [BoundarylessManifold I M] [T2Space M]

/-- The sign at a gauge transform. -/
private theorem Signs.IsInvariant.sgn_turn {o : P.Signs V} (ho : o.IsInvariant)
    {z : Λ × (M → PairSpace)} (hz : z ∈ P.solutions V) (g : boundedGaugeGroup T)
    (hg : (z.1, turn g z.2) ∈ P.solutions V)
    {A A' : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hA : .fst ℝ _ Φ ∘L A ∘L .inr ℝ Λ _ = (P.problem fun _ _ => ()).fieldOperator z)
    (hi : A.IsInvertible)
    (h : ∀ l J, A' (l, turnJets S g J) = (turnLp g (A (l, J)).1, (A (l, J)).2)) :
    o.sgn (z.1, turn g z.2) A' = o.sgn z A := by
  let y : T.FieldSpace (P.solutions V) := ⟨z, hz⟩
  let y' : T.FieldSpace (P.solutions V) := ⟨(z.1, turn g z.2), hg⟩
  have h1 : bordered A' = carried (turnJets S g) (turnLp g).toContinuousLinearEquiv
      (bordered A) := by
    refine ContinuousLinearMap.ext fun x => ?_
    have h2 := (congrArg (fun J => A' ((finBasis ℝ Λ).equivFunL.symm x.2, J))
      ((turnJets S g).apply_symm_apply x.1)).symm.trans (h _ _)
    exact congrArg (fun v : Lp PairSpace 2 T.volume × Φ => (v.1, (finBasis ℝ Φ).equivFunL v.2)) h2
  refine (dif_pos hg).trans (Eq.trans ?_ (dif_pos hz).symm)
  exact (congrArg (o.sign y') h1).trans (ho g y y' rfl ((corner_bordered A).trans hA)
    (isInvertible_bordered hi))

/-- **Gauge equivalent monopoles have the same sign.** -/
theorem Signs.IsInvariant.sgn_eq {o : P.Signs V} (ho : o.IsInvariant) (hC : S.theory.IsCondition C)
    {z w : Λ × (M → PairSpace)} (hz : z ∈ P.solutions V) (hw : w ∈ P.solutions V) (h : z.1 = w.1)
    (h' : IsGaugeEquivalent T z.2 w.2) (hr : (P.problem C).IsRegular z) :
    (P.problem C).IsRegular w ∧
      o.sgn z ((P.problem C).linearization z) = o.sgn w ((P.problem C).linearization w) := by
  obtain ⟨l, u⟩ := z
  obtain ⟨l', v⟩ := w
  obtain rfl : l = l' := h
  have hP := P.isGaugeInvariant_problem hC
  have hv := hz.1.isField
  refine ⟨hP.isRegular hv hw.1.isField h' hr, ?_⟩
  obtain ⟨L, hL, hi⟩ := hr
  obtain ⟨g, rfl⟩ := exists_turn_eq hv hw.1.isField h'
  have h2 := hP.isLinearization hv g hL
  rw [hL.linearization_eq, h2.linearization_eq]
  refine (ho.sgn_turn hz g hw (fst_comp_eq_fieldOperator hL hv) hi fun l J => ?_).symm
  exact congrArg (fun J => (turnLp g (L (l, J)).1, (L (l, J)).2))
    ((turnJets S g).symm_apply_apply J)

variable [SigmaCompactSpace M] {K : Set (Λ × (M → PairSpace))} [(P.problem C).IsInvariant K]


/-- **The signs of the monopoles on a level of a condition.** -/
theorem Signs.isSign (o : P.Signs V) (he : IsEndSystem τ e) (hK : ∀ z ∈ K, z.2 ∈ V)
    (u : Λ → (M → PairSpace) → ℝ) (a : ℝ) : ((P.problem C).level u a).IsSign
      (boundedPair (P := P.problem C) (K := K)) (o.sgn (Ψ := Φ × ℝ)) :=
  Problem.Signs.isSign o (continuous_boundedPair he (P := P.problem C) (V := P.solutions V)
    fun y => ⟨⟨y.1.isSolution.isField, y.1.isSolution.equation_eq_zero, rfl⟩, hK _ y.1.mem⟩)
      fun {y _} h => fst_comp_eq_fieldOperator h y.1.isSolution.isField

variable {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G) {K' : Set M}
  (hK' : IsCompact K') (h1 : ∀ l, ∀ x ∉ K', (G l).toFun x = 1)

/-- **Gauge transformations carry the signs along.** -/
theorem Signs.IsInvariant.isEquivariant {o : P.Signs V} (ho : o.IsInvariant)
    (hC : S.theory.IsCondition C) (hK : ∀ z ∈ K, z.2 ∈ V) {u : Λ → (M → PairSpace) → ℝ}
    (hu : S.theory.IsCondition u) (g : secondGaugeGroup T) :
    ((P.problem C).level u 0).IsEquivariant (S.sliceSpaces hG hK' h1)
      (boundedPair (P := P.problem C) (K := K)) (o.sgn (Ψ := Φ × ℝ)) g (turnJets S g.1)
      (turnLp g.1) (turnLp g.1) where
  jetValue_apply J := by
    refine MetricBundle.jets_induction (P := fun J => S.pairs.jetValue (turnJets S g.1 J) =
      turnLp g.1 (S.pairs.jetValue J)) (isClosed_eq ?_ ?_) (fun J w _ hJ => Lp.ext ?_) J
    · exact S.pairs.jetValue.continuous.comp (turnJets S g.1).continuous
    · exact (turnLp g.1).continuous.comp S.pairs.jetValue.continuous
    · filter_upwards [(isJet_turnJets g.1 hJ).fst_ae_eq, hJ.fst_ae_eq,
        coeFn_turnLp g.1 (S.pairs.jetValue J)] with x h2 h3 h4
      exact h2.trans ((congrArg _ h3.symm).trans h4.symm)
  embedding_apply l w := S.embedding_turnLp hG hK' h1 l g.1 w
  difference_smul y y' := difference_turn g.1 _ _
  isLinearization {y L L'} hL hL' := by
    have hu' : S.theory.IsCondition fun l A => (C l A, u l A - 0) :=
      hC.prodMk (hu.comp (f := fun y => y.2 - 0) (by fun_prop))
    have h2 := (P.isGaugeInvariant_problem hu').isLinearization y.1.isSolution.isField g.1 hL
    have h3 : L' = ((turnLp g.1).toContinuousLinearEquiv.prodCongr
        (.refl ℝ (Φ × ℝ))).toContinuousLinearMap ∘L L ∘L ((ContinuousLinearEquiv.refl ℝ Λ).prodCongr
          (turnJets S g.1)).symm.toContinuousLinearMap :=
      ContinuousLinearMap.ext fun x => (congrArg (fun J => L' (x.1, J))
        ((turnJets S g.1).apply_symm_apply x.2)).symm.trans (hL' x.1 _)
    exact h3 ▸ h2
  sgn_eq {y L A A'} hL hA h hA' := by
    have h1 (y : boundedSolutions (P.problem C) K) : boundedPair y ∈ P.solutions V :=
      ⟨⟨y.1.isSolution.isField, y.1.isSolution.equation_eq_zero, rfl⟩, hK _ y.1.mem⟩
    refine ho.sgn_turn (h1 y) g.1 (h1 (g • y)) ?_ hA hA'
    exact (ContinuousLinearMap.ext fun x => h (0, x)).trans
      (fst_comp_eq_fieldOperator hL y.1.isSolution.isField)

end SpincBundle.Family

end FurtherProofs.MonopoleKnot
