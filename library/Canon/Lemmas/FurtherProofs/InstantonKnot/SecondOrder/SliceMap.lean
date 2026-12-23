/-
The equation of anti-self-duality on one-forms of class `L²_2`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.ValueDeriv
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.StrongZeros
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Dirac
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Injective
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Polynomial
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.SmoothTerm

/-!
# The equation on forms of class `L²_2`

Near a connection with bounded derivatives the perturbed equation of anti-self-duality with gauge
fixing is a map from the forms of class `L²_1` to those of class `L²`.  For smooth perturbations its
restriction to the forms of class `L²_2` is a smooth map to those of class `L²_1`, whose derivative
has the same kernel and cokernel.  Where the derivative is onto, all small solutions are of class
`L²_2`.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.IsSmoothTerm.exists_contDiff_sliceMap`: the map.
* `FurtherProofs.InstantonKnot.Perturbation.isRegularRestriction`: the derivative.
* `FurtherProofs.InstantonKnot.Perturbation.eventually_exists_secondJets`: the small solutions.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Function
open FurtherProofs.PropertyP (FormSpace IsExhaustion IsSobolevPiece)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A bounded map with values in a larger space has values in the smaller one if it is bounded there
on a dense subspace. -/
theorem exists_clm_lift {U X Y Y' : Type*} [AddCommGroup U] [Module ℝ U]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y'] {j : Y' →L[ℝ] Y}
    (hj : Injective j) (L : X →L[ℝ] Y) {e : U →ₗ[ℝ] X} (he : DenseRange e) {C : ℝ}
    (h : ∀ u, ∃ y, j y = L (e u) ∧ ‖y‖ ≤ C * ‖e u‖) : ∃ b : X →L[ℝ] Y', ∀ x, j (b x) = L x := by
  choose f hf hfC using h
  let φ : U →ₗ[ℝ] Y' :=
    { toFun := f
      map_add' := fun u v => hj (by rw [map_add, hf, hf, hf, map_add, map_add])
      map_smul' := fun c u => hj (by
        rw [map_smul, hf, hf, map_smul, map_smul, RingHom.id_apply]) }
  refine ⟨φ.extendOfNorm e, fun x => he.induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_⟩
  rw [LinearMap.extendOfNorm_eq he ⟨C, hfC⟩]
  exact hf u

theorem map_quadratic {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) {a b c : X} {a' b' c' : Y}
    (ha : L a = a') (hb : L b = b') (hc : L c = c') :
    L (a + b + (1 / 2 : ℝ) • c) = a' + b' + (1 / 2 : ℝ) • c' := by
  rw [map_add, map_add, map_smul, ha, hb, hc]

/-- A smooth section with bounded derivatives of order at most one. -/
private theorem MetricBundle.isBounded_of_orderSize {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
    [FiniteDimensional ℝ E] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {u : M → V} (hu : F.IsSmooth u) {k : ℝ≥0}
    (h : ∀ x, F.orderSize 1 u x ≤ k) : F.IsBounded u := by
  refine ⟨hu, k, fun x => ⟨?_, ?_⟩⟩
  · exact enorm_le_coe.1 ((F.enorm_le_orderSize 1 u x).trans (h x))
  · have h1 : ‖F.gradient u x‖ₑ ≤ F.orderSize 1 u x := by
      rw [orderSize_succ, orderSize_zero]
      exact le_add_self
    exact enorm_le_coe.1 (h1.trans (h x))

/-- A smooth section whose derivatives of order at most one are square-integrable is a jet. -/
private theorem MetricBundle.exists_isJet_of_orderSize {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {n : ℕ} {T : MetricFrame I M n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {F : MetricBundle T V} {τ : M → ℝ} (hτ : IsExhaustion T.frame τ) {u : M → V}
    (hu : F.IsSmooth u) {c : ℝ≥0} (hc : eLpNorm (F.orderSize 1 u) 2 T.volume ≤ c) :
    ∃ J : F.jets, F.IsJet J.1 u ∧ ‖J‖ ≤ 2 * c := by
  have h2 : eLpNorm u 2 T.volume ≤ c := (eLpNorm_mono_enorm fun x =>
    (F.enorm_le_orderSize 1 u x).trans (enorm_eq_self _).ge).trans hc
  have h3 : eLpNorm (F.gradient u) 2 T.volume ≤ c := (eLpNorm_mono_enorm fun x =>
    (le_add_self.trans_eq (MetricBundle.orderSize_succ ..).symm).trans
      (enorm_eq_self _).ge).trans hc
  obtain ⟨J, hJ⟩ := exists_isJet_of_memLp hτ hu
    ⟨hu.stronglyMeasurable.aestronglyMeasurable, h2.trans_lt ENNReal.coe_lt_top⟩
    ⟨(isSmooth_gradient hu).stronglyMeasurable.aestronglyMeasurable,
      h3.trans_lt ENNReal.coe_lt_top⟩
  refine ⟨J, hJ, (norm_le_norm_fst_add_norm_snd J.1).trans ?_⟩
  rw [two_mul]
  refine add_le_add ?_ ?_
  · rw [Lp.norm_def, eLpNorm_congr_ae hJ.fst_ae_eq]
    exact ENNReal.toReal_le_coe_of_le_coe h2
  · rw [Lp.norm_def, eLpNorm_congr_ae hJ.snd_ae_eq]
    exact ENNReal.toReal_le_coe_of_le_coe h3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {A : M → FormSpace} {P : Perturbation F} {τ : M → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The bracket of forms with imaginary values is parallel. -/
theorem QuaternionBundle.isParallelPairing_imaginaryBracket (F : QuaternionBundle T) :
    IsParallelPairing F.imaginaryForms F.imaginaryForms F.imaginaryValues
      imaginaryBracket.toLinearMap₁₂ where
  turn {k x} hk p q := toForm.injective <| by
    refine (QuaternionBundle.isParallel_toForm_values.turn hk _).symm.trans ?_
    have h := (QuaternionBundle.isParallel_toForm (F := F)).turn hk
    have h1 := F.isParallelPairing_formBracket.turn hk (toForm p) (toForm q)
    simp only [LinearIsometry.coe_toLinearMap, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
      toForm_imaginaryBracket] at h h1 ⊢
    rw [h1, h, h]
  form {k x} hk i p q := toForm.injective <| by
    refine (QuaternionBundle.isParallel_toForm_values.form hk i _).symm.trans ?_
    have h := (QuaternionBundle.isParallel_toForm (F := F)).form hk i
    have h1 := F.isParallelPairing_formBracket.form hk i (toForm p) (toForm q)
    simp only [LinearIsometry.coe_toLinearMap, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
      toForm_imaginaryBracket, map_add] at h h1 ⊢
    rw [h1, h, h]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- A connection with bounded derivatives, as a form with imaginary values. -/
private theorem isBounded_imaginaryPart (hA : F.IsConnection A) {k : ℝ≥0}
    (hk : ∀ x, F.forms.orderSize 1 A x ≤ k) :
    F.imaginaryForms.IsBounded fun x => imaginaryPart (A x) := by
  have hp := MetricBundle.isParallel_projection F.isInvariant_imaginary.forms
  have h1 : F.imaginaryForms.IsSmooth fun x => imaginaryPart (A x) := hp.isSmooth hA.1
  exact MetricBundle.isBounded_of_orderSize h1 fun x =>
    (hp.orderSize_le norm_imaginaryPart_le 1 hA.1 x).trans (hk x)

namespace Perturbation

/-- **The derivative of a perturbation is bounded in `L²_1`** at connections with bounded
derivatives. -/
private theorem eLpNorm_orderSize_deriv_le (hA : F.IsConnection A) {k : ℝ≥0}
    (hk : ∀ x, F.forms.orderSize 1 A x ≤ k) {a : M → FormSpace} (ha : F.IsConnection a) :
    eLpNorm (F.values.orderSize 1 (P.deriv A a)) 2 T.volume ≤
      ((2 + P.majorant.bound * k) * P.majorant.bound : ℝ≥0) *
        eLpNorm (F.forms.orderSize 1 a) 2 T.volume := by
  have h1 : eLpNorm (P.majorant.toFun (F.forms.orderSize 1 A)) ∞ T.volume ≤
      (P.majorant.bound * k : ℝ≥0) := by
    refine (P.majorant.eLpNorm_le (MetricBundle.measurable_orderSize 1 hA.1) le_top).trans ?_
    rw [ENNReal.coe_mul, eLpNorm_exponent_top]
    exact mul_le_mul_right (eLpNormEssSup_le_of_ae_enorm_bound
      (ae_of_all _ fun x => (enorm_eq_self _).trans_le (hk x))) _
  rw [eLpNorm_exponent_top] at h1
  have h2 : ∀ᵐ x ∂T.volume, F.values.orderSize 1 (P.deriv A a) x ≤
      (2 + P.majorant.bound * k : ℝ≥0) * P.majorant.toFun (F.forms.orderSize 1 a) x := by
    filter_upwards [enorm_ae_le_eLpNormEssSup (P.majorant.toFun (F.forms.orderSize 1 A)) T.volume]
      with x hx
    have h3 := P.majorant.mono (fun y => F.forms.enorm_le_orderSize 1 a y) x
    have h4 : P.majorant.toFun (F.forms.orderSize 1 A) x ≤ (P.majorant.bound * k : ℝ≥0) :=
      (enorm_eq_self _).symm.trans_le (hx.trans h1)
    rw [MetricBundle.orderSize_succ, MetricBundle.orderSize_zero]
    refine (add_le_add ((P.enorm_deriv_le x hA ha).trans h3) ((P.enorm_gradient_deriv_le x hA
      ha).trans (add_le_add_right (mul_le_mul' h4 h3) _))).trans_eq ?_
    push_cast
    ring
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (g := P.majorant.toFun (F.forms.orderSize 1 a))
    (h2.mono fun x hx => by rwa [enorm_eq_self, enorm_eq_self]) 2).trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right (P.majorant.eLpNorm_le (MetricBundle.measurable_orderSize 1 ha.1)
    one_le_two) _


/-- The bracket with a connection with bounded derivatives. -/
private theorem jetValue_pairJets
    (ha : F.imaginaryForms.IsBounded fun x => imaginaryPart (A x))
    (h : MemLp (fun x => imaginaryBracket (imaginaryPart (A x))) ∞ T.volume)
    (J : F.imaginaryForms.jets) : F.imaginaryValues.jetValue
      (MetricBundle.pairJets F.isParallelPairing_imaginaryBracket ha J) =
        fieldMulL T.volume _ h (F.imaginaryForms.jetValue J) := by
  refine Lp.ext ?_
  filter_upwards [MetricBundle.coeFn_jetValue_pairJets F.isParallelPairing_imaginaryBracket ha J,
    coeFn_fieldMulL h (F.imaginaryForms.jetValue J)] with x h3 h4
  exact h3.trans h4.symm

private theorem jetValue_secondPolynomial [I.Boundaryless] (hA : F.IsConnection A) {C D : ℝ≥0}
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C)
    (hD : IsSobolevPiece I T.frame univ D)
    (ha : F.imaginaryForms.IsBounded fun x => imaginaryPart (A x))
    (J : F.imaginaryForms.secondJets) :
    F.imaginaryValues.jetValue (QuaternionBundle.isParallelSymbol_imaginarySymbol.secondPolynomial
      F.isParallelPairing_imaginaryBracket hD ha J) =
      F.deformationOperator hA hb (F.imaginaryForms.toJet J) + (1 / 2 : ℝ) •
        MetricBundle.jetProduct hC imaginaryBracket (F.imaginaryForms.toJet J)
          (F.imaginaryForms.toJet J) := by
  have h1 : F.imaginaryValues.jetValue (MetricBundle.secondProduct hD
      F.isParallelPairing_imaginaryBracket J J) = MetricBundle.jetProduct hC imaginaryBracket
        (F.imaginaryForms.toJet J) (F.imaginaryForms.toJet J) := by
    refine Lp.ext ?_
    filter_upwards [MetricBundle.coeFn_jetValue_secondProduct hD
      F.isParallelPairing_imaginaryBracket J J, MetricBundle.coeFn_jetProduct hC imaginaryBracket
        (F.imaginaryForms.toJet J) (F.imaginaryForms.toJet J)] with x h2 h3
    exact h2.trans h3.symm
  obtain ⟨h, e⟩ : ∃ h : MemLp (fun x => imaginaryBracket (imaginaryPart (A x))) ∞ T.volume,
      F.deformationOperator hA hb =
        F.imaginaryForms.diracOperator imaginarySymbol (fieldMulL T.volume _ h) := ⟨_, rfl⟩
  have h2 := jetValue_pairJets ha h (F.imaginaryForms.toJet J)
  have h3 := IsParallelSymbol.jetValue_secondOperator
    (QuaternionBundle.isParallelSymbol_imaginarySymbol (F := F)) J
  have h4 := congrArg (fun L => L (F.imaginaryForms.toJet J)) e
  have h5 := MetricBundle.diracOperator_eq_add (γ := imaginarySymbol)
    (B := fieldMulL T.volume _ h) (F.imaginaryForms.toJet J)
  have h6 := map_quadratic F.imaginaryValues.jetValue h3 h2 h1
  exact h6.trans (congrArg (· + _) (h4.trans h5).symm)

/-- **The equation on forms of class `L²_2`** is a smooth map to the forms of class `L²_1`. -/
theorem IsSmoothTerm.exists_contDiff_sliceMap [I.Boundaryless] (hP : P.IsSmoothTerm)
    (hA : F.IsConnection A) {k C D : ℝ≥0} (hk : ∀ x, F.forms.orderSize 1 A x ≤ k)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C)
    (hD : IsSobolevPiece I T.frame univ D) :
    ∃ Φ : F.imaginaryForms.secondJets → F.imaginaryValues.jets, ContDiff ℝ ∞ Φ ∧
      ∀ J, F.imaginaryValues.jetValue (Φ J) =
        P.sliceMap hA hb hC (F.imaginaryForms.toJet J) := by
  obtain ⟨Ψ, hΨ, h1⟩ := hP.exists_contDiff hA hk hC
  have ha := isBounded_imaginaryPart hA hk
  refine ⟨fun J => QuaternionBundle.isParallelSymbol_imaginarySymbol.secondPolynomial
    F.isParallelPairing_imaginaryBracket hD ha J + Ψ J,
    (IsParallelSymbol.contDiff_secondPolynomial ..).add hΨ, fun J => ?_⟩
  exact (map_add _ _ _).trans (congrArg₂ (· + ·) (jetValue_secondPolynomial hA hb hC hD ha J)
    (h1 J))

private theorem hasStrictFDerivAt_sliceMap (hA : F.IsConnection A) {C : ℝ≥0}
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C) (J : F.imaginaryForms.jets) :
    HasStrictFDerivAt (P.sliceMap hA hb hC) (P.sliceDeriv hA hb hC J) J :=
  hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (.of_forall (hasFDerivAt_sliceMap hA hb hC))
    (LipschitzWith.of_dist_le_mul fun J J' => by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_sliceDeriv_sub_le hA hb hC J J').continuous.continuousAt

/-- **Small solutions are of class `L²_2`**, and small there, if the linearised equation is onto. -/
theorem eventually_exists_secondJets (hA : F.IsConnection A) {C : ℝ≥0}
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C)
    {Φ : F.imaginaryForms.secondJets → F.imaginaryValues.jets} (hΦ : ContDiff ℝ ∞ Φ)
    (hΦ' : ∀ J, F.imaginaryValues.jetValue (Φ J) =
      P.sliceMap hA hb hC (F.imaginaryForms.toJet J))
    (h : IsRegularRestriction F.imaginaryForms.toJet F.imaginaryValues.jetValue
      (P.sliceDeriv hA hb hC 0) (fderiv ℝ Φ 0))
    (hD : (P.sliceDeriv hA hb hC 0).IsFredholm) (hs : Surjective (P.sliceDeriv hA hb hC 0))
    {N : Set F.imaginaryForms.secondJets} (hN : N ∈ 𝓝 0) : ∀ᶠ J in 𝓝 0,
      P.sliceMap hA hb hC J = 0 → ∃ L ∈ N, F.imaginaryForms.toJet L = J ∧ Φ L = 0 :=
  have := hD.finite_ker
  h.eventually_exists (.of_finiteDimensional _) hs (hasStrictFDerivAt_sliceMap hA hb hC 0)
    (hΦ.contDiffAt.hasStrictFDerivAt (by simp)) hΦ' hN

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- The derivative at a smooth form of class `L²_1`. -/
private theorem exists_jet (hτ : IsExhaustion T.frame τ) (hA : F.IsConnection A) {k : ℝ≥0}
    (hk : ∀ x, F.forms.orderSize 1 A x ≤ k) {a : M → FormSpace} (ha : F.IsConnection a) {c : ℝ≥0}
    (hc : eLpNorm (F.forms.orderSize 1 a) 2 T.volume ≤ c) : ∃ K : F.imaginaryValues.jets,
      F.imaginaryValues.IsJet K.1 (fun x => imaginaryPart (P.deriv A a x)) ∧
        ‖K‖ ≤ 2 * (((2 + P.majorant.bound * k) * P.majorant.bound) * c : ℝ≥0) := by
  have hp := MetricBundle.isParallel_projection (F.isInvariant_imaginary.tensor T.values)
  have hs := P.isSmooth_deriv hA ha
  have hu : F.imaginaryValues.IsSmooth fun x => imaginaryPart (P.deriv A a x) := hp.isSmooth hs
  have h1 : eLpNorm (F.imaginaryValues.orderSize 1 fun x => imaginaryPart (P.deriv A a x)) 2
      T.volume ≤ (((2 + P.majorant.bound * k) * P.majorant.bound) * c : ℝ≥0) := by
    refine (eLpNorm_mono_enorm fun x => ?_).trans ((eLpNorm_orderSize_deriv_le (P := P)
      hA hk ha).trans ?_)
    · exact hp.orderSize_le norm_imaginaryPart_le 1 hs x
    · rw [ENNReal.coe_mul _ c]
      exact mul_le_mul_right hc _
  exact MetricBundle.exists_isJet_of_orderSize hτ hu h1

/-- **The derivative of a perturbation on forms of class `L²_1`.** -/
theorem exists_derivJets (hτ : IsExhaustion T.frame τ) (hA : F.IsConnection A) {k : ℝ≥0}
    (hk : ∀ x, F.forms.orderSize 1 A x ≤ k) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C) :
    ∃ b : F.imaginaryForms.jets →L[ℝ] F.imaginaryValues.jets, ∀ J,
      F.imaginaryValues.jetValue (b J) = P.valueDeriv hA hC (F.imaginaryForms.jetValue J) := by
  refine exists_clm_lift F.imaginaryValues.injective_jetValue
    (P.valueDeriv hA hC ∘L F.imaginaryForms.jetValue) F.imaginaryForms.denseRange_smoothJet
    (C := 2 * (((2 + P.majorant.bound * k) * P.majorant.bound) * 2 : ℝ≥0)) fun w => ?_
  have hJ := MetricBundle.isJet_smoothJet w
  have h1 : eLpNorm (F.forms.orderSize 1 fun y => toForm (w.1 y)) 2 T.volume ≤
      (2 * ‖F.imaginaryForms.smoothJet w‖₊ : ℝ≥0) :=
    (eLpNorm_mono_enorm fun x => QuaternionBundle.isParallel_toForm.orderSize_le
      (fun p => (toForm.norm_map p).le) 1 hJ.isSmooth x).trans hJ.eLpNorm_orderSize_le
  obtain ⟨K, hK, hKJ⟩ := exists_jet (P := P) hτ hA hk
    (QuaternionBundle.isConnection_toForm hJ.isSmooth) h1
  refine ⟨K, Lp.ext ?_, hKJ.trans_eq ?_⟩
  · filter_upwards [hK.fst_ae_eq, P.toForm_valueDeriv hA hC hJ] with x h3 h4
    refine h3.trans ?_
    rw [← h4, imaginaryPart_toForm]
    rfl
  · push_cast
    ring

/-- **Regularity of order two** for the linearised equation. -/
private theorem exists_toJet_eq (hτ : IsSecondExhaustion T τ) {N N' : ℝ}
    (hN : F.imaginaryForms.IsCurvatureBound N) (hN' : F.imaginaryForms.forms.IsCurvatureBound N')
    (hA : F.IsConnection A) {k C : ℝ≥0} (hk : ∀ x, F.forms.orderSize 1 A x ≤ k)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C) {J : F.imaginaryForms.jets}
    {K : F.imaginaryValues.jets} (hJK : P.sliceDeriv hA hb hC 0 J = F.imaginaryValues.jetValue K) :
    ∃ L, F.imaginaryForms.toJet L = J := by
  obtain ⟨b, hb'⟩ := exists_derivJets (P := P) hτ.toIsExhaustion hA hk hC
  obtain ⟨h, e⟩ := exists_sliceDeriv_eq (P := P) hA hC hb
  have ha := isBounded_imaginaryPart hA hk
  have h1 : F.imaginaryValues.jetValue
      ((MetricBundle.pairJets F.isParallelPairing_imaginaryBracket ha + b) J) =
        (fieldMulL T.volume _ h + P.valueDeriv hA hC) (F.imaginaryForms.jetValue J) :=
    (map_add _ _ _).trans (congrArg₂ (· + ·) (jetValue_pairJets ha h J) (hb' J))
  obtain ⟨L, hL, -⟩ := IsParallelSymbol.exists_secondJets_add
    QuaternionBundle.isParallelSymbol_imaginarySymbol isDiracSymbol_imaginarySymbol hN hN' hτ
    h1 ((congrArg (fun L => L J) e).symm.trans hJK)
  exact ⟨L, hL⟩

/-- **The linearised equation on forms of class `L²_2`** has the same kernel, the same index and the
same cokernel. -/
theorem isRegularRestriction (hτ : IsSecondExhaustion T τ) {N N' : ℝ}
    (hN : F.imaginaryForms.IsCurvatureBound N) (hN' : F.imaginaryForms.forms.IsCurvatureBound N')
    (hA : F.IsConnection A) {k C : ℝ≥0} (hk : ∀ x, F.forms.orderSize 1 A x ≤ k)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C)
    {Φ : F.imaginaryForms.secondJets → F.imaginaryValues.jets} (hΦ : DifferentiableAt ℝ Φ 0)
    (hΦ' : ∀ J, F.imaginaryValues.jetValue (Φ J) =
      P.sliceMap hA hb hC (F.imaginaryForms.toJet J)) :
    IsRegularRestriction F.imaginaryForms.toJet F.imaginaryValues.jetValue
      (P.sliceDeriv hA hb hC 0) (fderiv ℝ Φ 0) where
  injective_left := F.imaginaryForms.injective_toJet
  injective_right := F.imaginaryValues.injective_jetValue
  denseRange := F.imaginaryValues.denseRange_jetValue
  apply_eq J := by
    have h1 := F.imaginaryValues.jetValue.hasFDerivAt.comp (0 : F.imaginaryForms.secondJets)
      hΦ.hasFDerivAt
    have h2 := (P.hasFDerivAt_sliceMap hA hb hC (F.imaginaryForms.toJet 0)).comp
      (0 : F.imaginaryForms.secondJets) F.imaginaryForms.toJet.hasFDerivAt
    have h3 := h1.unique (h2.congr_of_eventuallyEq (.of_forall hΦ'))
    rw [map_zero] at h3
    exact congrArg (fun L => L J) h3
  exists_eq {J K} hJK := by
    exact exists_toJet_eq hτ hN hN' hA hk hb hC hJK

end Perturbation

end FurtherProofs.InstantonKnot
