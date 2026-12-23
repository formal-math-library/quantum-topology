/-
The deformation operators on one-forms for metrics which correspond along equivalences.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.FormSpaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.TurnedSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedMoving
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedPieces
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CarriedMetrics

/-!
# One-forms and equivalences for all metrics

Let two manifolds with bundles be equivalent.  Then the one-forms of class `L²_1` with values in the
bundles correspond.  For each metric on the one manifold and the metric on the other one which is
carried back, the deformation operators correspond up to compact operators.  Signs of these
operators for all metrics correspond up to one sign, which is the same for all metrics.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.CarriesForms`: the isomorphisms of the one-forms and
  of the values of the operators.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsEquivalence.exists_carriesForms`: they exist.
* `FurtherProofs.InstantonKnot.MetricBundle.IsEquivalence.isCompactOperator_sub`: **the operators
  correspond** up to compact operators.
* `FurtherProofs.InstantonKnot.MetricBundle.IsEquivalence.exists_isMultiple`: **one sign** for all
  metrics.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Matrix MatrixOrder
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (valueTurn)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

/-- Isomorphisms depend continuously on a parameter if they change a little. -/
private theorem continuous_equiv {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace Z] {b : Z → X ≃L[ℝ] Y}
    (h : ∀ z₀, ∀ ε > 0, ∀ᶠ z in 𝓝 z₀, ∀ f, ‖b z f - b z₀ f‖ ≤ ε * ‖f‖) :
    Continuous fun z => (b z).toContinuousLinearMap := by
  refine continuous_iff_continuousAt.2 fun z₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h z₀ (ε / 2) (half_pos hε)] with z hz
  rw [dist_eq_norm]
  exact (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le hz).trans_lt (half_lt_self hε)

/-- Each one-form is the value of a symbol. -/
private theorem exists_symbolMap_eq (n : ℕ) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] :
    ∃ γ : Fin n → V →L[ℝ] PiLp 2 fun _ : Fin n => V, ∀ a, symbolMap γ a = a :=
  ⟨fun i => (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap ∘L
    .single ℝ (fun _ => V) i, fun a => PiLp.ext fun i => by
      simp [symbolMap_apply, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section Dimension

variable {n : ℕ} {T : MetricFrame I M n} {T₁ T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M}
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {F : MetricBundle T V} {F₁ : MetricBundle T₁ V} {F' : MetricBundle T' V'} {K : Set N}
  {Y : N → V →L[ℝ] V'} {Z : N → V' →L[ℝ] V}
  {P : N → (PiLp 2 fun _ : Fin n => V) →L[ℝ] PiLp 2 fun _ : Fin n => V'}

/-- The operators for two metrics correspond up to a compact operator if their symbols do. -/
private theorem isCompactOperator_metricOperator_sub {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {s : Matrix (Fin n) (Fin n) ℝ → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W}
    {s' : Matrix (Fin n) (Fin n) ℝ → (PiLp 2 fun _ : Fin n => V') →L[ℝ] W} (hs : Continuous s)
    (hs' : Continuous s') {a : F.jets ≃L[ℝ] F'.jets}
    {R : F.jets →L[ℝ] Lp (PiLp 2 fun _ : Fin n => V') 2 T'.volume} (hR : IsCompactOperator R)
    (ha : ∀ J, F'.jetGradient (a J) =ᵐ[T'.volume] fun x => P x (F.jetGradient J (j x)) + R J x)
    {b : Lp W 2 T.volume ≃L[ℝ] Lp W 2 T'.volume} {B : N → W →L[ℝ] W}
    (hb : ∀ f, b f =ᵐ[T'.volume] fun x => B x (f (j x)))
    (hj : Tendsto j (ae T'.volume) (ae T.volume)) {G : T.Metric} {G' : T'.Metric}
    (hB : ∀ x v, s' (G'.toFun x) (P x v) = B x (s (G.toFun (j x)) v)) :
    IsCompactOperator (F'.metricOperator hs' G' ∘L a.toContinuousLinearMap -
      b.toContinuousLinearMap ∘L F.metricOperator hs G) := by
  refine (congrArg IsCompactOperator (funext fun J => Lp.ext ?_)).mp
    (hR.clm_comp (fieldMulL T'.volume _ (G'.memLp hs' T'.volume)))
  filter_upwards [coeFn_fieldMulL (G'.memLp hs' T'.volume) (R J),
    Lp.coeFn_sub (F'.metricOperator hs' G' (a J)) (b (F.metricOperator hs G J)),
    coeFn_fieldMulL (G'.memLp hs' T'.volume) (F'.jetGradient (a J)), hb (F.metricOperator hs G J),
    hj.eventually (coeFn_fieldMulL (G.memLp hs T.volume) (F.jetGradient J)), ha J]
    with x h1 h2 h3 h4 h5 h6
  refine h1.trans (Eq.trans ?_ h2.symm)
  rw [Pi.sub_apply, h4]
  refine eq_sub_of_add_eq' ?_
  refine Eq.trans ?_ h3.symm
  rw [h6, map_add, hB]
  exact congrArg (B x · + _) h5

variable [BoundarylessManifold I' N] [SigmaCompactSpace N] [T2Space N]

/-- The covariant derivatives for two metrics correspond up to a compact operator. -/
private theorem IsChange.exists_jetGradient_eq (h : IsChange F₁ F' Y Z P K) (hK : IsCompact K) :
    ∃ (a : F₁.jets ≃L[ℝ] F'.jets) (R : F₁.jets →L[ℝ] Lp (PiLp 2 fun _ : Fin n => V') 2 T'.volume),
      IsCompactOperator R ∧ (∀ J, F'.jetValue (a J) =ᵐ[T'.volume] fun x => Y x (F₁.jetValue J x)) ∧
        ∀ J, F'.jetGradient (a J) =ᵐ[T'.volume] fun x => P x (F₁.jetGradient J x) + R J x := by
  have hac : T'.volume ≪ T₁.volume := h.exists_isJetField.elim fun _ hC => hC.absolutelyContinuous
  obtain ⟨C, hC⟩ := h.exists_norm_le
  obtain ⟨γ, hγ⟩ := exists_symbolMap_eq n V'
  have hP : MemLp P ∞ T₁.volume :=
    memLp_top_of_bound (f := P) h.stronglyMeasurable.aestronglyMeasurable C (ae_of_all _ hC)
  obtain ⟨Φ, ι, R, hR, -, h1, h2, h3⟩ := h.exists_diracOperator_eq hK γ hP fun x a => (hγ _).symm
  refine ⟨Φ, ι.toContinuousLinearMap ∘L R, hR.clm_comp ι.toContinuousLinearMap, h1, fun J => ?_⟩
  have h4 := coeFn_diracOperator_zero (γ := γ) (Φ J)
  rw [h3, map_add] at h4
  filter_upwards [h4, Lp.coeFn_add (ι (fieldMulL T₁.volume P hP (F₁.jetGradient J))) (ι (R J)),
    h2 (fieldMulL T₁.volume P hP (F₁.jetGradient J)),
    hac.ae_le (coeFn_fieldMulL hP (F₁.jetGradient J))] with x h4 h5 h6 h7
  rw [← symbolMap_apply, hγ] at h4
  rw [← h4, h5, Pi.add_apply, h6, h7]
  rfl

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- The covariant derivatives of sections over manifolds which are identified. -/
private theorem coeFn_jetGradient_jetEquiv (h : F₁.IsIdentification F j) (hs : j.source = univ)
    (ht : j.target = univ) (J : F.jets) :
    F₁.jetGradient (h.jetEquiv hs ht J) =ᵐ[T₁.volume] fun x => F.jetGradient J (j x) := by
  filter_upwards [(h.isSharedCutoff hs ht).coeFn_jetGradient_cutJets h J] with x hx
  rw [← h.cutJets_isSharedCutoff, hx, one_smul,
    T₁.tensorDeriv_eq_zero (c := 1) (.of_forall fun _ => rfl)]
  exact add_zero _

/-- The same if the manifold of the first bundle is identified with a third one. -/
private theorem IsChange.exists_jetEquiv (h : IsChange F₁ F' Y Z P K) (hK : IsCompact K)
    (hj : F₁.IsIdentification F j) (hs : j.source = univ) (ht : j.target = univ) :
    ∃ (a : F.jets ≃L[ℝ] F'.jets) (R : F.jets →L[ℝ] Lp (PiLp 2 fun _ : Fin n => V') 2 T'.volume),
      IsCompactOperator R ∧
      (∀ J, F'.jetValue (a J) =ᵐ[T'.volume] fun x => Y x (F.jetValue J (j x))) ∧
      ∀ J, F'.jetGradient (a J) =ᵐ[T'.volume] fun x => P x (F.jetGradient J (j x)) + R J x := by
  have hac : T'.volume ≪ T₁.volume := h.exists_isJetField.elim fun _ hC => hC.absolutelyContinuous
  obtain ⟨Φ, R, hR, h1, h2⟩ := h.exists_jetGradient_eq hK
  let e := hj.jetEquiv hs ht
  refine ⟨e.toContinuousLinearEquiv.trans Φ, R ∘L e.toContinuousLinearEquiv.toContinuousLinearMap,
    hR.comp_clm _, fun J => ?_, fun J => ?_⟩
  · have h4 := hj.toIsIdentification.coeFn_lpEquiv hs ht (F.jetValue J)
    rw [← hj.jetValue_jetEquiv] at h4
    filter_upwards [h1 (e J), hac.ae_le h4] with x h5 h6 using h5.trans (congrArg (Y x) h6)
  · filter_upwards [h2 (e J), hac.ae_le (coeFn_jetGradient_jetEquiv hj hs ht J)] with x h5 h6
    exact h5.trans (congrArg (P x · + R (e J) x) h6)

end Dimension

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I' N] [SigmaCompactSpace N] [T2Space N]

omit [T2Space M] in
/-- Square integrable functions correspond to each other. -/
private theorem IsEquivalence.exists_compLp {n : ℕ} {T : MetricFrame I M n}
    {T' : MetricFrame I' N n} {F : MetricBundle T V} {F' : MetricBundle T' V}
    {j : OpenPartialHomeomorph N M} {U : N → V ≃ₗᵢ[ℝ] V} {K : Set N} (h : F'.IsEquivalence F j U K)
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ∃ c : Lp W 2 T.volume ≃L[ℝ] Lp W 2 T'.volume, ∀ f, c f =ᵐ[T'.volume] fun x => f (j x) := by
  obtain ⟨C, hC⟩ := h.isChange.exists_isJetField
  obtain ⟨D, hD⟩ := h.isChange.exists_isJetField_symm
  obtain ⟨ι, hι⟩ := PropertyP.exists_lpEquiv (W := W) hC.volume_le hC.one_le hD.volume_le hD.one_le
  have hi := h.isIdentification_pull.toIsIdentification
  refine ⟨(hi.lpEquiv W h.source_eq h.target_eq).toContinuousLinearEquiv.trans ι, fun f => ?_⟩
  exact (hι _).trans (hC.absolutelyContinuous.ae_le (hi.coeFn_lpEquiv h.source_eq h.target_eq f))

variable {T : MetricFrame I M 4} {T' : MetricFrame I' N 4} {F : MetricBundle T V}
  {F' : MetricBundle T' V} {j : OpenPartialHomeomorph N M} {U : N → V ≃ₗᵢ[ℝ] V} {K : Set N}
  {G : T.Metric} {G' : T'.Metric} {a : F.forms.jets ≃L[ℝ] F'.forms.jets}
  {b : Lp (PiLp 2 fun _ : Fin 4 => V) 2 T.volume ≃L[ℝ] Lp (PiLp 2 fun _ : Fin 4 => V) 2 T'.volume}

/-- The isomorphisms `a` of one-forms and `b` of the values of the deformation operators are given
by the map `j` and by the isomorphisms `U` of the fibres, for the metrics `G` and `G'`. -/
def CarriesForms (a : F.forms.jets ≃L[ℝ] F'.forms.jets)
    (b : Lp (PiLp 2 fun _ : Fin 4 => V) 2 T.volume ≃L[ℝ] Lp (PiLp 2 fun _ : Fin 4 => V) 2 T'.volume)
    (j : N → M) (U : N → V ≃ₗᵢ[ℝ] V) (G : T.Metric) (G' : T'.Metric) : Prop :=
  IsCarriedAlong a b j (fun x => formMap (T'.derivMatrix T j x) ((U x).symm : V →L[ℝ] V))
    fun x => formMap (valueTurn (G'.turnAlong G.toStretch j x)) ((U x).symm : V →L[ℝ] V)

/-- **The isomorphisms exist.**  That of the one-forms does not depend on the metric. -/
theorem IsEquivalence.exists_carriesForms (h : F'.IsEquivalence F j U K) :
    ∃ a : F.forms.jets ≃L[ℝ] F'.forms.jets, ∀ G, ∃ b, CarriesForms a b j U G (h.comap G) := by
  obtain ⟨a, -, -, ha, -⟩ := h.isChange.exists_jetEquiv h.isCompact h.isIdentification_pull.forms
    h.source_eq h.target_eq
  obtain ⟨c, hc⟩ := h.exists_compLp (PiLp 2 fun _ : Fin 4 => V)
  refine ⟨a, fun G => ?_⟩
  have hR (i l : Fin 4) : StronglyMeasurable fun x =>
      (h.comap G).turnAlong G.toStretch j x i l := by
    simp only [MetricFrame.Stretch.turnAlong, Matrix.mul_apply]
    exact Finset.stronglyMeasurable_fun_sum _ fun p _ => (Finset.stronglyMeasurable_fun_sum _
      fun q _ => ((h.comap G).stronglyMeasurable_apply i q).mul
        (h.stronglyMeasurable_derivMatrix q p)).mul
          ((G.inv.stronglyMeasurable_apply p l).comp_measurable h.contMDiff.continuous.measurable)
  obtain ⟨e, he⟩ := exists_turnLp (μ := T'.volume) (h.turnAlong_comap_mem G) hR
    (U := fun x => (U x).symm) h.isCovered_pull_symm.stronglyMeasurable
      h.isCovered_pull.stronglyMeasurable
  refine ⟨c.trans e, fun s hs => (h.ae_iff (· ∈ s)).2 hs, ha, fun f => ?_⟩
  filter_upwards [he (c f), hc f] with x h1 h2
  exact h1.trans (congrArg _ h2)

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The isomorphisms are unique. -/
theorem CarriesForms.unique (h : CarriesForms a b j U G G') {a' : F.forms.jets ≃L[ℝ] F'.forms.jets}
    {b' : Lp (PiLp 2 fun _ : Fin 4 => V) 2 T.volume ≃L[ℝ]
      Lp (PiLp 2 fun _ : Fin 4 => V) 2 T'.volume} (h' : CarriesForms a' b' j U G G') :
    a = a' ∧ b = b' :=
  ⟨ContinuousLinearEquiv.ext (funext fun J => F'.forms.injective_jetValue
    (Lp.ext ((h.jetValue_eq J).trans (h'.jetValue_eq J).symm))),
    ContinuousLinearEquiv.ext (funext fun f => Lp.ext ((h.apply_eq f).trans (h'.apply_eq f).symm))⟩

namespace IsEquivalence

variable (h : F'.IsEquivalence F j U K)
  {s : Matrix (Fin 4) (Fin 4) ℝ → (PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => V) →L[ℝ]
    PiLp 2 fun _ : Fin 4 => V} {hs : Continuous s}
include h

/-- **The deformation operators correspond** up to compact operators. -/
theorem isCompactOperator_sub (hab : CarriesForms a b j U G (h.comap G))
    (hs' : ∀ m, s m = symbolMap (valueSymbol V) ∘L formMap m (formMap m (.id ℝ V))) :
    IsCompactOperator (F'.forms.metricOperator hs (h.comap G) ∘L a.toContinuousLinearMap -
      b.toContinuousLinearMap ∘L F.forms.metricOperator hs G) := by
  obtain ⟨a', Q, hQ, h1, h2⟩ := h.isChange.exists_jetEquiv h.isCompact h.isIdentification_pull.forms
    h.source_eq h.target_eq
  obtain rfl : a' = a := ContinuousLinearEquiv.ext (funext fun J => F'.forms.injective_jetValue
    (Lp.ext ((h1 J).trans (hab.jetValue_eq J).symm)))
  refine isCompactOperator_metricOperator_sub hs hs hQ h2 hab.apply_eq hab.tendsto_ae fun x v => ?_
  have h3 (A B : Matrix (Fin 4) (Fin 4) ℝ) (W W' : V →L[ℝ] V) :
      formMap A W ∘L formMap B W' = formMap (A * B) (W ∘L W') :=
    ContinuousLinearMap.ext (formMap_formMap A B W W')
  rw [hs', hs', ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← symbolMap_formMap (h.turnAlong_comap_mem G x), formMap_formMap, formMap_formMap, h3, h3,
    (h.comap G).turnAlong_mul G.toStretch j x]
  rfl

omit [T2Space M] in
/-- The isomorphisms of the values depend continuously on the metric. -/
private theorem continuous_of_carriesForms {Z : Type*} [TopologicalSpace Z] {c : Z → T.Metric}
    (hc : Continuous c) (hc' : Continuous fun z => h.comap (c z))
    {b : Z → Lp (PiLp 2 fun _ : Fin 4 => V) 2 T.volume ≃L[ℝ]
      Lp (PiLp 2 fun _ : Fin 4 => V) 2 T'.volume}
    (hb : ∀ z, CarriesForms a (b z) j U (c z) (h.comap (c z))) :
    Continuous fun z => (b z).toContinuousLinearMap := by
  obtain ⟨d, hd⟩ := h.exists_compLp (PiLp 2 fun _ : Fin 4 => V)
  let A (R : Matrix (Fin 4) (Fin 4) ℝ) :
      (PiLp 2 fun _ : Fin 4 => V) →L[ℝ] PiLp 2 fun _ : Fin 4 => V :=
    gradientMap (∑ k, R k 0 • (symbolMatrix k * R)) (.id ℝ V)
  have hA : Continuous A := (continuous_gradientMap (y := fun _ => .id ℝ V) continuous_const).comp
    (continuous_finsetSum _ fun k _ => (continuous_id.matrix_elem k 0).smul
      (continuous_const.matrix_mul continuous_id))
  have hA' {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
      (W : V →L[ℝ] V) (v : PiLp 2 fun _ : Fin 4 => V) :
      formMap (valueTurn R) W v = A R (formMap 1 W v) := PiLp.ext fun i => by
    rw [valueTurn_eq_sum hR, gradientMap_apply, ← formMap_apply, formMap_formMap, mul_one]
    rfl
  refine continuous_equiv fun z₀ ε hε => ?_
  let B : ℝ := √(4 : ℕ) * ((4 : ℕ) * (1 * 1))
  let C : ℝ := ‖d.toContinuousLinearMap‖ + 1
  have hB : 0 < B := by positivity
  have hC : 0 < C := by positivity
  filter_upwards [h.eventually_norm_turnAlong_sub_le (a := A) hA hc hc' z₀ (ε := ε / (B * C))
    (by positivity)] with z hz f
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := ε / (B * C) * B) (g := d f) ?_).trans ?_
  · filter_upwards [(hb z).apply_eq f, (hb z₀).apply_eq f, Lp.coeFn_sub (b z f) (b z₀ f), hd f]
      with x h1 h2 h3 h4
    refine (congrArg norm h3).trans_le ?_
    rw [Pi.sub_apply, h1, h2, h4, hA' (h.turnAlong_comap_mem _ x),
      hA' (h.turnAlong_comap_mem _ x), ← sub_apply, mul_assoc]
    refine ContinuousLinearMap.le_of_opNorm_le_of_le _ (hz x) (ContinuousLinearMap.le_of_opNorm_le _
      (norm_formMap_le zero_le_one (fun i l => ?_)
        (U x).symm.toLinearIsometry.norm_toContinuousLinearMap_le) _)
    rw [Matrix.one_apply]
    split_ifs <;> simp
  · have h1 : ‖d f‖ ≤ C * ‖f‖ := (d.toContinuousLinearMap.le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg f))
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    field_simp

/-- **Signs of the operators** on the two manifolds for all metrics correspond up to one sign. -/
theorem exists_isMultiple
    {𝒟 : T.Metric → Set (F.forms.jets →L[ℝ] Lp (PiLp 2 fun _ : Fin 4 => V) 2 T.volume)}
    {σ : T.Metric → BorderFunction F.forms.jets (Lp (PiLp 2 fun _ : Fin 4 => V) 2 T.volume)}
    {𝒟' : T'.Metric → Set (F'.forms.jets →L[ℝ] Lp (PiLp 2 fun _ : Fin 4 => V) 2 T'.volume)}
    {σ' : T'.Metric → BorderFunction F'.forms.jets (Lp (PiLp 2 fun _ : Fin 4 => V) 2 T'.volume)}
    (hσ : OrientsMoving (F.forms.metricOperator hs) 𝒟 σ)
    (hσ' : OrientsMoving (F'.forms.metricOperator hs) 𝒟' σ')
    (h𝒟 : ∀ {G a b}, CarriesForms a b j U G (h.comap G) → ∀ D ∈ 𝒟 G,
      b.toContinuousLinearMap ∘L D ∘L a.symm.toContinuousLinearMap ∈ 𝒟' (h.comap G)) :
    ∃ c : ℤ, c * c = 1 ∧ ∀ {G a b}, CarriesForms a b j U G (h.comap G) →
      IsMultiple c (𝒟 G) (σ G) ((σ' (h.comap G)).carried a.symm b.symm) := by
  obtain ⟨a, ha⟩ := h.exists_carriesForms
  choose b hb using ha
  obtain ⟨c, hc, h1⟩ := hσ.exists_isMultiple_carried hσ' (fun G => h𝒟 (hb G)) fun G₀ G₁ =>
    (h.exists_path G₀ G₁).imp fun c h1 => ⟨h1.1, h1.2.1,
      h.continuous_of_carriesForms h1.1 h1.2.1 fun t => hb (c t), h1.2.2⟩
  refine ⟨c, hc, fun {G a' b'} hab => ?_⟩
  obtain ⟨rfl, rfl⟩ : a' = a ∧ b' = b G := hab.unique (hb G)
  exact h1 G

end IsEquivalence

end FurtherProofs.InstantonKnot.MetricBundle
