/-
Limits of linearised equations over closed three-manifolds and over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SliceSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Lines
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LabelAction

/-!
# Limits over manifolds and orbifolds

If a closed orbifold of dimension three with a bundle is a manifold with a bundle, then the limits
of the linearised equations over its cylinder are the same, and the gauge transformations act on
them in the same way.

## Main definition

* `FurtherProofs.Orbifold.plainLabel`: the limits.

## Main results

* `FurtherProofs.Orbifold.mem_lines_plainTerm`: the operators with given limits.
* `FurtherProofs.Orbifold.term_plainLabel`, `FurtherProofs.Orbifold.smul_plainLabel`: the terms
  of the limits and the action of the gauge transformations.
-/

open scoped Manifold ContDiff BoundedContinuousFunction Quaternion Topology
open Set Filter Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)
open FurtherProofs.InstantonKnot
  (CarriesTerm ImaginaryForm fieldForm imaginaryProduct termCongr termCongr_apply)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

/-- Operators on dense spaces which correspond have extensions which correspond. -/
private theorem termCongr_eq {S S' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] (U : S ≃ₗᵢ[ℝ] S')
    {B : Completion S →L[ℝ] Completion S} {B' : Completion S' →L[ℝ] Completion S'} {D : S → S}
    {D' : S' → S'} (hB : ∀ v : S, B v = D v) (hB' : ∀ v : S', B' v = D' v)
    (h : ∀ v, D' (U v) = U (D v)) : termCongr U B = B' := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := (completionCongr U).surjective x
  rw [termCongr_apply]
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u => rw [hB, completionCongr_coe, completionCongr_coe, hB', h]

/-- Operators which are carried along by isometries which correspond. -/
private theorem carriesTerm_termCongr {S S' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] {D : Module.End ℝ S} {U : S ≃ₗᵢ[ℝ] S}
    {b b' : Completion S →L[ℝ] Completion S} {D' : Module.End ℝ S'} {V' : S' ≃ₗᵢ[ℝ] S'}
    {V : S ≃ₗᵢ[ℝ] S'} (h : CarriesTerm D U b b') (hD : ∀ v, D' (V v) = V (D v))
    (hV : ∀ v, V' (V v) = V (U v)) : CarriesTerm D' V' (termCongr V b) (termCongr V b') := by
  simpa only [zero_smul, sub_zero] using h.termCongr hD hV 0

namespace MetricBundle.IsPlain

variable {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Operators of first order** on the smooth sections are the same. -/
theorem operator_sectionEquiv {n : ℕ} {T : MetricFrame I M n} {S : InstantonKnot.MetricFrame I M n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {F : MetricBundle T V} {G : InstantonKnot.MetricBundle S V} (h : F.IsPlain G)
    {β : Fin n → V →L[ℝ] V} (hβ : IsParallelSymbol F F β)
    (hβ' : InstantonKnot.IsParallelSymbol G G β) (u : SmoothSection F) :
    hβ'.operator (h.sectionEquiv u) = h.sectionEquiv (hβ.operator u) :=
  DFunLike.ext _ _ fun x => (hβ'.operator_apply _ x).trans
    ((Finset.sum_congr rfl fun i _ => congrArg (β i)
      (congrFun (h.deriv_eq u.isSmooth i) x).symm).trans (hβ.operator_apply u x).symm)

/-- **The terms of connections** are the same. -/
theorem termCongr_limitTerm {T : MetricFrame I M 3} {S : InstantonKnot.MetricFrame I M 3}
    {F : QuaternionBundle T} {G : InstantonKnot.QuaternionBundle S}
    (h : F.toMetricBundle.IsPlain G.toMetricBundle) (P : InstantonKnot.SliceTerm G)
    {A : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A) :
    termCongr h.imaginaryPairs.sectionEquiv ((h.ofTerm P).limitTerm hA) =
      P.limitTerm (h.isConnection_iff.1 hA) := by
  refine termCongr_eq _ (SliceTerm.limitTerm_coe _ hA)
    (InstantonKnot.SliceTerm.limitTerm_coe _ _) fun u => ?_
  rw [map_sub, ← h.hessian_sectionEquiv, ← h.imaginaryPairs.operator_sectionEquiv]

/-- **Gauge transformations** carry the same terms along. -/
theorem carriesTerm_termCongr {T : MetricFrame I M 3} {S : InstantonKnot.MetricFrame I M 3}
    {F : QuaternionBundle T} {G : InstantonKnot.QuaternionBundle S}
    (h : F.toMetricBundle.IsPlain G.toMetricBundle) {g : F.gaugeGroup} {g' : G.gaugeGroup}
    (hg : g.1 = g'.1) {b b' : Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
      Completion (SmoothSection F.imaginaryPairs)}
    (hb : CarriesTerm F.isParallelSymbol_imaginaryPairs.operator (F.conjugatePairs g) b b') :
    CarriesTerm G.isParallelSymbol_imaginaryPairs.operator (G.conjugatePairs g')
      (termCongr h.imaginaryPairs.sectionEquiv b) (termCongr h.imaginaryPairs.sectionEquiv b') :=
  Orbifold.carriesTerm_termCongr hb (fun u => h.imaginaryPairs.operator_sectionEquiv _ _ u)
    fun u => DFunLike.ext _ _ fun y =>
      (InstantonKnot.QuaternionBundle.conjugatePairs_apply g' _ y).trans
        (hg ▸ (QuaternionBundle.conjugatePairs_apply g u y).symm)

end MetricBundle.IsPlain

attribute [local instance] plainSpace

variable {N : InstantonKnot.SliceDatum I}

/-- **The cylinder is cut** at the same places. -/
theorem isCarried_cuts {ε : ℝ} (hε : ε * ε = 1) (a : ℝ) (b : Ioi (0 : ℝ)) :
    ((plainSlice N).cuts ε hε a b).IsCarried (N.cuts ε hε a b) isPlain_cylinderBundle.formJets
      isPlain_cylinderBundle.formLp
      (isPlain_cylinderBundle.formJets.prodCongr isPlain_cylinderBundle.formJets)
      (isPlain_cylinderBundle.formLp.prodCongr isPlain_cylinderBundle.formLp) := by
  have h := (isPlain_cylinderBundle (N := N)).imaginaryForms
  exact h.isCarried_pieces h h (X := ((plainSlice N).frame.cylinderEnd ε hε).laterNeck a b.2)
    (Y := (N.frame.cylinderEnd ε hε).laterNeck a b.2) rfl rfl rfl rfl rfl (ImaginaryForm 4) _ _ _ _

/-- **The operators with given limits** are the same. -/
theorem mem_lines_plainTerm {ε : ℝ} {β₀ β₁ : (plainSlice N).ZeroTerm}
    {K : (plainSlice N).bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 (plainSlice N).frame.cylinder.volume}
    (hK : K ∈ (plainSlice N).lines ε β₀ β₁) :
    isPlain_cylinderBundle.formLp.toContinuousLinearMap ∘L K ∘L
      isPlain_cylinderBundle.formJets.symm.toContinuousLinearMap ∈
        N.lines ε (plainTerm N β₀) (plainTerm N β₁) := by
  obtain ⟨b, h0, h1, rfl⟩ := hK
  refine ⟨(plainTerm N).compLeftContinuousBounded ℝ b, ((plainTerm N).continuous.tendsto _).comp h0,
    ((plainTerm N).continuous.tendsto _).comp h1, ContinuousLinearMap.ext fun J => ?_⟩
  refine (line_plainSlice b _).symm.trans (congrArg _ ?_)
  exact (isPlain_cylinderBundle (N := N)).formJets.apply_symm_apply J

/-- **The gauge transformations** of a slice are the same. -/
def plainGauge (g : (plainSlice N).bundle.gaugeGroup) : N.bundle.gaugeGroup :=
  ⟨g.1, (isPlain_plainSlice (N := N)).gaugeGroup_eq.le g.2⟩

theorem conjugate_plainGauge (g : (plainSlice N).bundle.gaugeGroup) :
    (∀ J, N.conjugateJets (plainGauge g) (isPlain_cylinderBundle.formJets J) =
      isPlain_cylinderBundle.formJets ((plainSlice N).conjugateJets g J)) ∧
      ∀ f, N.conjugateLp (plainGauge g) (isPlain_cylinderBundle.formLp f) =
        isPlain_cylinderBundle.formLp ((plainSlice N).conjugateLp g f) := by
  obtain ⟨g', h1, h2, h3⟩ := isPlain_cylinderBundle.exists_boundedGaugeGroup
    ((plainSlice N).constantGauge g)
  obtain rfl : N.constantGauge (plainGauge g) = g' := Subtype.ext (Subtype.ext h1.symm)
  exact ⟨h2, h3⟩

section Label

variable {v : (plainSlice N).UnitForm} {v₀ : N.UnitForm} (hv : v.toFun = v₀.toFun)
include hv

/-- **The complex structure** of the square integrable forms is the same. -/
theorem lpStructure_formLp (f : Lp (ImaginaryForm 4) 2 (plainSlice N).frame.cylinder.volume) :
    v₀.lpStructure (isPlain_cylinderBundle.formLp f) =
      isPlain_cylinderBundle.formLp (v.lpStructure f) := by
  have h := (isPlain_cylinderBundle (N := N)).imaginaryForms
  have h0 := h.coeFn_lpEquiv (W := ImaginaryForm 4)
  set f₀ : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume := isPlain_cylinderBundle.formLp f
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_neg (fieldMulL _ _ ((InstantonKnot.isBounded_fieldForm v₀.isSmooth).memLp
    imaginaryProduct) f₀), coeFn_fieldMulL ((InstantonKnot.isBounded_fieldForm v₀.isSmooth).memLp
      imaginaryProduct) f₀, (v.coeFn_valueTerm f).filter_mono (congrArg ae h.volume_eq).ge]
    with p h1 h2 h3
  refine (h1.trans (congrArg Neg.neg h2)).trans (Eq.trans ?_
    (h3.symm.trans (congrFun (h0 (v.lpStructure f)) p).symm))
  rw [hv]
  exact congrArg (fun a => -imaginaryProduct (fieldForm (v₀.toFun p.2)) a) (congrFun (h0 f) p)

/-- **The complex structure** of the forms of class `L²_1` is the same. -/
theorem jetStructure_formJets (K : (plainSlice N).bundle.cylinder.imaginaryForms.jets) :
    v₀.jetStructure (isPlain_cylinderBundle.formJets K) =
      isPlain_cylinderBundle.formJets (v.jetStructure K) := by
  have h := (isPlain_cylinderBundle (N := N)).imaginaryForms
  refine N.bundle.cylinder.imaginaryForms.injective_jetValue (Eq.trans ?_
    ((congrArg (h.lpEquiv _) (v.jetValue_jetStructure K)).symm.trans (h.jetValue_jetEquiv _).symm))
  refine Eq.trans ?_ ((congrArg v₀.lpStructure (h.jetValue_jetEquiv K)).trans
    (lpStructure_formLp hv _))
  exact (map_neg _ _).trans (congrArg Neg.neg (InstantonKnot.MetricBundle.jetValue_pairJets _ _ _))

omit hv in
private theorem line_const (β : (plainSlice N).ZeroTerm) :
    N.line (.const ℝ (plainTerm N β)) = isPlain_cylinderBundle.formLp.toContinuousLinearMap ∘L
      (plainSlice N).line (.const ℝ β) ∘L
        isPlain_cylinderBundle.formJets.symm.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun J => (congrArg _
    ((isPlain_cylinderBundle (N := N)).formJets.apply_symm_apply J).symm).trans
      (line_plainSlice (.const ℝ β) _)

/-- **The limits** are the same. -/
def plainLabel : SliceDatum.Label v → InstantonKnot.SliceDatum.Label v₀ :=
  Sum.map (fun B => ⟨B.1, isCritical_plainSlice.1 B.2⟩) fun β => ⟨plainTerm N β.1, by
    rw [line_const]
    exact .comp ⟨_, rfl⟩ (β.2.1.comp ⟨_, rfl⟩), by
    refine ContinuousLinearMap.ext fun J => ?_
    obtain ⟨K, rfl⟩ := (isPlain_cylinderBundle (N := N)).formJets.surjective J
    have h1 := fun K => line_plainSlice (N := N) (.const ℝ β.1) K
    exact (congrArg _ (jetStructure_formJets hv K)).trans ((h1 _).trans ((congrArg _
      (DFunLike.congr_fun β.2.2 K)).trans ((lpStructure_formLp hv _).symm.trans
        (congrArg v₀.lpStructure (h1 K).symm))))⟩

theorem term_plainLabel (s : SliceDatum.Label v) :
    (plainLabel hv s).term = plainTerm N s.term := by
  rcases s with B | β
  · exact (isPlain_plainSlice.termCongr_limitTerm N.term B.2.1).symm
  · rfl

omit hv in
variable (v) in
/-- The action of the gauge transformations on the limits. -/
abbrev plainAction : MulAction (plainSlice N).bundle.gaugeGroup (SliceDatum.Label v) :=
  (fun {N : SliceDatum I} (v : N.UnitForm) =>
    (inferInstance : MulAction N.bundle.gaugeGroup (SliceDatum.Label v))) v

omit hv in
private theorem carriesTerm_plainTerm (g : (plainSlice N).bundle.gaugeGroup)
    {b b' : (plainSlice N).ZeroTerm}
    (h : CarriesTerm (plainSlice N).bundle.isParallelSymbol_imaginaryPairs.operator
      ((plainSlice N).bundle.conjugatePairs g) b b') :
    CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator
      (N.bundle.conjugatePairs (plainGauge g)) (plainTerm N b) (plainTerm N b') :=
  MetricBundle.IsPlain.carriesTerm_termCongr (F := (plainSlice N).bundle) (G := N.bundle)
    isPlain_plainSlice (g := g) (g' := plainGauge g) rfl (b := b) (b' := b') h

attribute [local instance] plainAction in
/-- **Gauge transformations** act on the limits in the same way. -/
theorem smul_plainLabel (g : (plainSlice N).bundle.gaugeGroup) (s : SliceDatum.Label v) :
    plainLabel hv (g • s) = plainGauge g • plainLabel hv s := by
  rcases s with B | β
  · exact congrArg Sum.inl (Subtype.ext (isPlain_plainSlice.gaugeTransform_eq (g⁻¹).2))
  · exact (InstantonKnot.SliceDatum.Label.smul_inr_eq
      (carriesTerm_plainTerm g (SliceDatum.carriesTerm_conjugateTerm g β.1))).symm

end Label

end FurtherProofs.Orbifold
