/-
The orientations of the singular instanton complex, from signs over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.SwitchLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ContinuedSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FormSigns
import Canon.Lemmas.FurtherProofs.SingularForms.UnitField
import Canon.Lemmas.FurtherProofs.SingularSigns.Complex
import Canon.Lemmas.FurtherProofs.SingularSigns.FramingTransport
import Canon.Lemmas.FurtherProofs.SingularSigns.Spaces
import Canon.Lemmas.FurtherProofs.SingularSigns.TrajectorySigns

/-!
# Orientations of the singular instanton complex

Signs in normal form over the orbifold of a link with an arc orient the critical points of the
singular instanton complex and its trajectories.

## Main definitions

* `FurtherProofs.Orbifold.IsOrientedBy`: orientations which belong to signs over the orbifold.
* `FurtherProofs.Orbifold.WeightedSpaces.AreFramingSigns`: the signs of all framings of critical
  connections.
* `FurtherProofs.Orbifold.IsFramedBy`: these signs for signs of all limits over the cylinder.

## Main results

* `FurtherProofs.Orbifold.IsSphere.exists_isOrientedBy`: **orientations** from signs in normal
  form.
* `FurtherProofs.Orbifold.IsSphere.exists_isFramedBy`: **orientations** for a field tangent to the
  link.
* `FurtherProofs.Orbifold.IsOrientedBy.isTrajectorySign_iff_of_isVelocitySign`: the sign of a
  trajectory is the one with which it is counted over the orbifold.
-/

open scoped Manifold ContDiff NNReal Quaternion RealInnerProductSpace BoundedContinuousFunction
  Topology
open Set SingularInstanton MeasureTheory UniformSpace Filter

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction CarriesTerm ImaginaryForm IsMultiple OrientsMoving)
open OrbifoldSpace

set_option maxSynthPendingDepth 3

/-- The critical points of the singular instanton complex have the signs `σ₀` and `σ'`.  The sign of
a trajectory is that of the linearised equation over the orbifold for the signs `σ`, which the
velocity orients. -/
structure IsOrientedBy (N : SliceDatum (𝓡 3)) (V : Set ℍ[ℝ]) (G R : Gram) (A₀ : Form)
    (r : N.Slice → ℍ[ℝ]) (f : Form → ℝ) (w : Fin 3 → ℍ[ℝ] → ℝ) (θ : Form)
    (cls : Form → N.CriticalClass) (σ : {B // N.term.IsCritical B} → {B // N.term.IsCritical B} →
      BorderFunction N.bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)) (σ₀ : Border PairPath PairPath → ℤ)
    (σ' : Form → Border PairPath PairPath → ℤ) : Prop
    extends IsOriented V G A₀ f w θ cls σ₀ σ' where
  isTrajectorySign_iff {α β : Form} {A : ℝ → Form} {b b' : Border PairPath PairPath}
      {X Y : {B // N.term.IsCritical B}} {j : N.bundle.cylinder.imaginaryForms.jets}
      {S : N.bundle.cylinder.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
        Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin 1 → ℝ)} {τ : ℤ} :
    α ∈ criticalSet V G A₀ f → β ∈ criticalSet V G A₀ f →
    X.1 = toForm V R r N.bundle (α - A₀) → Y.1 = toForm V R r N.bundle (β - A₀) →
    IsFlowLine V G A₀ f α β A →
    N.IsVelocityOperator (fun t => toForm V R r N.bundle (A t - A₀)) j S →
    (cylinderData V G).IsFraming (endOperator V G f w α) b →
    (cylinderData V G).IsFraming (endOperator V G f w β) b' →
      (IsTrajectorySign V G f w b b' A τ ↔ τ = σ' α b * σ' β b' * σ Y X S)

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : N.Slice → ℍ[ℝ]}
  {f : Form → ℝ} {w : Fin 3 → ℍ[ℝ] → ℝ} {v : N.UnitForm}

/-- The framings of the critical connections have the signs `σ'`, for the signs `ς` of the operators
over the cylinder with a small weight. -/
def WeightedSpaces.AreFramingSigns (𝒮 : WeightedSpaces N V G) (R : Gram) (A₀ : Form)
    (r : N.Slice → ℍ[ℝ]) (f : Form → ℝ) (w : Fin 3 → ℍ[ℝ] → ℝ) (v : N.UnitForm)
    (ς : ℝ → N.EndLabel → N.EndLabel → BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)) (σ' : Form → Border PairPath PairPath → ℤ) :
    Prop :=
  ∀ {β : Form} {b : Border PairPath PairPath} {X : {B // N.term.IsCritical B}},
    β ∈ criticalSet V G A₀ f → X.1 = toForm V R r N.bundle (β - A₀) →
    (cylinderData V G).IsFraming (endOperator V G f w β) b → IsUnit (σ' β b) ∧
      𝒮.HasSign (v.switch (N.term.limitTerm X.2.1)) (fun ε => ς ε (.inl X) (.inr X)) b (σ' β b)

variable (N V G R A₀ r f w) in
/-- The framings of the critical connections have the signs `σ'`, which belong to the signs `D` of
all limits over the cylinder.  The complex structure of `D` is that of the field `w`. -/
def IsFramedBy (D : N.NormalSigns) (σ' : Form → Border PairPath PairPath → ℤ) : Prop :=
  (∀ x, r x ∈ V → D.unitForm.toFun x = -readField G R r w x) ∧
    ∃ (ε₀ : ℝ) (ς : ℝ → N.EndLabel → N.EndLabel →
        BorderFunction N.bundle.cylinder.imaginaryForms.jets
          (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)) (𝒮 : WeightedSpaces N V G),
      SliceDatum.AreContinuedSigns D.signs ε₀ ς ∧ 𝒮.IsReadBy R r ∧
        𝒮.AreFramingSigns R A₀ r f w D.unitForm ς σ'

/-- A framing has only one sign. -/
private theorem WeightedSpaces.IsLine.eq_of_hasSign {𝒮 : WeightedSpaces N V G}
    {D : PairPath → PairPath} {c : ℝ →ᵇ N.ZeroTerm} {c₀ c₁ : N.ZeroTerm} {σ : N.WeightSigns}
    {b : Border PairPath PairPath} {s s' : ℤ} (hD : 𝒮.IsLine D c) (hσ : N.AreSmallSigns c₀ c₁ σ)
    (h₀ : Tendsto c atBot (𝓝 c₀)) (h₁ : Tendsto c atTop (𝓝 c₁))
    (hb : (cylinderData V G).IsFraming D b) (hs : 𝒮.HasSign c σ b s) (hs' : 𝒮.HasSign c σ b s') :
    s = s' := by
  obtain ⟨t, ht, h⟩ := hD.exists_hasSign hσ h₀ h₁ hb
  exact ht.mul_left_cancel ((hD.hasRelSign hσ h₀ h₁ hb.1 hb.1 h hs).unique
    (hD.hasRelSign hσ h₀ h₁ hb.1 hb.1 h hs'))

/-- The limits of a path after a translation, for the opposite times. -/
private theorem tendsto_sub_const {M : Type*} [NormedAddCommGroup M] {c : ℝ →ᵇ M} {x y : M}
    (h₀ : Tendsto c atBot (𝓝 x)) (h₁ : Tendsto c atTop (𝓝 y)) (z : M) :
    Tendsto (fun t => (c - .const ℝ z) (-1 * t)) atBot (𝓝 (y - z)) ∧
      Tendsto (fun t => (c - .const ℝ z) (-1 * t)) atTop (𝓝 (x - z)) := by
  simp only [neg_one_mul]
  exact ⟨(h₁.comp tendsto_neg_atBot_atTop).sub_const z,
    (h₀.comp tendsto_neg_atTop_atBot).sub_const z⟩

namespace SliceDatum

/-- The signs of the operators which orient critical connections are signs for small weights. -/
private theorem AreEndSigns.areSmallSigns {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {ς : ℝ → N.EndLabel → N.EndLabel → BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)} (hς : AreEndSigns v (Ioc 0 ε₀) ς)
    (X : {B // N.term.IsCritical B}) : N.AreSmallSigns (v.complexPart (N.term.limitTerm X.2.1))
      (N.term.limitTerm X.2.1) fun ε => ς ε (.inl X) (.inr X) where
  eventually_isInvertible := by
    filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
    exact ⟨hς.isInvertible hε (.inr X), hς.isInvertible hε (.inl X)⟩
  exists_orientsMoving := ⟨ε₀, hε₀, hς.orientsMoving (.inl X) (.inr X)⟩

/-- The operator which orients a critical connection, with a weight. -/
private theorem line_switch_sub_mem (v : N.UnitForm) (ε : ℝ) (X : {B // N.term.IsCritical B}) :
    N.line (v.switch (N.term.limitTerm X.2.1) - .const ℝ (ε • .id ℝ _)) ∈
      endLines v ε (.inl X) (.inr X) := by
  have h := tendsto_switch v (N.term.limitTerm X.2.1)
  have h' := tendsto_sub_const h.1 h.2 (ε • .id ℝ _)
  exact ⟨_, h'.1, h'.2, rfl⟩

end SliceDatum

/-- An isometry which carries two terms carries the terms between them. -/
private theorem carriesTerm_add_smul {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {D : Module.End ℝ S} {U : S ≃ₗᵢ[ℝ] S} {b b' c c' : Completion S →L[ℝ] Completion S}
    (h : CarriesTerm D U b b') (h' : CarriesTerm D U c c') (s : ℝ) :
    CarriesTerm D U ((1 - s) • b + s • c) ((1 - s) • b' + s • c') := fun v => by
  have e (x y z : Completion S) : (1 - s) • x + s • y + z = (1 - s) • (x + z) + s • (y + z) := by
    module
  simp only [add_apply, smul_apply]
  rw [e, e, h, h', ← map_smul, ← map_smul, ← map_add]

namespace SliceDatum

/-- Gauge transformations carry the complex linear parts of terms. -/
private theorem carriesTerm_complexPart (v : N.UnitForm) (k : N.bundle.gaugeGroup)
    {β β' : N.ZeroTerm} (h : CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator
      (N.bundle.conjugatePairs k) β β') :
    CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator (N.bundle.conjugatePairs k)
      (v.complexPart β) (v.complexPart β') := by
  obtain rfl := (carriesTerm_conjugateTerm k β).eq h
  exact v.conjugateTerm_complexPart k β ▸ carriesTerm_conjugateTerm k (v.complexPart β)

private theorem carriesTerm_switch (v : N.UnitForm) (k : N.bundle.gaugeGroup) {β β' : N.ZeroTerm}
    (h : CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator (N.bundle.conjugatePairs k)
      β β') (t : ℝ) : CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator
        (N.bundle.conjugatePairs k) (v.switch β t) (v.switch β' t) :=
  carriesTerm_add_smul h (carriesTerm_complexPart v k h) (Real.smoothTransition (-t))

private theorem line_switch (v : N.UnitForm) (k : N.bundle.gaugeGroup) {β β' : N.ZeroTerm}
    (h : CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator (N.bundle.conjugatePairs k)
      β β') (K : N.bundle.cylinder.imaginaryForms.jets) :
    N.line (v.switch β') (N.conjugateJets k K) = N.conjugateLp k (N.line (v.switch β) K) :=
  line_conjugateJets k (carriesTerm_switch v k h) K

/-- The terms of a critical connection are carried to those of its image. -/
private theorem carriesTerm_of_eq_smul {k : N.bundle.gaugeGroup} {X Y : {B // N.term.IsCritical B}}
    (h : Y = k • X) : CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator
      (N.bundle.conjugatePairs k) (N.term.limitTerm X.2.1) (N.term.limitTerm Y.2.1) := by
  subst h
  exact N.term.carriesTerm_limitTerm X.2.1 k (k • X).2.1

end SliceDatum

/-- Gauge transformations keep the signs of the operators which orient critical connections. -/
private theorem SliceDatum.AreEndSigns.isMultiple {𝒲 : Set ℝ}
    {ς : ℝ → N.EndLabel → N.EndLabel → BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)} (hς : AreEndSigns v 𝒲 ς) {ε : ℝ}
    (hε : ε ∈ 𝒲) {k : N.bundle.gaugeGroup} {X Y : {B // N.term.IsCritical B}} (hY : Y = k • X) :
    IsMultiple 1 {N.line (v.switch (N.term.limitTerm X.2.1) - .const ℝ (ε • .id ℝ _))}
      (ς ε (.inl X) (.inr X))
      ((ς ε (.inl Y) (.inr Y)).carried (N.conjugateJets k).symm (N.conjugateLp k).symm) := by
  subst hY
  intro p q S hS hS'
  have h := (hς.isNormalLine hε).isKept k (.inl X) (.inr X) S
  refine h ?_ hS'
  rw [mem_singleton_iff.1 hS]
  exact SliceDatum.line_switch_sub_mem v ε X

/-- **Gauge transformations** carry the framings of critical connections along, and keep their
signs. -/
private theorem WeightedSpaces.IsReadBy.isFraming_transport {𝒮 : WeightedSpaces N V G}
    (h𝒮 : 𝒮.IsReadBy R r) (h : IsSphere V G A₀ R N.bundle r) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {ς : ℝ → N.EndLabel → N.EndLabel → BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
    (hς : SliceDatum.AreEndSigns v (Ioc 0 ε₀) ς) {D : PairPath → PairPath}
    {X Y : {B // N.term.IsCritical B}} (hD : 𝒮.IsLine D (v.switch (N.term.limitTerm Y.2.1)))
    {g : ℍ[ℝ] → ℍ[ℝ]} (hg : g ∈ gaugeGroup V) {u : N.bundle.gaugeGroup}
    (hu : ∀ x, r x ∈ V → u.1 x = g (r x)) (hY : Y = u⁻¹ • X) {b : Border PairPath PairPath} {s : ℤ}
    (hb : (cylinderData V G).IsTestBorder b)
    (hs : 𝒮.HasSign (v.switch (N.term.limitTerm X.2.1)) (fun ε => ς ε (.inl X) (.inr X)) b s) :
    (cylinderData V G).IsFraming D (b.transport (gaugeConj g) (gaugeConj g⁻¹)) ∧
      𝒮.HasSign (v.switch (N.term.limitTerm Y.2.1)) (fun ε => ς ε (.inl Y) (.inr Y))
        (b.transport (gaugeConj g) (gaugeConj g⁻¹)) s := by
  refine IsLine.isFraming_transport h𝒮 h hD hg hu
    (SliceDatum.line_switch v _ (SliceDatum.carriesTerm_of_eq_smul hY)) ?_ hb hs
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  exact hς.isMultiple hε hY

private theorem sub_zero_smul {M : Type*} [AddCommGroup M] [Module ℝ M] (x y : M) :
    x - (0 : ℝ) • y = x := by
  simp

/-- The operators without a weight. -/
private theorem SliceDatum.endLines_zero (v : N.UnitForm) (X Y : {B // N.term.IsCritical B}) :
    endLines v 0 (.inl X) (.inl Y) =
      N.lines (-1) (N.term.limitTerm X.2.1) (N.term.limitTerm Y.2.1) :=
  congrArg₂ (N.lines (-1)) (sub_zero_smul _ _) (sub_zero_smul _ _)

variable [CompactSpace (Cover (𝓡 3) N.Slice)]

/-- The operator which orients a connection, over the orbifold. -/
theorem WeightedSpaces.IsReadBy.isLine_endOperator {𝒮 : WeightedSpaces N V G}
    (h𝒮 : 𝒮.IsReadBy R r) (h : IsSphere V G A₀ R N.bundle r) (hf : IsTermOf V R r G A₀ f N.term)
    (hw : ∀ a, SmoothOn (w a) V) (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x)
    {β : Form} (hβ : β ∈ configurationSpace V G A₀) {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : N.bundle.IsConnection B) (e : B = toForm V R r N.bundle (β - A₀)) :
    𝒮.IsLine (endOperator V G f w β) (v.switch (N.term.limitTerm hB)) := by
  subst e
  exact h𝒮.isLine_transitionOperator h hf hw hv (fun _ => hβ) hB.path
    (Real.smoothTransition.continuous.comp continuous_neg) fun t => rfl

namespace IsSphere

variable [ConnectedSpace N.Slice]

/-- **Orientations of the complex** from signs in normal form, which are continued to small
weights. -/
theorem exists_isOrientedBy (h : IsSphere V G A₀ R N.bundle r) (hf : IsTermOf V R r G A₀ f N.term)
    (hN : N.term.IsRegular) (hw : ∀ a, SmoothOn (w a) V)
    (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x) {θ : Form}
    (hθ : θ ∈ configurationSpace V G A₀) {cls : Form → N.CriticalClass}
    (hcls : ∀ β ∈ criticalSet V G A₀ f, ∀ X : {B // N.term.IsCritical B},
      X.1 = toForm V R r N.bundle (β - A₀) → cls β = ⟦X⟧) {𝒮 : WeightedSpaces N V G}
    (h𝒮 : 𝒮.IsReadBy R r) {σ : SliceDatum.LabelSigns v} {ε₀ : ℝ}
    {ς : ℝ → N.EndLabel → N.EndLabel → BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
    (hς : SliceDatum.AreContinuedSigns σ ε₀ ς) :
    ∃ σ₀ σ', IsOrientedBy N V G R A₀ r f w θ cls (fun Y X => σ (.inl Y) (.inl X)) σ₀ σ' ∧
      𝒮.AreFramingSigns R A₀ r f w v ς σ' := by
  obtain ⟨hε₀, hς, hσ, hσ₁⟩ := hς
  -- the base point
  have hB := h.isConnection_toForm hθ
  have hs := N.term.inner_limitTerm hB
  obtain ⟨τ, hτ⟩ := SliceDatum.exists_areSmallSigns (v.inner_complexPart hs) hs
  have hD₀ := h𝒮.isLine_endOperator h hf hw hv hθ hB rfl
  have hl₀ := SliceDatum.tendsto_switch v (N.term.limitTerm hB)
  choose! σ₀ hσ₀ using fun o => hD₀.exists_hasSign hτ hl₀.1 hl₀.2 (b := o)
  -- the critical points
  have hX {β : Form} (hβ : β ∈ criticalSet V G A₀ f) :
      ∃ X : {B // N.term.IsCritical B}, X.1 = toForm V R r N.bundle (β - A₀) :=
    ⟨⟨_, (h.isCritical_toForm_iff hf hβ.1).2 hβ.2⟩, rfl⟩
  have hD {β : Form} (hβ : β ∈ criticalSet V G A₀ f) {X : {B // N.term.IsCritical B}}
      (e : X.1 = toForm V R r N.bundle (β - A₀)) :
      𝒮.IsLine (endOperator V G f w β) (v.switch (N.term.limitTerm X.2.1)) :=
    h𝒮.isLine_endOperator h hf hw hv hβ.1 X.2.1 e
  have hl (X : {B // N.term.IsCritical B}) := SliceDatum.tendsto_switch v (N.term.limitTerm X.2.1)
  have hσ' (β : Form) (o : Border PairPath PairPath) (hβ : β ∈ criticalSet V G A₀ f)
      (ho : (cylinderData V G).IsFraming (endOperator V G f w β) o) : ∃ s, IsUnit s ∧
        ∀ X : {B // N.term.IsCritical B}, X.1 = toForm V R r N.bundle (β - A₀) →
          𝒮.HasSign (v.switch (N.term.limitTerm X.2.1)) (fun ε => ς ε (.inl X) (.inr X)) o s := by
    obtain ⟨X, e⟩ := hX hβ
    obtain ⟨s, hs, h1⟩ := (hD hβ e).exists_hasSign (hς.areSmallSigns hε₀ X) (hl X).1 (hl X).2 ho
    exact ⟨s, hs, fun X' e' => (Subtype.ext (e'.trans e.symm) : X' = X) ▸ h1⟩
  choose! σ' hσ' using hσ'
  refine ⟨σ₀, σ', {
    exists_cls := fun s => ?_
    cls_eq_iff := fun {β β'} hβ hβ' => ?_
    exists_base := hD₀.exists_isFraming hτ hl₀.1 hl₀.2
    isUnit_base := fun ho => (hσ₀ _ ho).1
    hasRelSign_base := fun ho hu =>
      hD₀.hasRelSign hτ hl₀.1 hl₀.2 ho.1 hu.1 (hσ₀ _ ho).2 (hσ₀ _ hu).2
    exists_isFraming := fun {β} hβ => ?_
    isUnit := fun hβ ho => (hσ' _ _ hβ ho).1
    hasRelSign := fun {β o u} hβ ho hu => ?_
    transport := fun {β β' g o} hβ hβ' hg e ho => ?_
    isTrajectorySign_iff := fun {α β A b b' X Y j S τ} hα hβ hX hY hA hS hb hb' => ?_ },
    fun {β o X} hβ hX ho => ⟨(hσ' β o hβ ho).1, (hσ' β o hβ ho).2 X hX⟩⟩
  · obtain ⟨X, rfl⟩ := Quotient.exists_rep s
    have e : toForm V R r N.bundle (A₀ + ofForm V R r X.1 - A₀) = X.1 := by
      rw [add_sub_cancel_left, h.toForm_ofForm X.2.1]
    have h1 := h.add_ofForm_mem X.2.1
    have h2 : A₀ + ofForm V R r X.1 ∈ criticalSet V G A₀ f :=
      ⟨h1, (h.isCritical_toForm_iff hf h1).1 (e.symm ▸ X.2)⟩
    exact ⟨_, h2, hcls _ h2 X e.symm⟩
  · obtain ⟨X, e⟩ := hX hβ
    obtain ⟨X', e'⟩ := hX hβ'
    rw [hcls β hβ X e, hcls β' hβ' X' e']
    refine Quotient.eq.trans ((?_ : N.bundle.IsGaugeEquivalent X.1 X'.1 ↔ _).trans
      ((h.isGaugeEquivalent_toForm_iff hβ.1 hβ'.1).trans (exists_congr fun g => and_congr_right
        fun _ => forall_congr' fun i => forall₂_congr fun q _ => eq_comm)))
    rw [e, e']
  · obtain ⟨X, e⟩ := hX hβ
    exact (hD hβ e).exists_isFraming (hς.areSmallSigns hε₀ X) (hl X).1 (hl X).2
  · obtain ⟨X, e⟩ := hX hβ
    exact (hD hβ e).hasRelSign (hς.areSmallSigns hε₀ X) (hl X).1 (hl X).2 ho.1 hu.1
      ((hσ' β o hβ ho).2 X e) ((hσ' β u hβ hu).2 X e)
  · obtain ⟨X, hX1⟩ := hX hβ
    obtain ⟨X', hX2⟩ := hX hβ'
    obtain ⟨u, hu, hu1, hu2⟩ := h.exists_mem_gaugeGroup hβ.1 hβ'.1 hg fun i q hq => (e i q hq).symm
    have h1 : X' = (⟨u, hu⟩ : N.bundle.gaugeGroup)⁻¹ • X := Subtype.ext <| by
      show X'.1 = N.bundle.gaugeTransform (_⁻¹⁻¹ : N.bundle.gaugeGroup).1 X.1
      rw [inv_inv, hX1, hu2, hX2]
    obtain ⟨h2, h3⟩ := h𝒮.isFraming_transport h hε₀ hς (hD hβ' hX2) hg hu1 h1 ho.1
      ((hσ' β o hβ ho).2 X hX1)
    exact ⟨h2, (hD hβ' hX2).eq_of_hasSign (hς.areSmallSigns hε₀ X') (hl X').1 (hl X').2 h2
      ((hσ' β' _ hβ' h2).2 X' hX2) h3⟩
  · have h1 := hσ₁ Y X S (mem_of_eq_of_mem hS.corner_eq
      ((SliceDatum.endLines_zero v Y X).ge (h.operator_mem_lines hf hα hβ hA hX hY)))
        hS.isInvertible
    rw [h𝒮.isTrajectorySign_iff h hf hN hw hv hα hβ hA hX hY hS hε₀ hς (hσ Y X) hb hb'
      ((hσ' α b hα hb).2 X hX) ((hσ' β b' hβ hb').2 Y hY), h1, one_mul]

/-- **Orientations of the complex** for a field which is tangent to the link, from signs of all
limits whose complex structure is that of the field. -/
theorem exists_isFramedBy {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsSphere Γ.complement G A₀ R N.bundle r) (hf : IsTermOf Γ.complement R r G A₀ f N.term)
    (hN : N.term.IsRegular) (J : TangentField Γ.link) {D : N.NormalSigns}
    (hD : ∀ x, r x ∈ Γ.complement →
      D.unitForm.toFun x = -readField G R r (unitField G J.toFun) x) {θ : Form}
    (hθ : θ ∈ configurationSpace Γ.complement G A₀) {cls : Form → N.CriticalClass}
    (hcls : ∀ β ∈ criticalSet Γ.complement G A₀ f, ∀ X : {B // N.term.IsCritical B},
      X.1 = toForm Γ.complement R r N.bundle (β - A₀) → cls β = ⟦X⟧) :
    ∃ σ₀ σ', IsOrientedBy N Γ.complement G R A₀ r f (unitField G J.toFun) θ cls
        (fun Y X => D.signs (.inl Y) (.inl X)) σ₀ σ' ∧
      IsFramedBy N Γ.complement G R A₀ r f (unitField G J.toFun) D σ' := by
  obtain ⟨𝒮, h𝒮⟩ := h.exists_weightedSpaces
  have := N.term.finite_criticalClass hN
  have hτ : SliceDatum.LabelSigns.IsNormal D.signs := D.areNormalSigns.isNormalLine (by norm_num)
  obtain ⟨ε₀, ς, hς⟩ := hτ.exists_areContinuedSigns hN
  obtain ⟨σ₀, σ', h1, h2⟩ := h.exists_isOrientedBy hf hN
    (h.isReading.smoothOn_unitField (fun q hq => (h.eq_inter_sphere.le hq).2) J) hD hθ hcls h𝒮 hς
  exact ⟨σ₀, σ', h1, hD, ε₀, ς, 𝒮, hς, h𝒮, h2⟩

end IsSphere

/-- **The sign of a trajectory** is the one with which it is counted over the orbifold. -/
theorem IsOrientedBy.isTrajectorySign_iff_of_isVelocitySign {θ : Form}
    {cls : Form → N.CriticalClass} {σ : SliceDatum.LabelSigns v} {σ₀ : Border PairPath PairPath → ℤ}
    {σ' : Form → Border PairPath PairPath → ℤ}
    (h : IsOrientedBy N V G R A₀ r f w θ cls (fun Y X => σ (.inl Y) (.inl X)) σ₀ σ')
    (hr : IsSphere V G A₀ R N.bundle r) (hf : IsTermOf V R r G A₀ f N.term) {o : N.Signs}
    (ho : SliceDatum.IsNormal v o σ) {α β : Form} {A : ℝ → Form} {b b' : Border PairPath PairPath}
    {X Y : {B // N.term.IsCritical B}} {ς τ : ℤ} (hα : α ∈ criticalSet V G A₀ f)
    (hβ : β ∈ criticalSet V G A₀ f) (hX : X.1 = toForm V R r N.bundle (α - A₀))
    (hY : Y.1 = toForm V R r N.bundle (β - A₀)) (hA : IsFlowLine V G A₀ f α β A)
    (hb : (cylinderData V G).IsFraming (endOperator V G f w α) b)
    (hb' : (cylinderData V G).IsFraming (endOperator V G f w β) b')
    (hς : SliceDatum.IsVelocitySign (o (SliceDatum.limits ⟦X⟧ ⟦Y⟧))
      (fun t => toForm V R r N.bundle (A t - A₀)) ς) :
    IsTrajectorySign V G f w b b' A τ ↔ τ = σ' α b * σ' β b' * ς := by
  have h1 := hς 0
  simp only [add_zero] at h1
  obtain ⟨j, S, hS, hK, rfl⟩ := h1
  have h2 := hr.isTrajectory_toForm hf hα.1 hβ.1 hA
  rw [← hX, ← hY] at h2
  rw [h.isTrajectorySign_iff hα hβ hX hY hA hS hb hb', ho.sign_eq X Y hK
    (SliceDatum.pathForm_mem_near finrank_euclideanSpace_fin h2) hS.corner_eq hS.isInvertible]

end FurtherProofs.Orbifold
