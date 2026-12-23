/-
Signs of the framings which orient critical points of the Floer complex of a link with an arc.
-/
import Canon.Lemmas.GaugeAnalysis.InstantonChain.ChainClasses
import Canon.Lemmas.FurtherNotions.InstantonSigns.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.EndSigns
import Canon.Lemmas.FurtherProofs.SingularSigns.Complex
import Canon.Lemmas.FurtherProofs.SingularSigns.FramingTransport
import Canon.Lemmas.FurtherProofs.SingularSigns.Spaces
import Canon.Lemmas.FurtherProofs.SingularSigns.TransitionLines

/-!
# Signs of critical points

A critical point of the Floer complex of a link with an arc is oriented by framings of an operator
over the cylinder.  Over an orbifold the framings have signs: relative signs are products of signs,
and gauge transformations keep the signs.

## Main definitions

* `FurtherNotions.InstantonSigns.endPath`: the terms of the operator which orients a connection.
* `FurtherNotions.InstantonSigns.HasEndSign`: the sign of a framing.

## Main results

* `FurtherNotions.InstantonSigns.IsRead.exists_hasEndSign`: framings exist, and they have signs.
* `FurtherNotions.InstantonSigns.IsRead.isFraming_transport`: gauge transformations.
* `FurtherNotions.InstantonSigns.IsRead.exists_isOriented`: **the signs of the Floer complex**.
-/

open scoped Manifold Quaternion BoundedContinuousFunction Topology RealInnerProductSpace
open Filter MeasureTheory Set UniformSpace SingularInstanton FurtherProofs.Orbifold

noncomputable section

namespace FurtherNotions.InstantonSigns

set_option maxSynthPendingDepth 3

open GaugeAnalysis.InstantonChain (GaugeRel)
open FurtherProofs.InstantonKnot (BorderFunction CarriesTerm ImaginaryForm IsMultiple)

section Abstract

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The path from `x` at early times to `y` at late times. -/
def stepPath (x y : X) : ℝ →ᵇ X :=
  .ofNormedAddCommGroup (fun t => (1 - Real.smoothTransition (-t)) • y +
    Real.smoothTransition (-t) • x) (by fun_prop) (‖y‖ + ‖x‖) fun t => by
      have h0 := Real.smoothTransition.nonneg (-t)
      have h1 := Real.smoothTransition.le_one (-t)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h1)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      · rw [norm_smul, Real.norm_of_nonneg h0]
        exact mul_le_of_le_one_left (norm_nonneg _) h1

theorem stepPath_apply (x y : X) (t : ℝ) : stepPath x y t =
    (1 - Real.smoothTransition (-t)) • y + Real.smoothTransition (-t) • x := rfl

theorem tendsto_stepPath (x y : X) :
    Tendsto (stepPath x y) atBot (𝓝 x) ∧ Tendsto (stepPath x y) atTop (𝓝 y) := by
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (-1)] with t ht
    rw [stepPath_apply, Real.smoothTransition.one_of_one_le (by linarith), sub_self, zero_smul,
      zero_add, one_smul]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [stepPath_apply, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, one_smul,
      zero_smul, add_zero]

omit [NormedSpace ℝ X] in
/-- A path with a weight, for the other direction of time. -/
theorem tendsto_sub_const {c : ℝ →ᵇ X} {x y : X} (h₀ : Tendsto c atBot (𝓝 x))
    (h₁ : Tendsto c atTop (𝓝 y)) (z : X) :
    Tendsto (fun t => (c - .const ℝ z) (-1 * t)) atBot (𝓝 (y - z)) ∧
      Tendsto (fun t => (c - .const ℝ z) (-1 * t)) atTop (𝓝 (x - z)) := by
  simp only [neg_one_mul]
  exact ⟨(h₁.comp tendsto_neg_atBot_atTop).sub_const z,
    (h₀.comp tendsto_neg_atTop_atBot).sub_const z⟩

/-- Terms between two terms which are carried along. -/
private theorem carriesTerm_segment {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {D : Module.End ℝ S} {U : S ≃ₗᵢ[ℝ] S} {b b' c c' : Completion S →L[ℝ] Completion S}
    (h : CarriesTerm D U b b') (h' : CarriesTerm D U c c') (s : ℝ) :
    CarriesTerm D U ((1 - s) • b + s • c) ((1 - s) • b' + s • c') := fun x => by
  have h1 := eq_sub_of_add_eq (h x)
  have h2 := eq_sub_of_add_eq (h' x)
  simp only [add_apply, smul_apply, h1, h2, map_add, map_smul]
  module

end Abstract

variable {N : SliceDatum (𝓡 3)}

/-- The path of terms of the operator which orients a connection: from the complex linear part at
early times to the whole term at late times. -/
def endPath (v : N.UnitForm) (L : N.ZeroTerm) : ℝ →ᵇ N.ZeroTerm := stepPath (v.complexPart L) L

variable {V : Set ℍ[ℝ]} {G R : Gram} {A₀ B : Form} {f : Form → ℝ} {w : Fin 3 → ℍ[ℝ] → ℝ}
  {r : N.Slice → ℍ[ℝ]} {v : N.UnitForm} {𝒮 : WeightedSpaces N V G}

/-- The operator which orients a connection over the orbifold. -/
theorem IsRead.isLine [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)]
    (h : IsRead V G A₀ f w N R r v) (h𝒮 : 𝒮.IsReadBy R r) (hB : B ∈ configurationSpace V G A₀) :
    𝒮.IsLine (endOperator V G f w B)
      (endPath v (N.term.limitTerm (h.isSphere.isConnection_toForm hB))) :=
  h𝒮.isLine_transitionOperator h.isSphere h.isTermOf h.smoothOn_field h.toFun_eq
    (fun _ => hB) (h.isSphere.isConnection_toForm hB).path
    (Real.smoothTransition.continuous.comp continuous_neg) fun _ => rfl

/-- The critical connection over the orbifold of a critical point. -/
def IsRead.critical (h : IsRead V G A₀ f w N R r v) (hB : B ∈ criticalSet V G A₀ f) :
    {B // N.term.IsCritical B} :=
  ⟨toForm V R r N.bundle (B - A₀), by
    have := h.compactSpace
    exact (h.isSphere.isCritical_toForm_iff h.isTermOf hB.1).2 hB.2⟩

variable {ε₀ : ℝ} {ς : ℝ → N.EndLabel → N.EndLabel → BorderFunction
    N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}

/-- Signs for the ends are signs of the operators which orient critical points. -/
theorem areSmallSigns (hε₀ : 0 < ε₀) (hς : SliceDatum.AreEndSigns v (Ioc 0 ε₀) ς)
    (X : {B // N.term.IsCritical B}) : N.AreSmallSigns (v.complexPart (N.term.limitTerm X.2.1))
      (N.term.limitTerm X.2.1) fun ε => ς ε (.inl X) (.inr X) where
  eventually_isInvertible := by
    filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
    exact ⟨hς.isInvertible hε (.inr X), hς.isInvertible hε (.inl X)⟩
  exists_orientsMoving := ⟨ε₀, hε₀, hς.orientsMoving (.inl X) (.inr X)⟩

/-- Gauge transformations carry the path of terms along. -/
private theorem line_endPath {X X' : {B // N.term.IsCritical B}} {g : N.bundle.gaugeGroup}
    (h : g • X = X') (K : N.bundle.cylinder.imaginaryForms.jets) :
    N.line (endPath v (N.term.limitTerm X'.2.1)) (N.conjugateJets g K) =
      N.conjugateLp g (N.line (endPath v (N.term.limitTerm X.2.1)) K) := by
  subst h
  refine SliceDatum.line_conjugateJets g (fun t => ?_) K
  have h1 := SliceDatum.carriesTerm_conjugateTerm g (N.term.limitTerm X.2.1)
  have h2 := SliceDatum.carriesTerm_conjugateTerm g (v.complexPart (N.term.limitTerm X.2.1))
  rw [v.conjugateTerm_complexPart, SliceDatum.conjugateTerm_limitTerm] at h2
  rw [SliceDatum.conjugateTerm_limitTerm] at h1
  exact carriesTerm_segment h1 h2 _

/-- The operator which orients a critical point has the limits of its ends. -/
private theorem line_mem_endLines (X : {B // N.term.IsCritical B}) (ε : ℝ) :
    N.line (endPath v (N.term.limitTerm X.2.1) - .const ℝ (ε • .id ℝ _)) ∈
      SliceDatum.endLines v ε (.inl X) (.inr X) := by
  have h := tendsto_stepPath (v.complexPart (N.term.limitTerm X.2.1)) (N.term.limitTerm X.2.1)
  have h' := tendsto_sub_const h.1 h.2 (ε • .id ℝ _)
  exact ⟨_, h'.1, h'.2, rfl⟩

/-- A gauge transformation over the orbifold carries one critical connection to another. -/
private theorem smul_eq_of_gaugeTransform_eq {X X' : {B // N.term.IsCritical B}}
    {u : N.bundle.gaugeGroup} (h : N.bundle.gaugeTransform u.1 X.1 = X'.1) : u⁻¹ • X = X' := by
  refine Subtype.ext (Eq.trans ?_ h)
  change N.bundle.gaugeTransform (u⁻¹⁻¹).1 X.1 = _
  rw [inv_inv]

/-- Gauge transformations keep the signs of the operators which orient critical points. -/
private theorem isMultiple_line (hε₀ : 0 < ε₀) (hς : SliceDatum.AreEndSigns v (Ioc 0 ε₀) ς)
    {X X' : {B // N.term.IsCritical B}} {g : N.bundle.gaugeGroup} (h : g • X = X') :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsMultiple 1 {N.line (endPath v (N.term.limitTerm X.2.1) - .const ℝ (ε • .id ℝ _))}
        (ς ε (.inl X) (.inr X)) ((ς ε (.inl X') (.inr X')).carried (N.conjugateJets g).symm
          (N.conjugateLp g).symm) := by
  subst h
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  have h1 := (hς.isNormalLine hε).isKept g (.inl X) (.inr X)
  intro p q S hS hi
  exact h1 S (by
    rw [mem_singleton_iff.1 hS]
    exact line_mem_endLines X ε) hi

/-- The framing `o` of the critical connection `X` has the sign `s`. -/
def HasEndSign (𝒮 : WeightedSpaces N V G) (v : N.UnitForm) (ς : ℝ → N.EndLabel → N.EndLabel →
      BorderFunction N.bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume))
    (X : {B // N.term.IsCritical B}) (o : Border PairPath PairPath) (s : ℤ) : Prop :=
  𝒮.HasSign (endPath v (N.term.limitTerm X.2.1)) (fun ε => ς ε (.inl X) (.inr X)) o s

/-- **Gauge transformations** carry framings of critical points along, and keep their signs. -/
theorem IsRead.isFraming_transport (h : IsRead V G A₀ f w N R r v) (h𝒮 : 𝒮.IsReadBy R r)
    (hε₀ : 0 < ε₀) (hς : SliceDatum.AreEndSigns v (Ioc 0 ε₀) ς) {β β' : Form}
    (hβ : β ∈ criticalSet V G A₀ f) (hβ' : β' ∈ criticalSet V G A₀ f) {g : ℍ[ℝ] → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup V) (e : ∀ a, ∀ x ∈ V, β' a x = gaugeTransform g β a x)
    {o : Border PairPath PairPath} (ho : (cylinderData V G).IsTestBorder o) {s : ℤ}
    (hs : HasEndSign 𝒮 v ς (h.critical hβ) o s) :
    (cylinderData V G).IsFraming (endOperator V G f w β')
        (o.transport (gaugeConj g) (gaugeConj g⁻¹)) ∧
      HasEndSign 𝒮 v ς (h.critical hβ') (o.transport (gaugeConj g) (gaugeConj g⁻¹)) s := by
  have := h.compactSpace
  obtain ⟨u, hu, hu1, hu2⟩ := h.isSphere.exists_mem_gaugeGroup hβ.1 hβ'.1 hg
    fun i q hq => (e i q hq).symm
  have h1 : (⟨u, hu⟩ : N.bundle.gaugeGroup)⁻¹ • h.critical hβ = h.critical hβ' :=
    smul_eq_of_gaugeTransform_eq hu2
  have h2 := line_endPath (v := v) h1
  have h3 := isMultiple_line hε₀ hς h1
  exact (h.isLine h𝒮 hβ'.1).isFraming_transport h𝒮 h.isSphere hg (u := ⟨u, hu⟩) hu1 h2 h3 ho hs

/-- **Framings of critical points** exist, and they have signs. -/
theorem IsRead.exists_hasEndSign (h : IsRead V G A₀ f w N R r v) (h𝒮 : 𝒮.IsReadBy R r)
    (hε₀ : 0 < ε₀) (hς : SliceDatum.AreEndSigns v (Ioc 0 ε₀) ς) {β : Form}
    (hβ : β ∈ criticalSet V G A₀ f) :
    (∃ o, (cylinderData V G).IsFraming (endOperator V G f w β) o) ∧
      ∀ o, (cylinderData V G).IsFraming (endOperator V G f w β) o →
        ∃ s, IsUnit s ∧ HasEndSign 𝒮 v ς (h.critical hβ) o s := by
  have := h.compactSpace
  have h1 := h.isLine h𝒮 hβ.1
  have h2 := areSmallSigns hε₀ hς (h.critical hβ)
  obtain ⟨h3, h4⟩ := tendsto_stepPath
    (v.complexPart (N.term.limitTerm (h.critical hβ).2.1)) (N.term.limitTerm (h.critical hβ).2.1)
  exact ⟨h1.exists_isFraming h2 h3 h4, fun o ho => h1.exists_hasSign h2 h3 h4 ho⟩

/-- **Relative signs** of framings of a critical point are products of signs. -/
theorem IsRead.hasRelSign (h : IsRead V G A₀ f w N R r v) (h𝒮 : 𝒮.IsReadBy R r)
    (hε₀ : 0 < ε₀) (hς : SliceDatum.AreEndSigns v (Ioc 0 ε₀) ς) {β : Form}
    (hβ : β ∈ criticalSet V G A₀ f) {o o' : Border PairPath PairPath} {s s' : ℤ}
    (ho : (cylinderData V G).IsTestBorder o) (ho' : (cylinderData V G).IsTestBorder o')
    (hs : HasEndSign 𝒮 v ς (h.critical hβ) o s) (hs' : HasEndSign 𝒮 v ς (h.critical hβ) o' s') :
    (cylinderData V G).HasRelSign (endOperator V G f w β) o o' (s * s') := by
  have := h.compactSpace
  have h1 := h.isLine h𝒮 hβ.1
  have h2 := areSmallSigns hε₀ hς (h.critical hβ)
  obtain ⟨h3, h4⟩ := tendsto_stepPath
    (v.complexPart (N.term.limitTerm (h.critical hβ).2.1)) (N.term.limitTerm (h.critical hβ).2.1)
  exact h1.hasRelSign h2 h3 h4 ho ho' hs hs'

/-- The framings of the base point have signs. -/
theorem IsRead.exists_baseSign (h : IsRead V G A₀ f w N R r v) (h𝒮 : 𝒮.IsReadBy R r)
    (hB : B ∈ configurationSpace V G A₀) :
    (∃ o, (cylinderData V G).IsFraming (endOperator V G f w B) o) ∧
      ∃ P : Border PairPath PairPath → ℤ → Prop,
        (∀ o, (cylinderData V G).IsFraming (endOperator V G f w B) o → ∃ s, IsUnit s ∧ P o s) ∧
        ∀ o o' s s', (cylinderData V G).IsTestBorder o → (cylinderData V G).IsTestBorder o' →
          P o s → P o' s' →
            (cylinderData V G).HasRelSign (endOperator V G f w B) o o' (s * s') := by
  have := h.compactSpace
  have hc := h.isSphere.isConnection_toForm hB
  have h1 := h.isLine h𝒮 hB
  obtain ⟨σ, h2⟩ := SliceDatum.exists_areSmallSigns (N := N)
    (v.inner_complexPart (N.term.inner_limitTerm hc)) (N.term.inner_limitTerm hc)
  obtain ⟨h3, h4⟩ := tendsto_stepPath (v.complexPart (N.term.limitTerm hc)) (N.term.limitTerm hc)
  exact ⟨h1.exists_isFraming h2 h3 h4, 𝒮.HasSign (endPath v (N.term.limitTerm hc)) σ,
    fun o ho => h1.exists_hasSign h2 h3 h4 ho, fun o o' s s' ho ho' hs hs' =>
      h1.hasRelSign h2 h3 h4 ho ho' hs hs'⟩

/-- **The signs of the Floer complex**: the framings of the critical points and of the base point
have signs which are compatible with their relative signs and with gauge transformations. -/
theorem IsRead.exists_isOriented (h : IsRead V G A₀ f w N R r v) (h𝒮 : 𝒮.IsReadBy R r)
    (hε₀ : 0 < ε₀) (hς : SliceDatum.AreEndSigns v (Ioc 0 ε₀) ς) {θ : Form}
    (hθ : θ ∈ configurationSpace V G A₀) {C : Type} {cls : Form → C}
    (hcls : ∀ s, ∃ β ∈ criticalSet V G A₀ f, cls β = s)
    (hcls' : ∀ {β β'}, β ∈ criticalSet V G A₀ f → β' ∈ criticalSet V G A₀ f →
      (cls β = cls β' ↔ GaugeRel V β β')) :
    ∃ σ₀ σ, IsOriented V G A₀ f w θ cls σ₀ σ ∧ ∀ β (hβ : β ∈ criticalSet V G A₀ f) o,
      (cylinderData V G).IsFraming (endOperator V G f w β) o →
        HasEndSign 𝒮 v ς (h.critical hβ) o (σ β o) := by
  obtain ⟨hθ1, P, hP, hP'⟩ := h.exists_baseSign h𝒮 hθ
  have h1 {β} (hβ : β ∈ criticalSet V G A₀ f) := h.exists_hasEndSign h𝒮 hε₀ hς hβ
  choose! σ₀ hσ₀ using hP
  have h2 : ∀ β o, ∃ s : ℤ, ∀ hβ : β ∈ criticalSet V G A₀ f,
      (cylinderData V G).IsFraming (endOperator V G f w β) o →
        IsUnit s ∧ HasEndSign 𝒮 v ς (h.critical hβ) o s := fun β o => by
    by_cases h3 : β ∈ criticalSet V G A₀ f ∧
      (cylinderData V G).IsFraming (endOperator V G f w β) o
    · obtain ⟨s, hs⟩ := (h1 h3.1).2 o h3.2
      exact ⟨s, fun _ _ => hs⟩
    · exact ⟨0, fun hβ ho => (h3 ⟨hβ, ho⟩).elim⟩
  choose σ hσ using h2
  have h3 {β} (hβ : β ∈ criticalSet V G A₀ f) {o o'}
      (ho : (cylinderData V G).IsFraming (endOperator V G f w β) o)
      (ho' : (cylinderData V G).IsFraming (endOperator V G f w β) o') {s}
      (hs : HasEndSign 𝒮 v ς (h.critical hβ) o s) :
      (cylinderData V G).HasRelSign (endOperator V G f w β) o o' (s * σ β o') :=
    h.hasRelSign h𝒮 hε₀ hς hβ ho.1 ho'.1 hs (hσ β o' hβ ho').2
  refine ⟨σ₀, σ, {
    exists_cls := hcls
    cls_eq_iff := hcls'
    exists_base := hθ1
    isUnit_base := fun ho => (hσ₀ _ ho).1
    hasRelSign_base := fun ho hu => hP' _ _ _ _ ho.1 hu.1 (hσ₀ _ ho).2 (hσ₀ _ hu).2
    exists_isFraming := fun hβ => (h1 hβ).1
    isUnit := fun hβ ho => (hσ _ _ hβ ho).1
    hasRelSign := fun hβ ho hu => h3 hβ ho hu (hσ _ _ hβ ho).2
    transport := fun {β β' g o} hβ hβ' hg e ho => ?_ }, fun β hβ o ho => (hσ β o hβ ho).2⟩
  obtain ⟨h4, h5⟩ := h.isFraming_transport h𝒮 hε₀ hς hβ hβ' hg e ho.1 (hσ β o hβ ho).2
  refine ⟨h4, ?_⟩
  have h6 := (h3 hβ' h4 h4 h5).unique (h3 hβ' h4 h4 (hσ _ _ hβ' h4).2)
  exact (mul_right_cancel₀ (hσ _ _ hβ' h4).1.ne_zero h6).symm

end FurtherNotions.InstantonSigns
