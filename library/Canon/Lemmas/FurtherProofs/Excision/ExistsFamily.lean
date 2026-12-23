/-
The equation of an excision cobordism over its orbifold.
-/
import Canon.Lemmas.FurtherProofs.Excision.DividedEnds
import Canon.Lemmas.FurtherProofs.Excision.ExistsEquation
import Canon.Lemmas.FurtherProofs.Excision.ExistsGood
import Canon.Lemmas.FurtherProofs.Excision.InstantonIndex
import Canon.Lemmas.FurtherProofs.Excision.OrbitClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Components.SlicedEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Official.CommutingTerms

/-!
# The equation of an excision cobordism over its orbifold

The equation of an excision cobordism is a family over its orbifold, and the almost complex
structure orients the solutions.  For good data the solutions are regular.  The equation commutes
with the automorphisms which are gauge transformations off the tori.

## Main result

* `FarTopology.Excision.CobordismData.exists_isFamilyOf`
-/

open scoped Manifold ContDiff Quaternion
open Set GaugeAnalysis GaugeAnalysis.BifoldConnection GaugeAnalysis.Marking InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FarTopology.Excision.CobordismData

section Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {P : Family F Unit}

/-- Orientations which belong to a two-form exist. -/
private theorem exists_isOrientedBy [I.Boundaryless] [T2Space M] [Fintype κ] [DecidableEq κ]
    {D : ∀ k, (N k).NormalSigns} {w : F.TwoForm} {r : κ → ℕ}
    (hw : W.IsAtEnds (fun k => (D k).unitForm) w) (hN : ∀ k, (N k).term.IsRegular)
    (hr : ∀ j k, ε j = ε k → r j = r k → j = k) (hP : P.IsCylindrical W) :
    ∃ o : ∀ x, P.Signs (W.withLimits x), (∀ x, (o x).IsInvariant) ∧ W.IsOrientedBy D r w o := by
  obtain ⟨σ, h⟩ := hw.exists_areFormSigns hN hr
  have h1 := h.areLabelSigns.areGaugeSigns hN hw.hasComplexSigns
  refine ⟨_, P.isInvariant_signs W h1 hP.continuous_metricAt
    fun _ _ A hA => hP.operator_mem_labelClass A.2 hA, σ, h, fun l G hG B A hA hB p q R hR hi => ?_⟩
  obtain rfl : hP.metricAt l = G := (MetricFrame.Metric.mk.injEq ..).mpr hG
  exact ((P.isGivenBy_signs W h1 hP.continuous_metricAt
    (fun _ _ A hA => hP.operator_mem_labelClass A.2 hA) univ B).sign_eq
      (y := ⟨⟨(l, A), mem_univ l, hB⟩, hA⟩) hR hi).symm

end Ends

section Term

variable {X X' : TwistedLink} (T : TorusExcision X X') {A : BifoldAtlas 3 (𝓡 3) X.Y X.link}
  {c : MarkedConnection A univ X.curve}

/-- The automorphisms of a marked bundle which lift to determinant one off the tori. -/
private def automorphisms (c : MarkedConnection A univ X.curve) : Set (FrameZeroForm A) :=
  {τ | c.bundle.IsBundleIso c.bundle τ ∧
    c.spin.IsCompatible c.spin (T.toriᶜ ∩ (univ \ (X.link ∪ X.curve))) τ}

variable {T} {τ : FrameZeroForm A} (hτ : τ ∈ automorphisms T c)
include hτ

/-- These automorphisms keep invariant perturbations. -/
private theorem keeps_of_isInvariant {π : Perturbation A univ X.curve}
    (hπ : IsInvariantPerturbation (dualClasses T.tori) π) : Keeps π c.spin c.spin τ := by
  have h := hτ.2
  rw [inter_comm, ← sdiff_eq] at h
  exact fun B hB => (hπ ⟨c.bundle, B, hB, c.spin, c.isMarking⟩ ⟨c.bundle, carriedForm τ B,
    isConnection_carriedForm hτ.1 hB, c.spin, c.isMarking⟩ τ ((isTwistedIso_tori_iff T).2
      ⟨hτ.1, carries_carriedForm hτ.1, h⟩)).symm

/-- These automorphisms keep the terms on the ends. -/
private theorem term_mul (η : EndTerm A X.curve) (g : BifoldMetric A)
    {π : Perturbation A univ X.curve} (hπ : IsInvariantPerturbation (dualClasses T.tori) π)
    (hη : IsInvariantPerturbation (dualClasses T.tori) η.auxiliary) (s : ℝ) {C C' : FrameOneForm A}
    (hC : c.bundle.IsConnection C) (hC' : c.bundle.IsConnection C') (h : Carries τ C C') (i) (x)
    (hx : x ∈ A.domain i) (μ) :
    η.term g π c.spin s C' i x μ * τ i x = τ i x * η.term g π c.spin s C i x μ := by
  have h1 {π : Perturbation A univ X.curve}
      (hπ : IsInvariantPerturbation (dualClasses T.tori) π) :
      π.gradient g c.spin C' i x μ * τ i x = τ i x * π.gradient g c.spin C i x μ := by
    rw [(keeps_of_isInvariant hτ hπ).gradient_eq_of_carries hτ.1 hC hC' h, conjForm, mul_assoc,
      (hτ.1.2.1 i x hx).1, mul_one]
  simp only [EndTerm.term, Pi.add_apply, Pi.smul_apply, mul_add, add_mul, mul_smul_end3,
    smul_mul_end3, h1 hπ, h1 hη]

end Term

attribute [local instance] borel

variable {X X' : TwistedLink} [Nonempty X.Y] [Nonempty X'.Y] {T : TorusExcision X X'}
  {S : T.StandardCobordism} [LindelofSpace S.W] {a : TwistedFloerData X (dualClasses T.tori)}
  {b : TwistedFloerData X' (dualClasses T.symm.tori)}
  {E : CobordismData a b S.left S.right S.surface S.curve (dualClasses S.slices)}
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ S.curve}

local instance : BorelSpace S.W := ⟨rfl⟩

local instance : BorelSpace X.Y := ⟨rfl⟩

variable {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))} {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)}
  {Q : SliceTerm (a.bundleSlice E.convex_left α).quaternions}
  {Q' : SliceTerm (b.bundleSlice E.convex_right β).quaternions} {δ : ℝ}

variable {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex (sliceTerms Q Q') δ}

/-- The equation commutes with the automorphisms which are gauge transformations off the tori. -/
private theorem mem_commutingData (hQ : TwistedFloerData.IsTerm Q)
    (hQ' : TwistedFloerData.IsTerm Q') (hδ : 0 ≤ δ)
    {R : (Bifold E.atlas → FormSpace) → Bifold E.atlas → FormSpace}
    (hR : m.IsTermOf R (E.endTerm α β)) :
    (1, R) ∈ m.bundle.commutingData (m.ends.symmetries sliceGroups) := by
  let 𝔗 : ∀ e, Set (FrameZeroForm (E.slices α β e).atlas)
    | .inl _ => automorphisms T α
    | .inr _ => automorphisms T.symm β
  have h (e) : ((E.slices α β e).datum (sliceTerms Q Q' e)).IsSymmetryGroup (sliceGroups e) :=
    match e with
    | .inl _ => hQ.isSymmetryGroup
    | .inr _ => hQ'.isSymmetryGroup
  refine (hR.isSlicewise (𝔗 := 𝔗) hδ ?_ ?_ ?_ ?_).mem_commutingData
    (fun e => (h e).le_automorphisms) (fun e => (h e).innerAutomorphisms_le) 1
  · rintro (e | e) t C hC
    · exact isOneForm_add (GaugeAnalysis.isOneForm_smul _ (isOneForm_gradient _ _ _ hC))
        (GaugeAnalysis.isOneForm_smul _ (isOneForm_gradient _ _ _ hC))
    · exact isOneForm_add (GaugeAnalysis.isOneForm_smul _ (isOneForm_gradient _ _ _ hC))
        (GaugeAnalysis.isOneForm_smul _ (isOneForm_gradient _ _ _ hC))
  · rintro (e | e) σ hσ
    exacts [hσ.1, hσ.1]
  · rintro (e | e) u hu
    · have h1 := TwistedFloerData.turnGroup_compl_tori (E := T) (a := a) (hA := E.convex_left)
        (c := α)
      exact (TwistedFloerData.isSymmetryGroup_compl_tori α).mem_turnGroup_iff.1 (h1.ge hu)
    · have h1 := TwistedFloerData.turnGroup_compl_tori (E := T.symm) (a := b)
        (hA := E.convex_right) (c := β)
      exact (TwistedFloerData.isSymmetryGroup_compl_tori β).mem_turnGroup_iff.1 (h1.ge hu)
  · rintro (e | e) t σ hσ C C' hC hC' h
    · exact term_mul hσ E.leftTerm a.metric a.invariantPerturbation.2 E.isInvariant_left _ hC hC' h
    · exact term_mul hσ E.rightTerm b.metric b.invariantPerturbation.2 E.isInvariant_right _ hC
        hC' h

/-- Good data are regular over the orbifold. -/
private theorem IsEquation.isRegularTo {P : Family m.bundle Unit} (hP : IsEquation m P)
    (hg : E.IsGood 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hQ : TwistedFloerData.IsTerm Q)
    (hQ' : TwistedFloerData.IsTerm Q') {K : Set (Bifold E.atlas → FormSpace)}
    (hK : ∀ A ∈ K, ∃ x y, A ∈ m.ends.withLimits (sliceClasses x y)) :
    (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ K} 1 := by
  rintro ⟨⟨⟩, A⟩ ⟨hz, hx⟩ L hL hF hk
  obtain ⟨x, y, hx⟩ := hK A hx
  have hC := m.bundle.theory.isCondition_of_subsingleton fun (_ : Unit) _ => ()
  have hPg := P.isGaugeInvariant_problem hC
  obtain ⟨C, B, B', -, -, hAC, hi⟩ := hP.exists_isInstanton_ofCritical hδ hδ' hQ hQ' hz hx
  have h2 := (hP.isSolution_read hδ hδ' hi).1.isField
  have h3 := Problem.HasDimension.of_isGaugeEquivalent hPg hz.isField h2 hAC ⟨L, hL, hF, rfl⟩
  obtain ⟨L', hL', -, -⟩ := id h3
  let α₁ : {A // α.bundle.IsConnection A} := ⟨_, (ofCritical (a := a.webData) hQ B).1.isConnection⟩
  let β₁ : {A // β.bundle.IsConnection A} :=
    ⟨_, (ofCritical (a := b.webData) hQ' B').1.isConnection⟩
  have hα₁ : α₁.1 ∈ criticalForms a.metric a.perturbation α.spin :=
    (ofCritical (a := a.webData) hQ B).2
  have hβ₁ : β₁.1 ∈ criticalForms b.metric b.perturbation β.spin :=
    (ofCritical (a := b.webData) hQ' B').2
  have h4 := (hP.isRegular_iff hδ' hQ hQ' hα₁ hβ₁ hi hL').1
    (hg (α.withForm α₁) (β.withForm β₁) (c.withForm C) hα₁ hβ₁ hi L.toLinearMap.index hk
      ((hP.hasIndex_iff hδ' hQ hQ' hα₁ hβ₁ hi).2 h3))
  have h5 := hL'.isOntoOver hPg h2 hz.isField hAC.symm hL (V := ⊤) fun y =>
    (h4 y).elim fun z h => ⟨z.1, trivial, z.2, h⟩
  exact fun y => (h5 y).elim fun p ⟨_, J, h⟩ => ⟨(p, J), h⟩

/-- **The equation of a cobordism over its orbifold.** -/
theorem exists_isFamilyOf (hg : E.IsGood 1) (hδ : 0 < δ) (hδ' : δ < 1)
    (hQ : TwistedFloerData.IsTerm Q) (hQ' : TwistedFloerData.IsTerm Q') {ι κ : Type}
    (m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex (sliceTerms Q Q') δ)
    (D : BifoldSlice.Division a.field Q {y | (y : X.Y) ∉ T.tori} ι)
    (D' : BifoldSlice.Division b.field Q' {y | (y : X'.Y) ∉ T.symm.tori} κ) :
    ∃ w P o, IsFamilyOf m D D' w P o ∧ ∀ V, IsDivided m D D' V →
      (∃ R > 0, P.IsSlicedAfter V 0 R) ∧ P.IsRegularOver V (fun _ _ => ()) univ 0 ∧
        (1, P.term ()) ∈ m.bundle.commutingData
          (V.symmetries (Bordism.groups D.symmetry D'.symmetry)) := by
  have hN (e) : ((E.slices α β e).datum (sliceTerms Q Q' e)).term.IsRegular := match e with
    | .inl _ => D.isRegular
    | .inr _ => D'.isRegular
  obtain ⟨P, h, h3, -⟩ := exists_isEquation m hδ.le hδ' (Sum.rec (fun _ => hQ) fun _ => hQ')
  obtain ⟨w, hw⟩ := m.exists_isFormOf hasFields
  obtain ⟨o, ho, ho'⟩ := exists_isOrientedBy (r := fun _ => 0) (isAtEnds (D := D) (D' := D') hw) hN
    (fun j k hjk _ => by
      rcases j with j | j <;> rcases k with k | k
      · exact congrArg _ (Subsingleton.elim j k)
      · exact absurd hjk (by norm_num)
      · exact absurd hjk (by norm_num)
      · exact congrArg _ (Subsingleton.elim j k)) h.isCylindrical
  have hP : IsFamilyOf m D D' w P o := ⟨h, hw, ho, ho'⟩
  refine ⟨w, P, o, hP, fun V hV => ?_⟩
  have hε (e) : Bordism.endSign ι κ e = Sum.elim (fun _ => -1) (fun _ => 1)
      (Sum.map (fun _ => (0 : Fin 1)) (fun _ => (0 : Fin 1)) e) := by
    rcases e with e | e <;> rfl
  have h5 := areLocalParts (E := E) (D := D) (D' := D')
  have (e : ι ⊕ κ) : ConnectedSpace (Bordism.slice D.slice D'.slice e).Slice :=
    (Sum.elim D.slice D'.slice e).connectedSpace
  refine ⟨⟨1 - δ, sub_pos.2 hδ', h3.of_components h5.isClopenPart hε hV.map_eq le_rfl⟩,
    (h.isCylindrical.of_parts hε hV.map_eq h5).isRegularOver fun x =>
      h.isRegularTo hg hδ.le hδ'.le hQ hQ' fun A hA => ?_, ?_⟩
  · obtain ⟨B, B', -, -, hA⟩ := (hV.mem_withOrbits_iff
      (s := fun i => SliceDatum.orbit _ (x (.inl i))) (t := fun k => SliceDatum.orbit _
        (x (.inr k)))).1 ⟨x, Sum.rec (fun _ => rfl) fun _ => rfl, hA⟩
    exact ⟨_, _, hA⟩
  · rw [hV.symmetries_eq]
    exact mem_commutingData hQ hQ' hδ.le h.isTermOf

end FarTopology.Excision.CobordismData

end
