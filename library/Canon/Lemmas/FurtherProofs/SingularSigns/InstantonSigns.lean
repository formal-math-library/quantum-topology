/-
The signs of instantons over a cobordism of singular instanton homology.
-/
import Canon.Lemmas.FurtherProofs.Excision.CobordismSolutions
import Canon.Lemmas.FurtherProofs.Excision.Division
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ComplexSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SmallWeights
import Canon.Lemmas.FurtherProofs.SingularForms.Sphere
import Canon.Lemmas.FurtherProofs.SingularSigns.CobordismClock
import Canon.Lemmas.FurtherProofs.SingularSigns.ComplexEnds
import Canon.Lemmas.FurtherProofs.SingularSigns.DeformedOperators
import Canon.Lemmas.FurtherProofs.SingularSigns.PlacedSections

/-!
# Signs of instantons over a cobordism

The sign of an instanton of index zero over a cobordism with data of singular instanton homology
compares the framings of its limits along the deformation of its linearised operator to the complex
linear part.  It is the product of the signs of the framings and of the linearised operator over the
orbifold with its ends, for the signs which belong to the almost complex structure.

## Main result

* `FarTopology.Excision.CobordismData.isInstantonSign_withForm_iff`: **the sign.**
-/

open scoped Manifold ContDiff Topology
open Filter Set MeasureTheory InstantonWeb
open FarTopology.Excision.TwistedFloerData (IsFramed IsTerm)
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.InstantonKnot (BorderFunction ImaginaryForm corner isFredholm_corner)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

section Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {A : M → FormSpace}
  {B : ∀ k, {B // (N k).term.IsCritical B}}

/-- Connections which tend exponentially to a connection which is constant in time far out. -/
private theorem mem_near {A₁ : M → FormSpace} {R : ℝ} (hA₁ : F.IsConnection A₁)
    (h : ∀ k t y, R < ε k * t → A₁ ((W.endAt k).map (t, y)) = liftForm ((B k).1 y))
    (hd : A - A₁ ∈ W.decayingForms) : A ∈ W.near B := by
  obtain ⟨hw, r, hr, h1⟩ := hd
  obtain ⟨C, hC⟩ := h1 1
  obtain ⟨-, K, hK⟩ := exists_norm_le_of_exp hw.1 hr hC
  exact ⟨A₁, R, hA₁, ⟨(exists_isJet_of_exp hw.1 hr hC).1, K, hK⟩, h⟩

end Ends

end FurtherProofs.Orbifold

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} [Nonempty X.Y] [Nonempty X'.Y]
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ w₄} {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))}
  {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)} {S : ∀ e, SliceTerm (E.slices α β e).quaternions}
  {δ : ℝ} [MeasurableSpace W] [BorelSpace W] [LindelofSpace W]
  {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex S δ}

section Placed

variable {e : Fin 1 ⊕ Fin 1} {ξ : OrbifoldField (E.slices α β e).metric}
  {w : Set (E.slices α β e).Space} {π : InstantonWeb.Perturbation (E.slices α β e).atlas univ w}
  {L : SpinLift (E.slices α β e).bundle (univ \ ((E.slices α β e).singular ∪ w))}

variable (m) in
/-- The framing `f` of the critical connection `Y` has the sign `s` when it is placed on an end, for
all small weights. -/
private def HasEndSign (D : ((E.slices α β e).datum (S e)).NormalSigns)
    (Y : {B // (S e).IsCritical B})
    (f : Border (PairPaths (E.slices α β e).atlas) (PairPaths (E.slices α β e).atlas)) (s : ℤ) :
    Prop :=
  (∀ i, (fun u => f.Q u i) ∈ pointEvaluations (E.slices α β e).atlas) ∧
  ∃ (ε₀ : ℝ) (ς : ℝ → ((E.slices α β e).datum (S e)).EndLabel →
    ((E.slices α β e).datum (S e)).EndLabel →
      BorderFunction (E.slices α β e).quaternions.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 (E.slices α β e).frame.cylinder.volume)),
    SliceDatum.AreContinuedSigns D.signs ε₀ ς ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ {U : Submodule ℝ (FrameOneForm E.atlas)}
        {V : Submodule ℝ (FrameZeroForm E.atlas × FrameTwoForm E.atlas)}
        {Q : Set (FrameOneForm E.atlas → ℝ)} {R : Realisation U V Q m.bundle.imaginaryForms.jets
          (Lp (ImaginaryForm 4) 2 m.frame.volume)} (hR : IsWeighted m ε R),
        R.HasPlacedSign hR.formSize hR.valueSize atTop
          (fun r : Ioi (0 : ℝ) => (m.ends.pieces e r).swap)
          (((E.slices α β e).datum (S e)).line (D.unitForm.switch
            (((E.slices α β e).datum (S e)).term.limitTerm Y.2.1) - .const ℝ (ε • .id ℝ _)))
          (ς ε (.inl Y) (.inr Y)) (fun r j => E.placed α β c e (2 * r + 4 + δ) (f.ψ j))
          (fun r u => f.Q (E.readBack α β e (2 * r + 4 + δ) u)) f.M s

/-- **A framing** which is placed on an end has the same sign, for all small weights. -/
private theorem hasEndSign {O : Set (E.slices α β e).Slice} {ι : Type}
    (D : (E.slices α β e).Division ξ (S e) O ι) (hδ : δ = 1) {k : Fin 1 ⊕ Fin 1 → ℝ}
    (hτ : m.ends.IsClock (time left right) k)
    (hS : IsTermOf (E.slices α β e).metric (E.slices α β e).isOriented
      (E.slices α β e).convex_domain π L (E.slices α β e).isConnection (S e))
    {Y : {B // (S e).IsCritical B}}
    {f : Border (PairPaths (E.slices α β e).atlas) (PairPaths (E.slices α β e).atlas)}
    (hf : f.IsFraming ((BifoldSlice.slowOperators ξ hS).endOperator Y.1)
      (BifoldSlice.slowOperators ξ hS).space (BifoldSlice.slowOperators ξ hS).space
        (BifoldSlice.slowOperators ξ hS).forms) {s : ℤ}
    (hs : (BifoldSlice.slowOperators ξ hS).HasSign (Ultrafilter.of (𝓝[>] 0))
      ((BifoldSlice.unitForm ξ (S e)).switch
        (((E.slices α β e).datum (S e)).term.limitTerm Y.2.1))
      (fun ε => D.weightedSigns ε (.inl Y) (.inr Y)) f s) : HasEndSign m D.signs Y f s := by
  refine ⟨fun i => hf.2.1 i, D.weight, D.weightedSigns, D.areContinuedSigns, ?_⟩
  have h0 := D.areContinuedSigns.areEndSigns
  rw [D.unitForm_eq] at h0 ⊢
  refine ((SlowOperators.HasSign.eventually (Ultrafilter.of_le _) D.areContinuedSigns.pos h0 hf
    hs).and (SlowOperators.eventually_realises_endOperator (BifoldSlice.slowOperators ξ hS)
      Y)).mono fun ε h => ?_
  obtain ⟨⟨hε, h1⟩, h2⟩ := h
  intro U V Q R hR
  have h3 := h2 hε
  exact hR.hasPlacedSign hε hδ hτ hS h3 (fun i => hf.2.1 i) h1

end Placed

/-- The framing of a framed critical point over the orbifold. -/
private theorem isFraming_of_isFramed {a : TwistedFloerData X φ}
    {hA : ∀ i, Convex ℝ (a.atlas.domain i)} {c : MarkedConnection a.atlas univ X.curve}
    {S : SliceTerm (a.bundleSlice hA c).quaternions} {O : Set (a.bundleSlice hA c).Slice}
    {ι : Type} {D : (a.bundleSlice hA c).Division a.field S O ι} {hS : IsTerm S}
    {p : a.OrientedPoint} {B : {B // S.IsCritical B}} {s : ℤ} (h : IsFramed D hS p B s) :
    Border.IsFraming (U := PairPaths (a.bundleSlice hA c).atlas)
      (T := PairPaths (a.bundleSlice hA c).atlas) p.framing
      ((BifoldSlice.slowOperators a.field hS).endOperator B.1)
      (BifoldSlice.slowOperators a.field hS).space (BifoldSlice.slowOperators a.field hS).space
        (BifoldSlice.slowOperators a.field hS).forms := by
  have h1 := p.isFraming
  rw [h.1] at h1
  rw [BifoldSlice.endOperator_ofForm a.field hS B.2.1]
  exact h1

variable {P : Family m.bundle Unit} {B : {B // c.bundle.IsConnection B}}
  {O₁ : Set (a.bundleSlice E.convex_left α).Slice} {O₀ : Set (b.bundleSlice E.convex_right β).Slice}
  {ι₁ ι₀ : Type} {D₁ : (a.bundleSlice E.convex_left α).Division a.field (S (.inl 0)) O₁ ι₁}
  {D₀ : (b.bundleSlice E.convex_right β).Division b.field (S (.inr 0)) O₀ ι₀}
  {D : ∀ e, ((E.slices α β e).datum (S e)).NormalSigns} {w : m.bundle.TwoForm}
  {o : ∀ x, P.Signs (m.ends.withLimits x)}

/-- The framing of the incoming limit. -/
private theorem hasEndSign_left (hδ : δ = 1) {k : Fin 1 ⊕ Fin 1 → ℝ}
    (hτ : m.ends.IsClock (time left right) k) {hS₁ : IsTerm (S (.inl 0))} {p : a.OrientedPoint}
    {Y : {B // (S (.inl 0)).IsCritical B}} {s : ℤ} (hp : IsFramed D₁ hS₁ p Y s) :
    HasEndSign m (e := .inl 0) D₁.signs Y p.framing s :=
  hasEndSign (e := .inl 0) D₁ hδ hτ hS₁ (isFraming_of_isFramed hp) hp.2

/-- The framing of the outgoing limit. -/
private theorem hasEndSign_right (hδ : δ = 1) {k : Fin 1 ⊕ Fin 1 → ℝ}
    (hτ : m.ends.IsClock (time left right) k) {hS₀ : IsTerm (S (.inr 0))} {q : b.OrientedPoint}
    {Y : {B // (S (.inr 0)).IsCritical B}} {s : ℤ} (hq : IsFramed D₀ hS₀ q Y s) :
    HasEndSign m (e := .inr 0) D₀.signs Y q.framing s :=
  hasEndSign (e := .inr 0) D₀ hδ hτ hS₀ (isFraming_of_isFramed hq) hq.2

/-- The signs of an instanton whose limits have the given framings, for all small weights. -/
private theorem eventually_iff {α₁ : {A // α.bundle.IsConnection A}}
    {β₁ : {A // β.bundle.IsConnection A}} (hδ : δ = 1) (hτ : m.ends.IsClock (time left right)
      fun e => Sum.elim (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 1 => 1) e * (1 + δ))
    (hP : IsEquation m P) (hw : m.IsFormOf E.complexField sliceFields w)
    (hw' : m.ends.IsAtEnds (fun e => (D e).unitForm) w) (hS : ∀ e, (S e).IsRegular)
    (hc : ∀ e, (S e).IsCritical ((E.slices α β e).read (E.endForm α β α₁ β₁ e)))
    (hB : (E.bifoldEnds hα hβ).TendsTo B (E.endForm α β α₁ β₁) 1)
    {σ : (∀ e, SliceDatum.Label (D e).unitForm) → m.frame.Metric →
      BorderFunction m.bundle.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 m.frame.volume)}
    (hσ : m.ends.AreFormSigns D (fun _ => 0) w σ) {Y : ∀ e, {B // (S e).IsCritical B}}
    (hY : P.operator () (m.read (B - m.form)) ∈
      m.ends.operators fun e => (S e).limitTerm (Y e).2.1)
    {f : ∀ e, Border (PairPaths (E.slices α β e).atlas) (PairPaths (E.slices α β e).atlas)}
    {s : Fin 1 ⊕ Fin 1 → ℤ} (hf : ∀ e, HasEndSign m (D e) (Y e) (f e) (s e))
    {L : m.bundle.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 m.frame.volume × (Fin 0 → ℝ)}
    (hL : corner L = P.operator () (m.read (B - m.form))) (hL' : L.IsInvertible) (τ : ℤ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∃ g : Border (FrameOneForm E.atlas)
      (FrameZeroForm E.atlas × FrameTwoForm E.atlas),
      g.IsComplexFraming (E.deformed (α.withForm α₁) (β.withForm β₁) (c.withForm B) fun _ => 1)
          E.complexField.oneFormI E.complexField.valueI (E.variations c ε) (E.values c ε)
            (oneFormEvals E.atlas) ∧ ∀ᶠ T in atTop, SingularInstanton.TransportSign
        (fun r => E.deformed (α.withForm α₁) (β.withForm β₁) (c.withForm B)
          fun x => SingularInstanton.endTransition (time left right x + T * (1 - 2 * r)))
        (E.variations c ε) (E.values c ε) (oneFormEvals E.atlas)
        (carryBorder (E.placed α β c (.inl 0) T) (E.readBack α β (.inl 0) T) (f (.inl 0)))
        (g.append (carryBorder (E.placed α β c (.inr 0) T) (E.readBack α β (.inr 0) T)
          (f (.inr 0)))) τ) ↔ τ = σ (fun e => .inl (Y e)) 1 L * (s (.inl 0) * s (.inr 0)) := by
  subst hδ
  choose hfQ ε₀ ς hς h1 using hf
  have h2 := hσ.eventually_transportSign_iff (U := FrameOneForm E.atlas)
    (Y := FrameZeroForm E.atlas × FrameTwoForm E.atlas) hS hw' hς hY hL hL' (hτ := hτ)
  have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc 0 1 ∧ ∀ e, ε ∈ Ioc 0 (ε₀ e) :=
    (eventually_mem_set.2 (Ioc_mem_nhdsGT one_pos)).and
      (eventually_all.2 fun e => Ioc_mem_nhdsGT (hς e).pos)
  refine ((eventually_all.2 h1).and (h2.and h3)).mono fun ε h => ?_
  obtain ⟨h4, h5, h6, h7⟩ := h
  obtain ⟨U, V, Q, R, hR⟩ := exists_isWeighted (m := m) (areEnds_bifoldEnds hα hβ) zero_le_one
    hτ.contMDiff ε
  have h8 := hR.isDeformation (Ioc_subset_Icc_self h6) rfl hP hS hc hB hτ hw
  have h9 := h5 h8 (m := fun e => (f e).m) (n := fun e => (f e).n)
    (ψ := fun e t j => E.placed α β c e t ((f e).ψ j))
    (q := fun e t u => (f e).Q (E.readBack α β e t u)) (M₀ := fun e => (f e).M) (s := s)
    (fun e t i => comp_readBack_mem (hfQ e i) t)
  have h10 (e : Fin 1 ⊕ Fin 1) (r : ℝ) : 2 * r + 3 + Sum.elim (fun _ => (-1 : ℝ)) (fun _ => 1) e *
      (Sum.elim (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 1 => 1) e * (1 + 1)) = 2 * r + 4 + 1 := by
    rcases e with e | e <;> simp <;> ring
  simp only [h10] at h9
  have h11 := @h9 fun e => h4 e hR
  have h12 := QuaternionBundle.Ends.withWeight_mem (hw'.complexPart_mem hY)
    (hτ.isExponent.const_mul ε) (a := fun _ => ε) (c := fun e => ε * _) (R := 0)
    fun k p hp => by rw [hτ.apply_map k p hp, mul_add]
  obtain ⟨_, _, S', hS', hi⟩ := (m.ends.isOperatorClass_operators fun e =>
    (hς e).areEndSigns.isInvertible (h7 e) (.inr (Y e))).exists_corner_eq h12
  have h13 := hS' ▸ isFredholm_corner hi
  have h14 := w.complexPart_comp_jetStructure
    (m.bundle.withWeight (hτ.isExponent.const_mul ε) (P.operator () (m.read (B - m.form))))
  rw [w.complexPart_withWeight] at h14
  refine hR.exists_isComplexFraming_and_iff hw h8.realises_right h14 h13 fun f hf hfQ hfm => ?_
  rw [← hR.coe_left, ← hR.coe_right]
  exact h11 hf hfQ hfm τ

/-- **The sign of an instanton** which is regular and has index zero is the product of the signs of
the framings of its limits and of its linearised operator over the orbifold. -/
theorem isInstantonSign_withForm_iff (hδ : δ = 1) (hP : IsEquation m P)
    (hw : m.IsFormOf E.complexField sliceFields w)
    (ho : m.ends.IsOrientedBy D (fun _ => 0) w o) (hD₁ : D (.inl 0) = D₁.signs)
    (hD₀ : D (.inr 0) = D₀.signs) (hS : ∀ e, (S e).IsRegular) {hS₁ : IsTerm (S (.inl 0))}
    {hS₀ : IsTerm (S (.inr 0))} {p : a.OrientedPoint} {q : b.OrientedPoint}
    {Y : ∀ e, {B // (S e).IsCritical B}} {s₁ s₀ : ℤ} (hp : IsFramed D₁ hS₁ p (Y (.inl 0)) s₁)
    (hq : IsFramed D₀ hS₀ q (Y (.inr 0)) s₀)
    (hB : E.IsInstanton p.connection q.connection (c.withForm B))
    (hr : (P.problem fun _ _ => ()).IsRegular ((), m.read (B - m.form))) {τ : ℤ} :
    E.IsInstantonSign (c.withForm B) p q τ ↔
      τ = s₁ * (o fun e => ⟦Y e⟧).sgn ((), m.read (B - m.form))
        ((P.problem fun _ _ => ()).linearization ((), m.read (B - m.form))) * s₀ := by
  subst hδ
  have hτ := isClock_time m le_rfl
  have hf₁ := hasEndSign_left rfl hτ hp
  have hf₀ := hasEndSign_right rfl hτ hq
  rw [← hD₁] at hf₁
  rw [← hD₀] at hf₀
  obtain ⟨p, f₁, hp₁⟩ := p
  obtain ⟨q, f₀, hq₀⟩ := q
  obtain ⟨rfl, -⟩ := hp
  obtain ⟨rfl, -⟩ := hq
  -- the limits of the instanton
  let α₁ : {A // α.bundle.IsConnection A} :=
    ⟨_, (ofCritical (a := a.webData) hS₁ (Y (.inl 0))).1.isConnection⟩
  let β₁ : {A // β.bundle.IsConnection A} :=
    ⟨_, (ofCritical (a := b.webData) hS₀ (Y (.inr 0))).1.isConnection⟩
  have hT := ((E.isInstanton_withForm_iff hα hβ B α₁ β₁).1 hB).2
  have hγ : ∀ e, (E.slices α β e).bundle.IsConnection (E.endForm α β α₁ β₁ e) ∧
      (E.slices α β e).read (E.endForm α β α₁ β₁ e) = (Y e).1 := by
    rintro (i | i) <;> obtain rfl := Subsingleton.elim i 0
    · exact ⟨α₁.2, BifoldSlice.read_form_add_ofForm (Y (.inl 0)).2.1⟩
    · exact ⟨β₁.2, BifoldSlice.read_form_add_ofForm (Y (.inr 0)).2.1⟩
  have hc (e) : (S e).IsCritical ((E.slices α β e).read (E.endForm α β α₁ β₁ e)) :=
    (hγ e).2.symm ▸ (Y e).2
  obtain ⟨-, R, A₁, hA, hb, -, -, -, hA₁, hA₁', hd, -⟩ := m.exists_operator_eq hP.metric_eq
    hP.isCylindrical B.2 (fun e => (hγ e).1) hc one_pos hT
  have hB' : m.read (B - m.form) ∈ m.ends.near Y :=
    mem_near hA₁ (fun e t y ht => (hA₁' e t y ht).trans
      (congrArg (fun b => liftForm (b y)) (hγ e).2)) hd
  obtain ⟨σ, hσ, L, hL, hL', h1⟩ := ho.exists_sgn_eq hP.metric_eq ⟨hA, hb⟩ hB' hr
  have h2 := hP.isCylindrical.operator_mem_labelClass (v := fun k => (D k).unitForm) (l := ())
    ⟨hA, hb⟩ hB'
  have hm : hP.isCylindrical.metricAt () = 1 := (MetricFrame.Metric.mk.injEq ..).mpr hP.metric_eq
  rw [hm, QuaternionBundle.Ends.labelClass_one] at h2
  -- the two-form at the ends
  have hv : ∀ e, (D e).unitForm = BifoldSlice.unitForm (sliceFields e) (S e) := by
    rintro (i | i) <;> obtain rfl := Subsingleton.elim i 0
    · exact hD₁ ▸ D₁.unitForm_eq
    · exact hD₀ ▸ D₀.unitForm_eq
  let f : ∀ e, Border (PairPaths (E.slices α β e).atlas) (PairPaths (E.slices α β e).atlas)
    | .inl _ => f₁
    | .inr _ => f₀
  have h3 : ∀ e, HasEndSign m (D e) (Y e) (f e)
      (Sum.elim (fun _ : Fin 1 => s₁) (fun _ : Fin 1 => s₀) e) := by
    rintro (i | i) <;> obtain rfl := Subsingleton.elim i 0
    exacts [hf₁, hf₀]
  rw [h1, mul_right_comm, mul_comm]
  exact (eventually_congr (eventually_iff rfl hτ hP hw (funext hv ▸ hw.isAtEnds) hS hc hT hσ h2 h3
    hL hL' τ)).trans eventually_const

end FarTopology.Excision.CobordismData

end
