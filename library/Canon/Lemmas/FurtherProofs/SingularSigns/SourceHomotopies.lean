/-
The orientations of connections over a cobordism of singular instanton homology by two homotopies.
-/
import Canon.Lemmas.TopologicalTheories.Excision.DolbeaultEnd
import Canon.Lemmas.FurtherProofs.Excision.CobordismSolutions
import Canon.Lemmas.FurtherProofs.Excision.Division
import Canon.Lemmas.FurtherProofs.Excision.MatchingSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.EndLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowFramings
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.UnperturbedLimits
import Canon.Lemmas.FurtherProofs.SingularSigns.StandardOperators
import Canon.Lemmas.FurtherProofs.SingularSigns.StandardSigns

/-!
# Two homotopies give one orientation

A homotopy to a complex linear operator orients the linearised operator of a connection over a
cobordism.  The complex linear part of the linearised operator and `∂̄ + ∂̄*` give the same
orientation, if the framings of the limits stand for the same orientations.

## Main result

* `FarTopology.Excision.CobordismData.eventually_transportSign_iff_dolbeault`: the two homotopies
  give the same sign.
-/

open scoped Manifold ContDiff Topology Quaternion
open Filter Set MeasureTheory InstantonWeb
open FarTopology.Excision.TwistedFloerData (IsFramed IsTerm)
open FloerAnalysis.Orientation (Realisation)
open FurtherProofs.InstantonKnot (BorderFunction ImaginaryForm)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.Orbifold.QuaternionBundle (Ends)
open FurtherProofs.PropertyP (FormSpace)
open SingularInstanton (Border endTransition)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε}

/-- The limits of the linearised equation, of its complex linear part and of `∂̄ + ∂̄*`. -/
private theorem mem_operators {P : Family F Unit} (hP : P.IsCylindrical W)
    (hP' : P.metric () = 1) {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : ∀ k, (N k).bundle.IsConnection (B k)) {A A₁ : M → FormSpace} (hA : F.IsConnection A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hA₁ : F.IsConnection A₁) {R : ℝ}
    (h : ∀ k t y, R < ε k * t → A₁ ((W.endAt k).map (t, y)) = liftForm (B k y))
    (hd : A - A₁ ∈ W.decayingForms) {v : ∀ k, (N k).UnitForm} {w : F.TwoForm}
    (hw : W.IsAtEnds v w) : ∀ s : Fin 3, ![P.operator () A, w.complexPart (P.operator () A),
      w.dolbeaultPart (((0 : Perturbation F).family Unit).operator () A)] s ∈ W.operators fun k =>
        ![(N k).term.limitTerm (hB k), (v k).complexPart ((N k).term.limitTerm (hB k)),
          (v k).dolbeaultPart ((0 : SliceTerm (N k).bundle).limitTerm (hB k))] s := by
  have h1 : P.operator () A ∈ W.operators fun k => (N k).term.limitTerm (hB k) := by
    obtain ⟨hd, r, hr, h1⟩ := hd
    obtain ⟨C, hC⟩ := h1 1
    obtain ⟨-, K, hK⟩ := exists_norm_le_of_exp hd.1 hr hC
    exact W.operator_mem_operators hP hP' hB ⟨hA, hb⟩ hA₁
      ⟨(exists_isJet_of_exp hd.1 hr hC).1, K, hK⟩ h
  have h2 := Ends.operator_zero_mem_operators hB hA₁ h hA hb hd
  exact fun | 0 => h1 | 1 => hw.complexPart_mem h1 | 2 => hw.dolbeaultPart_mem h2

end FurtherProofs.Orbifold

namespace FarTopology.Excision.CobordismData

/-- The limits of the linearised operator, its complex linear part and `∂̄ + ∂̄*` at an end. -/
private def endLimits {N : BifoldSlice} (ξ : OrbifoldField N.metric) {S : SliceTerm N.quaternions}
    (Y : {B // S.IsCritical B}) (s : Fin 3) : (N.datum S).ZeroTerm :=
  ![S.limitTerm Y.2.1, (BifoldSlice.unitForm ξ S).complexPart (S.limitTerm Y.2.1),
    (BifoldSlice.unitForm ξ S).dolbeaultPart
      ((0 : SliceTerm N.quaternions).limitTerm Y.2.1)] s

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

section Ends

variable {e : Fin 1 ⊕ Fin 1}

/-- The term which changes from the limit of the linearised operator to the limit `s`. -/
private def IsSwitch (Y : {B // (S e).IsCritical B}) (s : Fin 3)
    (b : BoundedContinuousFunction ℝ ((E.slices α β e).datum (S e)).ZeroTerm) : Prop :=
  ∀ t, b t = (1 - endTransition t) • endLimits (N := E.slices α β e) (sliceFields e) Y 0 +
    endTransition t • endLimits (N := E.slices α β e) (sliceFields e) Y s

/-- The framing `f`, placed on an end, has the sign `z`. -/
private def HasEndSign {ε : ℝ} {U : Submodule ℝ (FrameOneForm E.atlas)}
    {V : Submodule ℝ (FrameZeroForm E.atlas × FrameTwoForm E.atlas)}
    {Q : Set (FrameOneForm E.atlas → ℝ)} {R : Realisation U V Q m.bundle.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 m.frame.volume)} (hR : IsWeighted m ε R)
    (b : BoundedContinuousFunction ℝ ((E.slices α β e).datum (S e)).ZeroTerm)
    (σ : BorderFunction (E.slices α β e).quaternions.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 (E.slices α β e).frame.cylinder.volume))
    (f : Border (PairPaths (E.slices α β e).atlas) (PairPaths (E.slices α β e).atlas)) (z : ℤ) :
    Prop :=
  R.HasPlacedSign hR.formSize hR.valueSize atTop (fun r : Ioi (0 : ℝ) => (m.ends.pieces e r).swap)
    (((E.slices α β e).datum (S e)).line (b - .const ℝ (ε • .id ℝ _))) σ
    (fun r j => E.placed α β c e (2 * r + 4 + δ) (f.ψ j))
    (fun r u => f.Q (E.readBack α β e (2 * r + 4 + δ) u)) f.M z

variable (m) in
/-- The framings `f` and `f'` of operators from the linearised one to its complex linear part and to
`∂̄ + ∂̄*` have the same sign for coherent signs when they are placed on an end. -/
private def HaveSameSigns (Y : {B // (S e).IsCritical B})
    (f f' : Border (PairPaths (E.slices α β e).atlas) (PairPaths (E.slices α β e).atlas)) : Prop :=
  (∀ i, (fun u => f.Q u i) ∈ pointEvaluations (E.slices α β e).atlas) ∧
  (∀ i, (fun u => f'.Q u i) ∈ pointEvaluations (E.slices α β e).atlas) ∧
  ∃ b b', IsSwitch Y 1 b ∧ IsSwitch Y 2 b' ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ {U : Submodule ℝ (FrameOneForm E.atlas)}
      {V : Submodule ℝ (FrameZeroForm E.atlas × FrameTwoForm E.atlas)}
      {Q : Set (FrameOneForm E.atlas → ℝ)} {R : Realisation U V Q m.bundle.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 m.frame.volume)} (hR : IsWeighted m ε R) {σ},
      SliceDatum.AreCoherentSigns (BifoldSlice.unitForm (sliceFields e) (S e))
        (fun s => endLimits (N := E.slices α β e) (sliceFields e) Y s - ε • .id ℝ _) {1, 2} σ →
          ∃ z : ℤ, HasEndSign hR b (σ 0 1) f z ∧ HasEndSign hR b' (σ 0 2) f' z

variable {k : Fin 1 ⊕ Fin 1 → ℝ} {ν : Set (E.slices α β e).Space}
  {π : InstantonWeb.Perturbation (E.slices α β e).atlas univ ν}
  {L : SpinLift (E.slices α β e).bundle (univ \ ((E.slices α β e).singular ∪ ν))}

/-- Framings which have the same sign over the cylinder have it on the end. -/
private theorem haveSameSigns (hδ : δ = 1) (hτ : m.ends.IsClock (time left right) k)
    (hS : IsTermOf (E.slices α β e).metric (E.slices α β e).isOriented
      (E.slices α β e).convex_domain π L (E.slices α β e).isConnection (S e))
    {Y : {B // (S e).IsCritical B}}
    {f f' : Border (PairPaths (E.slices α β e).atlas) (PairPaths (E.slices α β e).atlas)}
    (hf : ∀ i, (fun u => f.Q u i) ∈ pointEvaluations (E.slices α β e).atlas)
    (hf' : ∀ i, (fun u => f'.Q u i) ∈ pointEvaluations (E.slices α β e).atlas)
    {D : PairPaths (E.slices α β e).atlas → PairPaths (E.slices α β e).atlas}
    {b : BoundedContinuousFunction ℝ ((E.slices α β e).datum (S e)).ZeroTerm} (hb : IsSwitch Y 2 b)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ hε : 0 < ε,
      ((BifoldSlice.slowOperators (sliceFields e) hS).fasterSpaces hε).Realises D
        (((E.slices α β e).datum (S e)).pairLine (b - .const ℝ (ε • .id ℝ _))) ∧
      ∀ {σ}, SliceDatum.AreCoherentSigns (BifoldSlice.unitForm (sliceFields e) (S e))
        (fun s => endLimits (N := E.slices α β e) (sliceFields e) Y s - ε • .id ℝ _) {1, 2} σ →
        ∃ z : ℤ,
          ((BifoldSlice.slowOperators (sliceFields e) hS).fasterSpaces hε).HasSign
            (((E.slices α β e).datum (S e)).pairLine
              ((BifoldSlice.unitForm (sliceFields e) (S e)).switch ((S e).limitTerm Y.2.1) -
                .const ℝ (ε • .id ℝ _)))
            ((σ 0 1).carried (E.slices α β e).quaternions.toPairJets (toPairs _)) f z ∧
          ((BifoldSlice.slowOperators (sliceFields e) hS).fasterSpaces hε).HasSign
            (((E.slices α β e).datum (S e)).pairLine (b - .const ℝ (ε • .id ℝ _)))
            ((σ 0 2).carried (E.slices α β e).quaternions.toPairJets (toPairs _)) f' z) :
    HaveSameSigns m Y f f' := by
  refine ⟨hf, hf', (BifoldSlice.unitForm (sliceFields e) (S e)).switch ((S e).limitTerm Y.2.1), b,
    fun t => rfl, hb, ?_⟩
  filter_upwards [h, SlowOperators.eventually_realises_endOperator
    (BifoldSlice.slowOperators (sliceFields e) hS) Y, self_mem_nhdsWithin] with ε h1 h2 hε
  intro U V Q R hR σ hσ
  obtain ⟨h3, h4⟩ := h1 hε
  exact (h4 hσ).imp fun z hz => ⟨hR.hasPlacedSign hε hδ hτ hS (h2 hε) hf hz.1,
    hR.hasPlacedSign hε hδ hτ hS h3 hf' hz.2⟩

end Ends

variable {P : Family m.bundle Unit} {α₁ : {A // α.bundle.IsConnection A}}
  {β₁ : {A // β.bundle.IsConnection A}} {B : {B // c.bundle.IsConnection B}} {w : m.bundle.TwoForm}

variable (c) in
/-- The operators `A` carry the framings `g` and `f` to a complex framing of `A₁` and `f` with the
sign `τ`. -/
private def Carries (ε : ℝ)
    (A : ℝ → FrameOneForm E.atlas → FrameZeroForm E.atlas × FrameTwoForm E.atlas)
    (A₁ : FrameOneForm E.atlas → FrameZeroForm E.atlas × FrameTwoForm E.atlas)
    (g : Border (FrameOneForm E.atlas) (FrameZeroForm E.atlas × FrameTwoForm E.atlas))
    (f : ∀ e, Border (PairPaths (E.slices α β e).atlas) (PairPaths (E.slices α β e).atlas))
    (τ : ℤ) : Prop :=
  ∃ h : Border (FrameOneForm E.atlas) (FrameZeroForm E.atlas × FrameTwoForm E.atlas),
    h.IsComplexFraming A₁ E.complexField.oneFormI E.complexField.valueI (E.variations c ε)
      (E.values c ε) (oneFormEvals E.atlas) ∧ ∀ᶠ T in atTop, SingularInstanton.TransportSign
        (fun r => A (T * (1 - 2 * r))) (E.variations c ε) (E.values c ε) (oneFormEvals E.atlas)
        (g.append (carryBorder (E.placed α β c (.inl 0) T) (E.readBack α β (.inl 0) T)
          (f (.inl 0))))
        (h.append (carryBorder (E.placed α β c (.inr 0) T) (E.readBack α β (.inr 0) T)
          (f (.inr 0)))) τ

/-- **Two homotopies** from the linearised operator give the same sign. -/
private theorem eventually_forall_carries_iff (hδ : δ = 1)
    (hτ : m.ends.IsClock (time left right)
      fun e => Sum.elim (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 1 => 1) e * (1 + δ))
    (hP : IsEquation m P) (hw : m.IsFormOf E.complexField sliceFields w)
    (hS : ∀ e, (S e).IsRegular) {Y : ∀ e, {B // (S e).IsCritical B}}
    (hY : ∀ e, (E.slices α β e).read (E.endForm α β α₁ β₁ e) = (Y e).1)
    (hB : (E.bifoldEnds hα hβ).TendsTo B (E.endForm α β α₁ β₁) 1)
    {f f' : ∀ e, Border (PairPaths (E.slices α β e).atlas) (PairPaths (E.slices α β e).atlas)}
    (hf : ∀ e, HaveSameSigns m (Y e) (f e) (f' e)) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ g : Border (FrameOneForm E.atlas) (FrameZeroForm E.atlas × FrameTwoForm E.atlas),
      g.IsFraming (fun u => deformed.doubled
        (E.linearised (α.withForm α₁) (β.withForm β₁) (c.withForm B) u)) (E.variations c ε)
          (E.values c ε) (oneFormEvals E.atlas) → ∃ s : ℤ, IsUnit s ∧ ∀ τ : ℤ,
      (Carries c ε (fun r => E.deformed (α.withForm α₁) (β.withForm β₁) (c.withForm B)
          fun x => endTransition (time left right x + r))
        (E.deformed (α.withForm α₁) (β.withForm β₁) (c.withForm B) fun _ => 1) g f τ ↔ τ = s) ∧
      (Carries c ε (fun r => E.standardHomotopy (α.withForm α₁) (β.withForm β₁) (c.withForm B)
          fun x => endTransition (time left right x + r)) (E.dolbeault (c.withForm B)) g
            f' τ ↔ τ = s) := by
  have hc (e) : (S e).IsCritical ((E.slices α β e).read (E.endForm α β α₁ β₁ e)) :=
    (hY e).symm ▸ (Y e).2
  obtain ⟨-, ρ, A₁, hA, hA', -, -, -, hA₁, hA₁B, hd, -⟩ := m.exists_operator_eq hP.metric_eq
    hP.isCylindrical B.2 (α := E.endForm α β α₁ β₁) (fun | .inl _ => α₁.2 | .inr _ => β₁.2) hc
    one_pos hB
  have hA₁Y : ∀ e t y, ρ < (Sum.elim (fun _ => -1) fun _ => 1 : Fin 1 ⊕ Fin 1 → ℝ) e * t →
      A₁ ((m.ends.endAt e).map (t, y)) = liftForm ((Y e).1 y) := fun e t y ht =>
    (hA₁B e t y ht).trans (congrArg (fun b => liftForm (b y)) (hY e))
  have hK := mem_operators hP.isCylindrical hP.metric_eq (fun e => (Y e).2.1) hA hA' hA₁ hA₁Y hd
    hw.isAtEnds
  choose hfQ hfQ' b b' hb hb' h1 using hf
  have h2 (e) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ σ, SliceDatum.AreCoherentSigns
      (BifoldSlice.unitForm (sliceFields e) (S e))
        (fun s => endLimits (N := E.slices α β e) (sliceFields e) (Y e) s - ε • .id ℝ _)
        {1, 2} σ :=
    (BifoldSlice.unitForm (sliceFields e) (S e)).eventually_exists_areCoherentSigns
      ((S e).limitTerm (Y e).2.1) ((0 : SliceTerm (E.slices α β e).quaternions).limitTerm (Y e).2.1)
  refine ((eventually_all.2 h1).and ((eventually_all.2 h2).and
    (eventually_mem_set.2 (Ioc_mem_nhdsGT one_pos)))).mono fun ε h g hg => ?_
  obtain ⟨h3, h4, h5⟩ := h
  choose σ hσ using h4
  obtain ⟨U, V, Q, R, hR⟩ := exists_isWeighted (m := m) (areEnds_bifoldEnds hα hβ)
    (hδ ▸ zero_le_one) hτ.contMDiff ε
  choose z hz using fun e => h3 e hR (hσ e)
  have h6 := Ioc_subset_Icc_self h5
  obtain ⟨s, hs⟩ := hR.exists_forall_transportSign_iff hδ hτ hw hσ hK (x := 0)
    (hR.realises_linearised h6 hδ hP hS hc hB hτ) hg
  have h7 := hs 1 (.inl rfl) hfQ hb fun e => (hz e).1
  have h8 := hs 2 (.inr rfl) hfQ' hb' fun e => (hz e).2
  exact ⟨_, h7.1, fun τ => ⟨h7.2 (w.complexPart_comp_jetStructure _)
    (hR.isDeformation h6 hδ hP hS hc hB hτ hw) τ, h8.2 (w.dolbeaultPart_comp_jetStructure _)
      (hR.isDeformation_standardHomotopy h6 hδ hP hS hc hB hτ hw) τ⟩⟩

/-- Framings which stand for the same orientation have the same coherent sign over the cylinder. -/
private theorem eventually_exists_hasSign {hA : ∀ i, Convex ℝ (a.atlas.domain i)}
    {c : MarkedConnection a.atlas univ X.curve} {S : SliceTerm (a.bundleSlice hA c).quaternions}
    (hS : S.IsRegular) {hS' : IsTerm S} {Y : {B // S.IsCritical B}} {p : a.OrientedPoint}
    (hp : p.point = ofCritical (a := a.webData) hS' Y)
    {f : Border (PairPaths a.atlas) (PairPaths a.atlas)} (hf : a.Matches f p)
    {b : BoundedContinuousFunction ℝ ((a.bundleSlice hA c).datum S).ZeroTerm}
    (hb : ∀ t, b t = (1 - endTransition t) • endLimits a.field Y 0 +
      endTransition t • endLimits a.field Y 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ hε : 0 < ε,
      ((BifoldSlice.slowOperators a.field hS').fasterSpaces hε).Realises
        (dolbeaultEndOperator a.field a.perturbation p.connection.spin p.connection.form)
        (((a.bundleSlice hA c).datum S).pairLine (b - .const ℝ (ε • .id ℝ _))) ∧
      ∀ {σ}, SliceDatum.AreCoherentSigns (BifoldSlice.unitForm a.field S)
        (fun s => endLimits a.field Y s - ε • .id ℝ _) {1, 2} σ → ∃ z : ℤ,
          ((BifoldSlice.slowOperators a.field hS').fasterSpaces hε).HasSign
            (((a.bundleSlice hA c).datum S).pairLine
              ((BifoldSlice.unitForm a.field S).switch (S.limitTerm Y.2.1) -
                .const ℝ (ε • .id ℝ _)))
            ((σ 0 1).carried (a.bundleSlice hA c).quaternions.toPairJets (toPairs _)) p.framing z ∧
          ((BifoldSlice.slowOperators a.field hS').fasterSpaces hε).HasSign
            (((a.bundleSlice hA c).datum S).pairLine (b - .const ℝ (ε • .id ℝ _)))
            ((σ 0 2).carried (a.bundleSlice hA c).quaternions.toPairJets (toPairs _)) f z := by
  have h0 := SliceTerm.limitTerm_zero Y.2.1
  exact ((TwistedFloerData.eventually_realises_dolbeaultEndOperator hS' hp h0 hb).and
    (TwistedFloerData.Matches.eventually_exists_hasWeightedSign hS' hp h0 hb hf hS)).mono
      fun ε h hε => ⟨h.1 hε, fun hσ => h.2 hε hσ (.inl rfl) (.inr rfl) rfl rfl rfl⟩

private theorem exists_switch {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (x y : A) :
    ∃ b : BoundedContinuousFunction ℝ A,
      ∀ t, b t = (1 - endTransition t) • x + endTransition t • y := by
  refine ⟨.ofNormedAddCommGroup (fun t => (1 - Real.smoothTransition (-t)) • x +
    Real.smoothTransition (-t) • y) (by fun_prop) (‖x‖ + ‖y‖) fun t => ?_, fun t => rfl⟩
  have h0 := Real.smoothTransition.nonneg (-t)
  have h1 := Real.smoothTransition.le_one (-t)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  · rw [norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1

/-- Framings of the incoming limit which stand for the same orientation. -/
private theorem haveSameSigns_left (hδ : δ = 1) {k : Fin 1 ⊕ Fin 1 → ℝ}
    (hτ : m.ends.IsClock (time left right) k) (hS : (S (.inl 0)).IsRegular)
    {hS₁ : IsTerm (S (.inl 0))} {p : a.OrientedPoint}
    {Y : {B // (S (.inl 0)).IsCritical B}} (hp : p.point = ofCritical (a := a.webData) hS₁ Y)
    {f : Border (PairPaths a.atlas) (PairPaths a.atlas)} (hf : a.Matches f p) :
    HaveSameSigns m (e := .inl 0) Y p.framing f := by
  obtain ⟨b', hb'⟩ := exists_switch (endLimits (N := E.slices α β (.inl 0))
    (sliceFields (.inl 0)) Y 0) (endLimits (N := E.slices α β (.inl 0)) (sliceFields (.inl 0)) Y 2)
  exact haveSameSigns (e := .inl 0) hδ hτ hS₁ p.isFraming.2.1 hf.1.2.1 hb'
    (eventually_exists_hasSign hS hp hf hb')

/-- Framings of the outgoing limit which stand for the same orientation. -/
private theorem haveSameSigns_right (hδ : δ = 1) {k : Fin 1 ⊕ Fin 1 → ℝ}
    (hτ : m.ends.IsClock (time left right) k) (hS : (S (.inr 0)).IsRegular)
    {hS₀ : IsTerm (S (.inr 0))} {q : b.OrientedPoint}
    {Y : {B // (S (.inr 0)).IsCritical B}} (hq : q.point = ofCritical (a := b.webData) hS₀ Y)
    {f : Border (PairPaths b.atlas) (PairPaths b.atlas)} (hf : b.Matches f q) :
    HaveSameSigns m (e := .inr 0) Y q.framing f := by
  obtain ⟨b', hb'⟩ := exists_switch (endLimits (N := E.slices α β (.inr 0))
    (sliceFields (.inr 0)) Y 0) (endLimits (N := E.slices α β (.inr 0)) (sliceFields (.inr 0)) Y 2)
  exact haveSameSigns (e := .inr 0) hδ hτ hS₀ q.isFraming.2.1 hf.1.2.1 hb'
    (eventually_exists_hasSign hS hq hf hb')

/-- **The orientation of the source.**  Let `f₁` and `f₀` be framings of the operators with the end
`∂̄ + ∂̄*` that stand for the orientations of the limits.  Then the homotopy from the linearised
operator to `∂̄ + ∂̄*` gives each framing `g` of the linearised operator exactly one sign.  This
is a unit, and the homotopy to the complex linear part of the linearised operator gives it too. -/
theorem eventually_transportSign_iff_dolbeault (hδ : δ = 1)
    (hτ : m.ends.IsClock (time left right)
      fun e => Sum.elim (fun _ : Fin 1 => (-1 : ℝ)) (fun _ : Fin 1 => 1) e * (1 + δ))
    (hP : IsEquation m P) (hw : m.IsFormOf E.complexField sliceFields w)
    (hS : ∀ e, (S e).IsRegular) {hS₁ : IsTerm (S (.inl 0))} {hS₀ : IsTerm (S (.inr 0))}
    {p : a.OrientedPoint} {q : b.OrientedPoint} {Y : ∀ e, {B // (S e).IsCritical B}}
    (hp : p.point = ofCritical (a := a.webData) hS₁ (Y (.inl 0)))
    (hq : q.point = ofCritical (a := b.webData) hS₀ (Y (.inr 0)))
    {f₁ : Border (PairPaths a.atlas) (PairPaths a.atlas)} (hf₁ : a.Matches f₁ p)
    {f₀ : Border (PairPaths b.atlas) (PairPaths b.atlas)} (hf₀ : b.Matches f₀ q)
    (hB : Supplements.IsBetween E.leftEnd E.rightEnd p.connection q.connection (c.withForm B)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ g : Border (FrameOneForm E.atlas)
        (FrameZeroForm E.atlas × FrameTwoForm E.atlas),
      g.IsFraming (fun u => deformed.doubled
        (E.linearised p.connection q.connection (c.withForm B) u)) (E.variations (c.withForm B) ε)
          (E.values (c.withForm B) ε) (oneFormEvals E.atlas) → ∃ s : ℤ, IsUnit s ∧ ∀ τ : ℤ,
      ((∃ f : Border (FrameOneForm E.atlas) (FrameZeroForm E.atlas × FrameTwoForm E.atlas),
        f.IsComplexFraming (E.deformed p.connection q.connection (c.withForm B) fun _ => 1)
          E.complexField.oneFormI E.complexField.valueI (E.variations (c.withForm B) ε)
            (E.values (c.withForm B) ε) (oneFormEvals E.atlas) ∧ ∀ᶠ T in atTop,
        SingularInstanton.TransportSign (fun r => E.deformed p.connection q.connection
            (c.withForm B) (switch (left := left) (right := right) T r))
          (E.variations (c.withForm B) ε) (E.values (c.withForm B) ε) (oneFormEvals E.atlas)
          (g.append (E.placeEarly (c.withForm B) T p.framing))
          (f.append (E.placeLate (c.withForm B) T q.framing)) τ) ↔ τ = s) ∧
      ((∃ f : Border (FrameOneForm E.atlas) (FrameZeroForm E.atlas × FrameTwoForm E.atlas),
        f.IsComplexFraming (E.dolbeault (c.withForm B))
          E.complexField.oneFormI E.complexField.valueI (E.variations (c.withForm B) ε)
            (E.values (c.withForm B) ε) (oneFormEvals E.atlas) ∧ ∀ᶠ T in atTop,
        SingularInstanton.TransportSign (fun r => E.standardHomotopy p.connection q.connection
            (c.withForm B) (switch (left := left) (right := right) T r))
          (E.variations (c.withForm B) ε) (E.values (c.withForm B) ε) (oneFormEvals E.atlas)
          (g.append (E.placeEarly (c.withForm B) T f₁))
          (f.append (E.placeLate (c.withForm B) T f₀)) τ) ↔ τ = s) := by
  have h₁ := haveSameSigns_left hδ hτ (hS _) hp hf₁
  have h₀ := haveSameSigns_right hδ hτ (hS _) hq hf₀
  obtain ⟨p, g₁, hp'⟩ := p
  obtain ⟨q, g₀, hq'⟩ := q
  obtain rfl := hp
  obtain rfl := hq
  let α₁ : {A // α.bundle.IsConnection A} :=
    ⟨_, (ofCritical (a := a.webData) hS₁ (Y (.inl 0))).1.isConnection⟩
  let β₁ : {A // β.bundle.IsConnection A} :=
    ⟨_, (ofCritical (a := b.webData) hS₀ (Y (.inr 0))).1.isConnection⟩
  have hT := (E.isAsymptotic_withForm_iff hα hβ B α₁ β₁).1 hB
  have hY : ∀ e, (E.slices α β e).read (E.endForm α β α₁ β₁ e) = (Y e).1 := by
    rintro (i | i) <;> obtain rfl := Subsingleton.elim i 0
    · exact BifoldSlice.read_form_add_ofForm (Y (.inl 0)).2.1
    · exact BifoldSlice.read_form_add_ofForm (Y (.inr 0)).2.1
  let f : ∀ e, Border (PairPaths (E.slices α β e).atlas) (PairPaths (E.slices α β e).atlas)
    | .inl _ => g₁
    | .inr _ => g₀
  let f' : ∀ e, Border (PairPaths (E.slices α β e).atlas) (PairPaths (E.slices α β e).atlas)
    | .inl _ => f₁
    | .inr _ => f₀
  have hf : ∀ e, HaveSameSigns m (Y e) (f e) (f' e) := by
    rintro (i | i) <;> obtain rfl := Subsingleton.elim i 0
    exacts [h₁, h₀]
  refine (eventually_forall_carries_iff hδ hτ hP hw hS hY hT hf).mono fun ε h g hg =>
    (h g hg).imp fun s hs => hs.imp_right fun hs τ => (hs τ).imp (fun h1 => .trans ?_ h1)
      fun h1 => .trans ?_ h1 <;>
  exact exists_congr fun _ => and_congr .rfl (eventually_congr (.of_forall fun _ => .rfl))

end FarTopology.Excision.CobordismData
