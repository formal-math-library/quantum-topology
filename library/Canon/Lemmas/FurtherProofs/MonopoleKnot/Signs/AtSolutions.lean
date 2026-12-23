/-
Signs at monopoles from signs of classes of operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GaugeSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.PhaseGap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SignSystem
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.LimitOperators
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.MetricAt
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.NearLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceTurns

/-!
# Signs at monopoles

The linearised monopole equations at a pair which tends to monopoles at the ends of a four-manifold
belong to a class of operators with given limits.  Let signs for these classes be given which gauge
transformations carry along.  At any monopole with limits a gauge transformation leads to such a
pair, and so the signs of the classes give an orientation of the linearised equations at all
monopoles with given limits.

## Main definitions

* `FurtherProofs.MonopoleKnot.gaugeJets`, `FurtherProofs.MonopoleKnot.gaugeLp`: the actions of
  gauge transformations.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.AreClassSigns W r d o₀ 𝒟 σ`: coherent signs of
  classes of operators.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.AreClassSigns.signSystem`: the orientations for all
  families.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.AreClassSigns.isGivenBy`: these orientations at
  pairs which tend to monopoles.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- Gauge transformations act on bounded pairs. -/
instance : MulAction (boundedGaugeGroup T) {v : M → PairSpace // S.theory.IsField v} where
  smul g v := ⟨turn g v.1, isField_turn g v.2⟩
  one_smul v := Subtype.ext (gauge_one v.1)
  mul_smul g h v := Subtype.ext (gauge_gauge (g.2.1.mdifferentiable (by simp))
    (h.2.1.mdifferentiable (by simp)) (fun x => (g.1 x).coe_ne_zero)
      (fun x => (h.1 x).coe_ne_zero) v.1).symm

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- Gauge transformations act on square integrable pairs. -/
def gaugeLp : boundedGaugeGroup T →* Lp PairSpace 2 T.volume ≃L[ℝ] Lp PairSpace 2 T.volume :=
  .mk' (fun g => (turnLp g).toContinuousLinearEquiv) fun g h =>
    ContinuousLinearEquiv.ext (funext (turnLp_mul g h))

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

variable (S) in
/-- Gauge transformations act on pairs of class `L²_1`. -/
def gaugeJets : boundedGaugeGroup T →* S.pairs.jets ≃L[ℝ] S.pairs.jets :=
  .mk' (turnJets S) fun g h => ContinuousLinearEquiv.ext (funext (turnJets_mul g h))

namespace SpincBundle.Ends

variable {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ} (W : S.Ends N ε)

/-- The bounded pairs which tend to the monopoles `B` at the ends. -/
def fieldsNear (B : ∀ k, (N k).Monopole) : Set {v : M → PairSpace // S.theory.IsField v} :=
  {v | v.1 ∈ W.near B}

section Fields

variable {W} {Λ Z : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [TopologicalSpace Z] {P : S.Family Λ}

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] in
/-- Pairs near a transform. -/
private theorem eventually_turn_mem {K : Set (Λ × (M → PairSpace))}
    (hK : ∀ z ∈ K, S.theory.IsField z.2) (y : T.FieldSpace K) {g : boundedGaugeGroup T}
    {B : ∀ k, (N k).Monopole} (hg : turn g y.1.2 ∈ W.near B) :
    ∀ᶠ y' : T.FieldSpace K in 𝓝 y, turn g y'.1.2 ∈ W.near B := by
  filter_upwards [Metric.eball_mem_nhds y one_pos] with y' (hy' : edist y' y < 1)
  have h1 : T.sectionDist y'.1.2 y.1.2 ≤ edist y' y := le_max_right _ _
  have h2 := isField_turn g (hK _ y.2)
  have h3 := isField_turn g (hK _ y'.2)
  have h4 : MemLp (fun x => y'.1.2 x - y.1.2 x) 2 T.volume := by
    have h5 : AEStronglyMeasurable (fun x => y'.1.2 x - y.1.2 x) T.volume :=
      ((hK _ y'.2).1.stronglyMeasurable.sub (hK _ y.2).1.stronglyMeasurable).aestronglyMeasurable
    rw [MetricFrame.sectionDist_eq h5] at h1
    exact ⟨h5, (((le_max_left _ _).trans h1).trans_lt hy').trans ENNReal.one_lt_top⟩
  obtain ⟨C, hC⟩ := h2.2
  obtain ⟨C', hC'⟩ := h3.2
  refine mem_near_of_isNear ⟨h4.of_le (h3.1.stronglyMeasurable.sub
    h2.1.stronglyMeasurable).aestronglyMeasurable (ae_of_all _ fun x => ?_), C' + C, fun x =>
      norm_sub_le_of_le (hC' x) (hC x)⟩ hg
  rw [turn_apply, turn_apply, sub_sub_sub_cancel_right, ← map_sub, norm_turnPair_apply]

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ Λ] in
/-- Gauge transformations carry solutions to solutions. -/
theorem isSolution_turn {z : Λ × (M → PairSpace)} (hz : (P.problem fun _ _ => ()).IsSolution z)
    (g : boundedGaugeGroup T) : (P.problem fun _ _ => ()).IsSolution (z.1, turn g z.2) :=
  ⟨isField_turn g hz.isField, (P.isGaugeInvariant_problem (S.theory.isCondition_of_contDiff
    (f := fun _ => ()) contDiff_const)).equation_eq_zero hz
      ⟨_, g.2.1, fun x => (g.1 x).norm_coe, rfl⟩, rfl⟩

omit [FiniteDimensional ℝ Λ] in
/-- The linearised equation at a transform. -/
private theorem fieldOperator_turn_of_isLinearization {z : Λ × (M → PairSpace)}
    (hz : S.theory.IsField z.2) (g : boundedGaugeGroup T)
    {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization z L) :
    (P.problem fun _ _ => ()).fieldOperator (z.1, turn g z.2) =
      (gaugeLp g).toContinuousLinearMap ∘L (P.problem fun _ _ => ()).fieldOperator z ∘L
        (gaugeJets S g).symm.toContinuousLinearMap := by
  have h1 := P.isGaugeInvariant_problem (S.theory.isCondition_of_contDiff (f := fun _ => ())
    contDiff_const)
  rw [(h1.isLinearization hz g hL).fieldOperator_eq (isField_turn g hz), hL.fieldOperator_eq hz]
  exact ContinuousLinearMap.ext fun J => rfl

variable [Finite κ]

/-- **The linearised equation at a transform** of a monopole with limits. -/
theorem fieldOperator_turn (hN : ∀ k, (N k).IsRegular) (hP : P.HasEnds W.toEnd)
    {z : Λ × (M → PairSpace)} (hz : (P.problem fun _ _ => ()).IsSolution z)
    (g : boundedGaugeGroup T) : (P.problem fun _ _ => ()).fieldOperator (z.1, turn g z.2) =
      (gaugeLp g).toContinuousLinearMap ∘L (P.problem fun _ _ => ()).fieldOperator z ∘L
        (gaugeJets S g).symm.toContinuousLinearMap := by
  obtain ⟨L, hL⟩ := W.exists_isLinearization hN hP hz
    (S.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const)
  exact fieldOperator_turn_of_isLinearization hz.isField g hL

private theorem comp_fieldOperator_mem (hN : ∀ k, (N k).IsRegular) (hP : P.HasEnds W.toEnd)
    {𝒟 : Set (S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume)} {z : Λ × (M → PairSpace)}
    (hz : (P.problem fun _ _ => ()).IsSolution z) (g : boundedGaugeGroup T)
    (h : (P.problem fun _ _ => ()).fieldOperator (z.1, turn g z.2) ∈ 𝒟) :
    (gaugeLp g).toContinuousLinearMap ∘L (P.problem fun _ _ => ()).fieldOperator z ∘L
      (gaugeJets S g).symm.toContinuousLinearMap ∈ 𝒟 := by
  rwa [fieldOperator_turn hN hP hz g] at h

/-- **The linearised equations** at monopoles with limits belong to the classes after a gauge
transformation, if this is so for pairs which tend to monopoles. -/
theorem belongsTo (hN : ∀ k, (N k).IsRegular) (hP : P.HasEnds W.toEnd) {f : Λ → Z}
    (hf : Continuous f)
    {𝒟 : (∀ k, (N k).Monopole) → Z → Set (S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume)}
    (h𝒟 : ∀ B, ∀ z ∈ P.solutions (W.near B),
      (P.problem fun _ _ => ()).fieldOperator z ∈ 𝒟 B (f z.1)) (x : ∀ k, (N k).CriticalClass) :
    BelongsTo (gaugeJets S) gaugeLp W.fieldsNear 𝒟
      (fun y : T.FieldSpace (P.solutions (withLimits W.toEnd x)) =>
        (P.problem fun _ _ => ()).fieldOperator y.1) (fun y => ⟨y.1.2, y.2.1.isField⟩)
      fun y => f y.1.1 where
  continuous := hf.comp (LipschitzWith.of_edist_le fun _ _ => le_max_left _ _).continuous
  exists_smul_mem y := by
    obtain ⟨w, hw, h, B, hB, h'⟩ := W.exists_isAsymptotic_of_mem_withLimits hN hP y.2.1 y.2.2
    obtain ⟨g, hg⟩ := exists_turn_eq y.2.1.isField hw h
    refine ⟨g, fun k => ⟨B k, (hB k).isGenerator⟩, ?_⟩
    show turn g y.1.2 ∈ W.near _
    rw [hg]
    exact h'.mem_near
  mem {y g B} hg := comp_fieldOperator_mem hN hP y.2.1 g (h𝒟 B _ ⟨isSolution_turn y.2.1 g, hg⟩)
  eventually_smul_mem {y g B} hg := eventually_turn_mem (fun z hz => hz.1.isField) y hg

end Fields

open Classical in
/-- The signs `σ B G` orient the classes `𝒟 B G` of the operators with the limits `B` for the metric
`G`, and gauge transformations carry them along.  They are coherent with the orientations `o₀` over
the cylinders over the ends. -/
structure AreClassSigns (r : κ → ℕ) (d : ∀ k, (N k).CriticalClass → ZMod 2) (o₀ : ∀ k, (N k).Signs)
    (𝒟 : (∀ k, (N k).Monopole) → T.Metric → Set (S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume))
    (σ : (∀ k, (N k).Monopole) → T.Metric → BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)) :
    Prop where
  areGaugeSigns : AreGaugeSigns (gaugeJets S) gaugeLp W.fieldsNear S.metricOperator 𝒟 σ
  mem {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : S.Family Λ}
    (hP : P.IsCylindrical W) (B : ∀ k, (N k).Monopole) : ∀ z ∈ P.solutions (W.near B),
      (P.problem fun _ _ => ()).fieldOperator z ∈ 𝒟 B (hP.metricAt z.1)
  incoming (B : ∀ k, (N k).Monopole) {k : κ} (C : (N k).Monopole) : ε k = -1 → ∃ 𝒟₀ σ₀,
    ((N k).cylinder.nearSigns (o₀ k) univ fun | .inl _ => C | .inr _ => B k).IsGivenBy
        (fun _ => 𝒟₀) (fun _ => σ₀) ∧ ∀ G,
      IsGlueing atTop (W.pieces k) (𝒟 (update B k C) G) (𝒟 B G) 𝒟₀ ∧
        Multiplies atTop (W.pieces k) (W.changeSign r d (fun j => (B j).toClass) k C.toClass)
          (𝒟 (update B k C) G) (σ (update B k C) G) (𝒟 B G) (σ B G) 𝒟₀ σ₀
  outgoing (B : ∀ k, (N k).Monopole) {k : κ} (C : (N k).Monopole) : ε k = 1 → ∃ 𝒟₀ σ₀,
    ((N k).cylinder.nearSigns (o₀ k) univ fun | .inl _ => B k | .inr _ => C).IsGivenBy
        (fun _ => 𝒟₀) (fun _ => σ₀) ∧ ∀ G,
      IsGlueing atTop (W.piecesSwap k) (𝒟 (update B k C) G) 𝒟₀ (𝒟 B G) ∧
        Multiplies atTop (W.piecesSwap k) (W.changeSign r d (fun j => (B j).toClass) k C.toClass)
          (𝒟 (update B k C) G) (σ (update B k C) G) 𝒟₀ σ₀ (𝒟 B G) (σ B G)

variable {W} [Finite κ] {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2}
  {o₀ : ∀ k, (N k).Signs}
  {𝒟 : (∀ k, (N k).Monopole) → T.Metric → Set (S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume)}
  {σ : (∀ k, (N k).Monopole) → T.Metric → BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)}

namespace AreClassSigns

variable (h : W.AreClassSigns r d o₀ 𝒟 σ) (hN : ∀ k, (N k).IsRegular) {Λ : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : S.Family Λ}
  (hP : P.IsCylindrical W)
include h hN

private theorem belongsTo_metricAt (x : ∀ k, (N k).CriticalClass) :
    BelongsTo (gaugeJets S) gaugeLp W.fieldsNear 𝒟
      (fun y : T.FieldSpace (P.solutions (withLimits W.toEnd x)) =>
        (P.problem fun _ _ => ()).fieldOperator y.1) (fun y => ⟨y.1.2, y.2.1.isField⟩)
      fun y => hP.metricAt y.1.1 :=
  belongsTo hN hP.hasEnds hP.continuous_metricAt (h.mem hP) x

/-- The orientations of the linearised equations of a family. -/
def signs (x : ∀ k, (N k).CriticalClass) : P.Signs (withLimits W.toEnd x) :=
  h.areGaugeSigns.orientation (h.belongsTo_metricAt hN hP x)

/-- **The signs at pairs which tend to monopoles** are those of the classes. -/
theorem isGivenBy (U : Set Λ) (B : ∀ k, (N k).Monopole) :
    (W.nearSigns (h.signs hN hP) U B).IsGivenBy (fun z => 𝒟 B (hP.metricAt z.1.1))
      fun z => σ B (hP.metricAt z.1.1) :=
  h.areGaugeSigns.isGivenBy (h.belongsTo_metricAt hN hP fun k => (B k).toClass)
    (e := fun z : T.FieldSpace ((P.problem fun _ _ => ()).solutions
      {z | z.1 ∈ U ∧ z.2 ∈ W.near B}) => ⟨z.1, z.2.1, W.near_subset B z.2.2.2⟩)
    (Isometry.continuous fun _ _ => rfl) fun z => z.2.2.2

private theorem isInvariant_signs (x : ∀ k, (N k).CriticalClass) :
    (h.signs hN hP x).IsInvariant := by
  intro g z z' hz p q L hL hi
  exact h.areGaugeSigns.sign_smul (h.belongsTo_metricAt hN hP x) (g := g)
    (Subtype.ext (congrArg Prod.snd hz)) (congrArg (fun w => hP.metricAt w.1) hz) hL hi

open Classical in
private theorem incoming_signs (l : Λ) (B : ∀ k, (N k).Monopole) {k : κ} (C : (N k).Monopole)
    (hk : ε k = -1) : ∃ U ∈ 𝓝 l,
    Orientation.IsGlued atTop (W.pieces k)
      (fun _ _ _ => W.changeSign r d (fun j => (B j).toClass) k C.toClass)
      (fun _ => W.nearSigns (h.signs hN hP) U (update B k C)) (W.nearSigns (h.signs hN hP) U B)
      ((N k).cylinder.nearSigns (o₀ k) univ fun | .inl _ => C | .inr _ => B k) := by
  obtain ⟨𝒟₀, σ₀, h₀, h₁⟩ := h.incoming B C hk
  obtain ⟨V, hV, h₂⟩ := (h.areGaugeSigns.orientsMoving _).exists_nhds_isGlued
    (fun G => (h₁ G).1) (fun G => (h₁ G).2) (hP.metricAt l)
  refine ⟨hP.metricAt ⁻¹' V, hP.continuous_metricAt.continuousAt hV, ?_⟩
  exact h₂ (g := fun y _ => hP.metricAt y.1.1) (fun y => y.2.2.1) (fun y _ => y.2.2.1)
    (h.isGivenBy hN hP (hP.metricAt ⁻¹' V) (update B k C))
      (fun _ => h.isGivenBy hN hP (hP.metricAt ⁻¹' V) B) fun _ => h₀

open Classical in
private theorem outgoing_signs (l : Λ) (B : ∀ k, (N k).Monopole) {k : κ} (C : (N k).Monopole)
    (hk : ε k = 1) : ∃ U ∈ 𝓝 l,
    Orientation.IsGlued atTop (W.piecesSwap k)
      (fun _ _ _ => W.changeSign r d (fun j => (B j).toClass) k C.toClass)
      (fun _ => W.nearSigns (h.signs hN hP) U (update B k C))
      ((N k).cylinder.nearSigns (o₀ k) univ fun | .inl _ => B k | .inr _ => C)
      (W.nearSigns (h.signs hN hP) U B) := by
  obtain ⟨𝒟₀, σ₀, h₀, h₁⟩ := h.outgoing B C hk
  obtain ⟨V, hV, h₂⟩ := (h.areGaugeSigns.orientsMoving _).exists_nhds_isGlued
    (fun G => (h₁ G).1) (fun G => (h₁ G).2) (hP.metricAt l)
  refine ⟨hP.metricAt ⁻¹' V, hP.continuous_metricAt.continuousAt hV, ?_⟩
  exact h₂ (g := fun _ y => hP.metricAt y.1.1) (fun y => y.2.2.1) (fun _ y => y.2.2.1)
    (h.isGivenBy hN hP (hP.metricAt ⁻¹' V) (update B k C)) (fun _ => h₀)
      fun _ => h.isGivenBy hN hP (hP.metricAt ⁻¹' V) B

private theorem sign_eq_signs {Λ' : Type} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
    [FiniteDimensional ℝ Λ'] {P' : S.Family Λ'} (hP' : P'.IsCylindrical W) {l : Λ} {l' : Λ'}
    (hl : P.AgreesAt l P' l') (x : ∀ k, (N k).CriticalClass) {v : M → PairSpace}
    (hv : (l, v) ∈ P.solutions (withLimits W.toEnd x))
    (hv' : (l', v) ∈ P'.solutions (withLimits W.toEnd x)) {p q : ℕ}
    (L : S.pairs.jets × (Fin p → ℝ) →L[ℝ] Lp PairSpace 2 T.volume × (Fin q → ℝ)) :
    (h.signs hN hP x).sign ⟨(l, v), hv⟩ L = (h.signs hN hP' x).sign ⟨(l', v), hv'⟩ L := by
  have h1 : hP.metricAt l = hP'.metricAt l' := by
    rw [MetricFrame.Metric.mk.injEq]
    exact hl.1
  exact congrArg (fun G => gaugeSign (gaugeJets S) gaugeLp W.fieldsNear σ ⟨v, hv.1.isField⟩ G L) h1

/-- **The orientations for all families.** -/
def signSystem : W.SignSystem r d o₀ where
  signs := h.signs hN
  isCoherent hP := ⟨h.isInvariant_signs hN hP, h.incoming_signs hN hP, h.outgoing_signs hN hP⟩
  sign_eq hP hP' := h.sign_eq_signs hN hP hP'

end AreClassSigns

end SpincBundle.Ends

end FurtherProofs.MonopoleKnot
