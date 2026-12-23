/-
Charts for the monopoles at which the equations are regular if all parameters vary.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SecondCharts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Components
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.FunctionRange
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.NearZeros
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.TurnedRange
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.UniversalSurjective
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slices.HasSlices

/-!
# Generic values of finitely many parameters

Consider a family of Seiberg-Witten equations and conditions with regular ends.  Near a monopole at
which the problem is regular if all parameters vary, the others are, up to gauge transformations,
the small zeros of a differentiable map.  So for generic values of some of the parameters all these
monopoles are regular if only the other parameters vary.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.IsOfClass`: conditions of class `C^n`.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.transverseSolutions`: the monopoles near a field
  at which the equations are regular.

## Main results

* `SpincBundle.Family.HasRegularSlices.isTransverse`: the charts.
* `SpincBundle.Family.HasRegularSlices.exists_isGδ_of_index_le`: generic parameters.
* `SpincBundle.Family.HasRegularSlices.exists_isGδ`: generic parameters if the conditions depend on
  the parameters only.
-/

open scoped Manifold ContDiff NNReal Topology Quaternion
open Set Manifold MeasureTheory Module Function MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

/-- A smooth map together with a function of the translated parameter. -/
private theorem contDiff_prodMk_comp_add {X Y Y' Z V : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y']
    [NormedSpace ℝ Y'] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Ψ : X × Y → Z} (hΨ : ContDiff ℝ ∞ Ψ) {n : ℕ} {f : X × Y' → V}
    (hf : ContDiff ℝ n f) (j : Y →L[ℝ] Y') (x : X) :
    ContDiff ℝ n fun y : X × Y => (Ψ y, f (x + y.1, j y.2)) :=
  (hΨ.of_le (mod_cast le_top)).prodMk (hf.comp ((contDiff_const.add contDiff_fst).prodMk
    (j.contDiff.comp contDiff_snd)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {P : S.Family Λ} {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}
  {c : Λ → (M → PairSpace) → Φ}

variable (S c) in
/-- The conditions `c` are of class `C^n` on the variations of class `L²_1`. -/
def IsOfClass (n : ℕ) : Prop :=
  ∀ u, S.theory.IsField u → ∃ f : Λ × S.pairs.jets → Φ, ContDiff ℝ n f ∧
    ∀ l (J : S.pairs.jets) w, S.pairs.IsJet J.1 w → c l (u + w) = f (l, J)

/-- Conditions are of class `C²`. -/
theorem isOfClass_two (hc : S.theory.IsCondition c) : S.IsOfClass c 2 :=
  fun _ hu => hc.exists_contDiff hu

variable (S) in
/-- Smooth functions of the parameters. -/
theorem isOfClass_of_contDiff {f : Λ → Φ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    S.IsOfClass (fun l _ => f l) n :=
  fun _ _ => ⟨fun y => f y.1, (hf.of_le (mod_cast le_top)).comp contDiff_fst, fun _ _ _ _ => rfl⟩

namespace Family

variable (P W c) in
/-- The monopoles which are centres of slices and tend to generators on the ends, up to the field
`v`, and at which the equations are regular if all parameters vary. -/
def transverseSolutions (v : M → PairSpace) : Set (Λ × S.pairs.secondJets) :=
  {y | ∃ a, S.pairs.IsSecondJet y.2.1 a ∧ P.IsCentre (v + a) ∧
    (P.problem c).IsSolution (y.1, v + a) ∧
    (∃ x, (∀ k, (N k).IsGenerator (x k)) ∧ IsAsymptotic W.toEnd (v + a) x) ∧
    ∃ L, (P.problem c).IsLinearization (y.1, v + a) L ∧ Surjective L}

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {l : Λ}
  {u v a : M → PairSpace}

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The centre of a slice is a bounded field. -/
private theorem IsCentre.isField (hu : P.IsCentre u) : S.theory.IsField u :=
  ⟨hu.isSmooth, hu.isBounded.exists_bound.imp fun _ hC x => (hC x).1⟩

/-- The slice map at a monopole. -/
private theorem IsCentre.exists_isSecondSliceMap_problem [FiniteDimensional ℝ Λ] {n : ℕ}
    (hc : S.IsOfClass c n) {C : ℝ≥0} (hC : PropertyP.IsSobolevPiece I T.frame univ C)
    (hu : P.IsCentre u) (hz : (P.problem c).equation (l, u) = 0) :
    ∃ Ψ : Λ × S.pairs.secondJets → S.targets.jets × Φ,
      (P.problem c).IsSecondSliceMap S.targets (l, u) Ψ ∧ ContDiff ℝ n Ψ ∧
      (P.problem c).IsSecondEquation S.targets (l, u) fun y => (Ψ y).1 := by
  have h1 : S.targets.jetValue 0 =ᵐ[T.volume] (P.problem c).equation (l, u) := by
    rw [map_zero, hz]
    exact Lp.coeFn_zero _ _ _
  obtain ⟨Ψ, hΨ⟩ := hu.exists_isSecondEquation hC h1
  obtain ⟨f, hf, hfc⟩ := hc u hu.isField
  have h2 : ContDiff ℝ n fun y : Λ × S.pairs.secondJets => (Ψ y, f (l + y.1, S.pairs.toJet y.2)) :=
    contDiff_prodMk_comp_add hΨ.contDiff hf S.pairs.toJet l
  exact ⟨_, ⟨h2.continuous, fun l' J w hJ => ⟨hΨ.coeFn_apply l' hJ,
    (hfc (l + l') (S.pairs.toJet J) w hJ.fst).symm⟩⟩, h2, hΨ⟩

variable [Finite κ]

/-- The spinor of a monopole has a gap. -/
private theorem HasRegularSlices.exists_hasPhaseGap (hP : P.HasRegularSlices W c)
    {z : Λ × (M → PairSpace)} (hz : (P.problem c).IsSolution z)
    (hx : ∃ x, z.2 ∈ withLimits W.toEnd x) : ∃ C, HasPhaseGap T (fun x => (z.2 x).snd) C :=
  hx.elim fun x hx =>
    W.exists_hasPhaseGap_of_forall hP.isRegular hP.hasEnds x hP.exists_lt_time hz hx

variable [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] (hP : P.HasRegularSlices W c)
include hP

/-- The linearised problem at a monopole exists and takes all values which fix the gauge. -/
private theorem HasRegularSlices.exists_linearization {z : Λ × (M → PairSpace)}
    (hz : (P.problem c).IsSolution z) (hx : ∃ x, z.2 ∈ withLimits W.toEnd x) :
    ∃ L, (P.problem c).IsLinearization z L ∧ (L ∘L .inr ℝ Λ S.pairs.jets).IsFredholm ∧
      ∀ g : Lp PairSpace 2 T.volume,
        (∀ᵐ x ∂T.volume, (∀ i : Fin 3, (g x).fst i.succ = 0) ∧ (g x).snd = 0) →
          (g, 0) ∈ (L ∘L .inr ℝ Λ S.pairs.jets).range := by
  obtain ⟨L, hL⟩ := W.exists_isLinearization hP.isRegular hP.hasEnds hz hP.isCondition
  have hF := isFredholm_comp_inr (hP.isFredholm hP.isRegular hP.isCondition hz hx.choose_spec hL)
  obtain ⟨C, hC⟩ := hP.exists_hasPhaseGap hz hx
  exact ⟨L, hL, hF, fun g hg => mem_range_of_hasPhaseGap W.isEndSystem hP.isCondition hz hC hL
    hF.isClosed_range hg⟩

/-- The linearised problem at gauge transforms of a monopole. -/
private theorem HasRegularSlices.exists_linearization_of_isGaugeEquivalent
    (hz : (P.problem c).IsSolution (l, u)) (hx : ∃ x, u ∈ withLimits W.toEnd x)
    (hv : S.theory.IsField v) (h : IsGaugeEquivalent T u v) :
    ∃ L₁, (P.problem c).IsLinearization (l, v) L₁ ∧ (L₁ ∘L .inr ℝ Λ S.pairs.jets).IsFredholm ∧
      (∀ g : Lp PairSpace 2 T.volume,
        (∀ᵐ x ∂T.volume, (∀ i : Fin 3, (g x).fst i.succ = 0) ∧ (g x).snd = 0) →
          (g, 0) ∈ (L₁ ∘L .inr ℝ Λ S.pairs.jets).range) ∧
      ∀ L' V, (P.problem c).IsLinearization (l, u) L' → IsOntoOver L₁ V →
        IsOntoOver L' V :=
  (hP.exists_linearization hz hx).elim fun _ hL =>
    ((P.isGaugeInvariant_problem hP.isCondition).exists_isLinearization hz.isField hv h
      hL.1 hL.2.1 hL.2.2).imp fun _ h1 => ⟨h1.1, h1.2.1, h1.2.2.1, fun _ V hL' hV =>
        hL.1.eq hL' ▸ h1.2.2.2 V hV⟩

variable {A : PairSpace →L[ℝ] (Fin 3 → ℝ) × ℍ[ℝ]}
  (hA : ∀ p, A p = 0 → (∀ i : Fin 3, p.fst i.succ = 0) ∧ p.snd = 0)
include hA

/-- The linearised problem at a monopole near another one. -/
private theorem HasRegularSlices.exists_linearization_add {l' : Λ} {a' w : M → PairSpace}
    {J J' : S.pairs.secondJets} (ha' : S.pairs.IsSecondJet J'.1 a')
    (hw : S.pairs.IsSecondJet J.1 w) (hz : (P.problem c).IsSolution (l', v + a'))
    (hx : ∃ x, v + a' ∈ withLimits W.toEnd x)
    (hv : S.theory.IsField (v + a + w)) (h : IsGaugeEquivalent T (v + a') (v + a + w)) :
    ∃ w L₁, S.pairs.IsSecondJet J.1 w ∧ (P.problem c).IsLinearization
      ((l, v + a) + (l' - l, fun x => S.theory.inclusion (w x))) L₁ ∧
        (L₁ ∘L .inr ℝ Λ S.pairs.jets).IsFredholm ∧
        (∀ f, (∀ᵐ p ∂T.volume, A (S.theory.inclusion (f p)) = 0) →
          (f, 0) ∈ (L₁ ∘L .inr ℝ Λ S.pairs.jets).range) ∧
        ∀ L' V, (P.problem c).IsLinearizationAt v (l', J') L' → IsOntoOver L₁ V →
          IsOntoOver L' V :=
  have h0 : (l, v + a) + (l' - l, w) = (l', v + a + w) := Prod.ext (add_sub_cancel _ _) rfl
  (hP.exists_linearization_of_isGaugeEquivalent hz hx hv h).elim fun L₁ h1 =>
    ⟨w, L₁, hw, (congrArg (fun z => (P.problem c).IsLinearization z L₁) h0).mpr h1.1,
      h1.2.1, fun g hg => h1.2.2.1 g (hg.mono fun _ hp => hA _ hp), fun L' V hL' hV =>
        hL'.elim fun _ h2 => h1.2.2.2 L' V
          ((congrArg (fun w => (P.problem c).IsLinearization (l', v + w) L')
            (ha'.fst.section_eq h2.1.fst)).mpr h2.2) hV⟩

variable (hE : finrank ℝ E = 4)
include hE

/-- Monopoles near a given one correspond to small zeros of the slice map. -/
private theorem HasRegularSlices.eventually_mem_transverseSolutions {y : Λ × S.pairs.secondJets}
    (ha : S.pairs.IsSecondJet y.2.1 a) (hu : P.IsCentre (v + a))
    (hz : (P.problem c).IsSolution (y.1, v + a))
    {x : ∀ k, MonopoleFloer.Field (N k).Slice} (hx : ∀ k, (N k).IsGenerator (x k))
    (hva : IsAsymptotic W.toEnd (v + a) x) {Ψ : Λ × S.pairs.secondJets → S.targets.jets × Φ}
    (hΨ : (P.problem c).IsSecondSliceMap S.targets (y.1, v + a) Ψ)
    (hΨ' : (P.problem c).IsSecondEquation S.targets (y.1, v + a) fun y => (Ψ y).1)
    {O : Set S.pairs.secondJets} (hO : O ∈ 𝓝 0) :
    ∀ᶠ y' in 𝓝[transverseSolutions P W c v] y, ∃ J ∈ O, Ψ (y'.1 - y.1, J) = 0 ∧
      ∃ w L₁, S.pairs.IsSecondJet J.1 w ∧ (P.problem c).IsLinearization
        ((y.1, v + a) + (y'.1 - y.1, fun x => S.theory.inclusion (w x))) L₁ ∧
          (L₁ ∘L .inr ℝ Λ S.pairs.jets).IsFredholm ∧
          (∀ f, (∀ᵐ p ∂T.volume, A (S.theory.inclusion (f p)) = 0) →
            (f, 0) ∈ (L₁ ∘L .inr ℝ Λ S.pairs.jets).range) ∧
          ∀ L' V, (P.problem c).IsLinearizationAt v y' L' → IsOntoOver L₁ V →
            IsOntoOver L' V :=
  have h0 : HasCompactSupport ((P.problem c).equation (y.1, v + a)) :=
    hz.equation_eq_zero ▸ HasCompactSupport.zero
  (Metric.mem_nhds_iff.1 hO).elim fun _ hr => (hP.exists_hasPhaseGap hz
    (hva.exists_mem_withLimits W.isEndSystem hx)).elim fun _ hC => eventually_nhdsWithin_iff.2
      ((eventually_exists_isGaugeEquivalent hE W.isEndSystem (P := P.problem c)
      P.isSmoothFamily_metric P.isCompact_core (fun l _ hx => P.metric_eq_one l hx)
      (P.isGaugeInvariant_problem hP.isCondition) ha hu.isBounded hC hu.isBounded_gradient_snd hΨ
      hr.1).mono fun _ h1 hy' => hy'.elim fun a' h2 =>
        (h1 a' h2.1 h2.2.2.1).imp fun _ h3 => ⟨hr.2 (mem_ball_zero_iff.2 h3.1), h3.2.1,
          h3.2.2.elim fun _ h4 => (hP.hasEnds.isAdapted.exists_isSecondJet_isBounded W.isEndSystem
            (fun k => (hx k).smooth) hva h0 hΨ' (congrArg Prod.fst h3.2.1)).elim fun _ h5 =>
              have h6 := hu.isBounded.add ((h5.1.fst.section_eq h4.1.fst) ▸ h5.2.1)
              hP.exists_linearization_add hA h2.1 h4.1 h2.2.2.1
                (h2.2.2.2.1.elim fun _ hx => hx.2.exists_mem_withLimits W.isEndSystem hx.1)
                ⟨h6.isSmooth, h6.exists_bound.imp fun _ hC x => (hC x).1⟩ h4.2⟩)

omit hA
variable {k : ℕ} (hc : S.IsOfClass c (k + 1))

include hc in
/-- The chart at a monopole. -/
private theorem HasRegularSlices.exists_isRestrictedChart {y : Λ × S.pairs.secondJets}
    (ha : S.pairs.IsSecondJet y.2.1 a) (hu : P.IsCentre (v + a))
    (hz : (P.problem c).IsSolution (y.1, v + a))
    {x : ∀ k, MonopoleFloer.Field (N k).Slice} (hx : ∀ k, (N k).IsGenerator (x k))
    (hva : IsAsymptotic W.toEnd (v + a) x) {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hL : (P.problem c).IsLinearization (y.1, v + a) L) :
    ∃ Ψ, IsRestrictedChart S.pairs.toJet (S.targets.jetValue.prodMap (.id ℝ Φ)) k Prod.fst
      ((P.problem c).IsLinearizationAt v) (transverseSolutions P W c v) y L Ψ :=
  have hF := isFredholm_comp_inr (hP.isFredholm hP.isRegular hP.isCondition hz
    (hva.exists_mem_withLimits W.isEndSystem hx).choose_spec hL)
  have hfix := hasContinuousFixing (P := P.problem c) P.isSmoothFamily_metric
    (z := (y.1, v + a)) hu.isSmooth
  W.isEndSystem.exists_isSobolevPiece_univ.elim fun _ hC =>
    (hu.exists_isSecondSliceMap_problem hc hC hz.equation_eq_zero).elim fun Ψ hΨ =>
      exists_apply_eq_zero_iff.elim fun A hA => ⟨Ψ, hΨ.1.isRestrictedChart hfix hΨ.2.1 hL hF
        (fun _ _ h' => hu.exists_toJet_eq (e := W.toEnd) W.isEndSystem hL h') (π := A)
        (fun _ _ _ _ => (hA _).2 ⟨fun _ => rfl, rfl⟩) fun _ hO =>
          hP.eventually_mem_transverseSolutions (fun p => (hA p).1) hE ha hu hz hx hva hΨ.1
            hΨ.2.2 hO⟩

include hc in
/-- **Charts at the monopoles at which the equations are regular** if all parameters vary. -/
theorem HasRegularSlices.isTransverse (v : M → PairSpace) :
    (P.problem c).IsTransverse v S.targets k (transverseSolutions P W c v) :=
  fun _ hy => hy.elim fun a h => h.2.2.2.1.elim fun _ hx => h.2.2.2.2.elim fun L hL =>
    (hP.exists_isRestrictedChart hE hc h.1 h.2.1 h.2.2.1 hx.1 hx.2 hL.1).elim fun Ψ hΨ =>
      ⟨L, Ψ, ⟨a, h.1, hL.1⟩, hL.2, hΨ⟩

omit hE in
/-- The linearised problem at a monopole and at the centre of a slice. -/
private theorem HasRegularSlices.exists_linearization_iff {z : Λ × (M → PairSpace)}
    (hz : (P.problem c).IsSolution z) (hx : ∃ x, z.2 ∈ withLimits W.toEnd x)
    (hg : IsGaugeEquivalent T z.2 u) (hu : P.IsCentre u)
    {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hL : (P.problem c).IsLinearization z L) :
    (P.problem c).IsSolution (z.1, u) ∧ ∃ L', (P.problem c).IsLinearization (z.1, u) L' ∧
      ∀ V, IsOntoOver L' V ↔ IsOntoOver L V := by
  have hP' := P.isGaugeInvariant_problem hP.isCondition
  have hu' : S.theory.IsField u := hu.isField
  have hz' : (P.problem c).IsSolution (z.1, u) :=
    ((hP'.isInvariant (K := univ) fun _ _ _ _ => trivial).mem_solutions ⟨hz, trivial⟩ hu' hg).1
  obtain ⟨L', hL', hF', hr'⟩ := hP.exists_linearization hz' (hx.imp fun _ => hg.mem_withLimits)
  obtain ⟨L₁, hL₁, hF₁, hr₁, h3⟩ := hP'.exists_isLinearization hu' hz.isField
    ((equivalence_isGaugeEquivalent T).symm hg) hL' hF' hr'
  obtain rfl := hL.eq hL₁
  obtain ⟨L₂, hL₂, -, -, h4⟩ := hP'.exists_isLinearization hz.isField hu' hg hL hF₁ hr₁
  obtain rfl := hL'.eq hL₂
  exact ⟨hz', L', hL', fun V => ⟨h4 V, h3 V⟩⟩

include hc in
/-- **Generic values of some of the parameters**: monopoles at which the problem is regular if all
parameters vary, and whose index over the other parameters is at most `k`, are regular if only the
other parameters vary.  For conditions of class `C²` the index may be one. -/
theorem HasRegularSlices.exists_isGδ_of_index_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {q : Λ →L[ℝ] X} (hq : q.HasRightInverse) :
    ∃ G : Set X, IsGδ G ∧ Dense G ∧ ∀ z : Λ × (M → PairSpace), q z.1 ∈ G →
      (P.problem c).IsSolution z → (∃ x, z.2 ∈ withLimits W.toEnd x) →
        ∀ L, (P.problem c).IsLinearization z L → Surjective L →
        (L ∘L .inr ℝ Λ S.pairs.jets).toLinearMap.index + finrank ℝ q.ker ≤ k →
          IsOntoOver L q.ker := by
  have := FiniteDimensional.complete ℝ Φ
  have := FiniteDimensional.proper_real Λ
  obtain ⟨V, hV, -, h1⟩ := exists_countable_isConstantAfter (e := W.toEnd) W.isEndSystem
    hP.isRegular Λ
  choose G hG hGd h using fun v => (hP.isTransverse hE hc v).exists_isGδ hq
  refine ⟨⋂ v ∈ V, G v, .biInter hV fun v _ => hG v, dense_biInter_of_Gδ (fun v _ => hG v) hV
    fun v _ => hGd v, fun z hzq hz hzx L hL hLs hi => ?_⟩
  obtain ⟨v, hv, a, hg, hu, ⟨J, hJ⟩, -, h2⟩ := h1 P hP.hasEnds z.1 z.2 hz.isField.1 _
    hzx.choose_spec hz.equation_eq_zero
  choose x hx hxa using h2
  obtain ⟨hz', L', hL', h3⟩ := hP.exists_linearization_iff hz hzx hg hu hL
  have hi' := (P.isGaugeInvariant_problem hP.isCondition).index_eq hz.isField hu.isField hg hL
    (isFredholm_comp_inr (hP.isFredholm hP.isRegular hP.isCondition hz hzx.choose_spec hL)) hL'
  exact (h3 _).1 (h v (z.1, J) ⟨a, hJ, hu, hz', ⟨x, hx, hu.isSmooth, hxa⟩,
    L', hL', isOntoOver_top.1 ((h3 ⊤).2 (isOntoOver_top.2 hLs))⟩ (mem_iInter₂.1 hzq v hv) L'
      ⟨a, hJ, hL'⟩ (hi' ▸ hi))

omit hP in
/-- **Generic values of some of the parameters** if the conditions depend on the parameters only:
there is no bound for the index. -/
theorem HasRegularSlices.exists_isGδ {f : Λ → Φ} (hP : P.HasRegularSlices W fun l _ => f l)
    (hf : ContDiff ℝ ∞ f) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {q : Λ →L[ℝ] X} (hq : q.HasRightInverse) :
    ∃ G : Set X, IsGδ G ∧ Dense G ∧ ∀ z : Λ × (M → PairSpace), q z.1 ∈ G →
      (P.problem fun l _ => f l).IsSolution z → (∃ x, z.2 ∈ withLimits W.toEnd x) → ∀ L,
        (P.problem fun l _ => f l).IsLinearization z L → Surjective L → IsOntoOver L q.ker := by
  choose G hG hGd h using fun k : ℕ =>
    hP.exists_isGδ_of_index_le hE (S.isOfClass_of_contDiff hf (k + 1)) hq
  exact ⟨⋂ k, G k, .iInter hG, dense_iInter_of_Gδ hG hGd, fun z hzq hz hzx L hL hLs =>
    h _ z (mem_iInter.1 hzq _) hz hzx L hL hLs (Int.self_le_toNat _)⟩

end Family

end FurtherProofs.MonopoleKnot.SpincBundle
