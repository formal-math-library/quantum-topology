/-
Charts for the monopoles of a family with self-dual forms as parameters.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SecondCharts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.FrequentGap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.TurnedRange
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.UniversalSurjective
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.UniversalZeros
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slices.HasSlices

/-!
# Charts with self-dual forms as parameters

Consider the monopoles of a family with necks, with self-dual forms as parameters.  Near one of them
the others are, up to gauge transformations, small zeros of the equation with gauge fixing, whose
derivative is onto if the coefficient of the forms is not zero.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.universalSolutions`: the monopoles near a field.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasNecks.isTransverse_universal`: the charts.
-/

open scoped Manifold ContDiff NNReal Topology Quaternion
open Set Manifold MeasureTheory Module Function MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Family

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {Λ Φ X : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {P : S.Family Λ} {κ : Type*} {N : κ → SliceDatum}
  {ε : κ → ℝ} {W : S.Ends N ε} {K : Set M} {η : X →ₗ[ℝ] M → PairSpace} {b : Λ → ℝ} {f : Λ → Φ}

variable (P W η b f) in
/-- The monopoles of the problem with self-dual forms as parameters which are centres of slices and
tend to generators on the ends, up to the field `v`, at parameters where the coefficient of the
forms is not zero and the conditions are regular. -/
def universalSolutions (v : M → PairSpace) : Set ((X × Λ) × S.pairs.secondJets) :=
  {y | b y.1.2 ≠ 0 ∧ Surjective (fderiv ℝ f y.1.2) ∧ ∃ a, S.pairs.IsSecondJet y.2.1 a ∧
    P.IsCentre (v + a) ∧ (P.universal b η f).IsSolution (y.1, v + a) ∧
      ∃ x, (∀ k, (N k).IsGenerator (x k)) ∧ IsAsymptotic W.toEnd (v + a) x}

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ Λ]
  {l l' : X × Λ} {v a u : M → PairSpace}

section Centre

variable (hη : S.IsFormFamily K η) (hb : ContDiff ℝ ∞ b) (hu : P.IsCentre u)
include hη hb hu

/-- The slice map at a monopole. -/
private theorem IsCentre.exists_isSecondSliceMap (hf : ContDiff ℝ ∞ f) {C : ℝ≥0}
    (hC : PropertyP.IsSobolevPiece I T.frame univ C)
    (hz : (P.universal b η f).equation (l, u) = 0) :
    ∃ Ψ : (X × Λ) × S.pairs.secondJets → S.targets.jets × Φ,
      (P.universal b η f).IsSecondSliceMap S.targets (l, u) Ψ ∧ ContDiff ℝ ∞ Ψ :=
  have hQ : (P.addForm hb (hη.isForm l.1)).IsCentre u :=
    ⟨hu.isSmooth, hu.exists_orderSize_le, hu.exists_isConstantFarOut⟩
  have h1 : S.targets.jetValue 0 =ᵐ[T.volume]
      ((P.addForm hb (hη.isForm l.1)).problem fun l _ => f l).equation (l.2, u) := by
    rw [map_zero, ← universal_equation, hz]
    exact Lp.coeFn_zero _ _ _
  (hQ.exists_isSecondEquation hC h1).elim fun _ hΨ => hη.exists_isJet.elim fun _ hA =>
    exists_isSecondSliceMap_universal hb (hη.isForm l.1) hA hf hΨ

/-- Regularity of order two of the linearised problem at a monopole. -/
private theorem IsCentre.exists_toJet_eq_universal [Finite κ] (W : S.Ends N ε)
    {L : (X × Λ) × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hL : (P.universal b η f).IsLinearization (l, u) L) (J : S.pairs.jets) (J' : S.targets.jets)
    (h : (L (0, J)).1 = S.targets.jetValue J') : ∃ K : S.pairs.secondJets, S.pairs.toJet K = J :=
  have hQ : (P.addForm hb (hη.isForm l.1)).IsCentre u :=
    ⟨hu.isSmooth, hu.exists_orderSize_le, hu.exists_isConstantFarOut⟩
  hQ.exists_toJet_eq (e := W.toEnd) W.isEndSystem
    (isLinearization_of_universal hb (hη.isForm l.1) (w := l.1) (l := l.2) hL) h

end Centre

variable [Finite κ] (hP : P.HasNecks W) (hN : ∀ k, (N k).IsRegular)
  (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < W.time x)
include hP hN hM

omit [NormedSpace ℝ Φ] [FiniteDimensional ℝ Λ] in
/-- The spinor of a monopole has a gap. -/
private theorem HasNecks.exists_hasPhaseGap {c : Λ → (M → PairSpace) → Φ} {z : Λ × (M → PairSpace)}
    (hz : (P.problem c).IsSolution z) (hx : ∃ x, z.2 ∈ withLimits W.toEnd x) :
    ∃ C, HasPhaseGap T (fun x => (z.2 x).snd) C :=
  hx.elim fun x hx =>
    W.exists_hasPhaseGap_of_forall hN hP.hasEnds x
      (fun t _ hU hne => W.isEndSystem.exists_lt_of_exists hU (hM _ hU hne) t) hz hx

variable [FiniteDimensional ℝ Φ] (hK : ∀ m, Disjoint K (P.neckTerm m).support)
  (hKU : ∀ U : Set M, IsClopen U → U.Nonempty → (U ∩ interior K).Nonempty)
  (hη : S.IsFormFamily K η) (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f)
include hK hKU hη hb hf

/-- The linearised problem at gauge transforms of a monopole. -/
private theorem HasNecks.exists_linearization_universal (hu : P.IsCentre u)
    (hx : ∃ x, u ∈ withLimits W.toEnd x)
    (hz : (P.universal b η f).IsSolution (l, u)) (hbl : b l.2 ≠ 0)
    (hfl : Surjective (fderiv ℝ f l.2)) (hv : S.theory.IsField v) (h : IsGaugeEquivalent T u v) :
    ∃ L₁, (P.universal b η f).IsLinearization (l, v) L₁ ∧
      (L₁ ∘L .inr ℝ (X × Λ) S.pairs.jets).IsFredholm ∧
      (∀ g : Lp PairSpace 2 T.volume,
        (∀ᵐ x ∂T.volume, (∀ i : Fin 3, (g x).fst i.succ = 0) ∧ (g x).snd = 0) →
          (g, 0) ∈ (L₁ ∘L .inr ℝ (X × Λ) S.pairs.jets).range) ∧
      ∀ L' V, (P.universal b η f).IsLinearization (l, u) L' → IsOntoOver L₁ V → IsOntoOver L' V :=
  (hP.exists_surjective_universal hN hM hK hKU hf hu hx.choose_spec hη hb (w := l.1) (l := l.2) hz
    hbl hfl).elim fun _ hL => ((isGaugeInvariant_universal hb hη.isForm hf).exists_isLinearization
      hz.isField hv h hL.1 hL.2.2.1 hL.2.2.2).imp fun _ h1 => ⟨h1.1, h1.2.1, h1.2.2.1,
        fun _ V hL' hV => hL.1.eq hL' ▸ h1.2.2.2 V hV⟩

variable {A : PairSpace →L[ℝ] (Fin 3 → ℝ) × ℍ[ℝ]}
  (hA : ∀ p, A p = 0 → (∀ i : Fin 3, p.fst i.succ = 0) ∧ p.snd = 0)
include hA

/-- The linearised problem at a monopole near another one. -/
private theorem HasNecks.exists_linearization_add {a' w : M → PairSpace} {J J' : S.pairs.secondJets}
    (ha' : S.pairs.IsSecondJet J'.1 a') (hw : S.pairs.IsSecondJet J.1 w)
    (hu : P.IsCentre (v + a')) (hx : ∃ x, v + a' ∈ withLimits W.toEnd x)
    (hz : (P.universal b η f).IsSolution (l', v + a'))
    (hbl : b l'.2 ≠ 0) (hfl : Surjective (fderiv ℝ f l'.2)) (hv : S.theory.IsField (v + a + w))
    (h : IsGaugeEquivalent T (v + a') (v + a + w)) :
    ∃ w L₁, S.pairs.IsSecondJet J.1 w ∧ (P.universal b η f).IsLinearization
      ((l, v + a) + (l' - l, fun x => S.theory.inclusion (w x))) L₁ ∧
        (L₁ ∘L .inr ℝ (X × Λ) S.pairs.jets).IsFredholm ∧
        (∀ f, (∀ᵐ p ∂T.volume, A (S.theory.inclusion (f p)) = 0) →
          (f, 0) ∈ (L₁ ∘L .inr ℝ (X × Λ) S.pairs.jets).range) ∧
        ∀ L' V, (P.universal b η f).IsLinearizationAt v (l', J') L' → IsOntoOver L₁ V →
          IsOntoOver L' V :=
  have h0 : (l, v + a) + (l' - l, w) = (l', v + a + w) := Prod.ext (add_sub_cancel _ _) rfl
  (hP.exists_linearization_universal hN hM hK hKU hη hb hf hu hx hz hbl hfl hv h).elim fun L₁ h1 =>
    ⟨w, L₁, hw, (congrArg (fun z => (P.universal b η f).IsLinearization z L₁) h0).mpr h1.1, h1.2.1,
      fun g hg => h1.2.2.1 g (hg.mono fun _ hp => hA _ hp), fun L' V hL' hV => hL'.elim fun _ h2 =>
        h1.2.2.2 L' V ((congrArg (fun w => (P.universal b η f).IsLinearization (l', v + w) L')
          (ha'.fst.section_eq h2.1.fst)).mpr h2.2) hV⟩

variable (hE : finrank ℝ E = 4)
include hE

/-- Monopoles near a given one correspond to small zeros of the slice map. -/
private theorem HasNecks.eventually_mem_universalSolutions {y : (X × Λ) × S.pairs.secondJets}
    (ha : S.pairs.IsSecondJet y.2.1 a) (hu : P.IsCentre (v + a))
    (hz : (P.universal b η f).IsSolution (y.1, v + a))
    {x : ∀ k, MonopoleFloer.Field (N k).Slice} (hx : ∀ k, (N k).IsGenerator (x k))
    (hva : IsAsymptotic W.toEnd (v + a) x)
    {Ψ : (X × Λ) × S.pairs.secondJets → S.targets.jets × Φ}
    (hΨ : (P.universal b η f).IsSecondSliceMap S.targets (y.1, v + a) Ψ) (hΨc : ContDiff ℝ ∞ Ψ)
    {O : Set S.pairs.secondJets} (hO : O ∈ 𝓝 0) :
    ∀ᶠ y' in 𝓝[universalSolutions P W η b f v] y, ∃ J ∈ O, Ψ (y'.1 - y.1, J) = 0 ∧
      ∃ w L₁, S.pairs.IsSecondJet J.1 w ∧ (P.universal b η f).IsLinearization
        ((y.1, v + a) + (y'.1 - y.1, fun x => S.theory.inclusion (w x))) L₁ ∧
          (L₁ ∘L .inr ℝ (X × Λ) S.pairs.jets).IsFredholm ∧
          (∀ f, (∀ᵐ p ∂T.volume, A (S.theory.inclusion (f p)) = 0) →
            (f, 0) ∈ (L₁ ∘L .inr ℝ (X × Λ) S.pairs.jets).range) ∧
          ∀ L' V, (P.universal b η f).IsLinearizationAt v y' L' → IsOntoOver L₁ V →
            IsOntoOver L' V :=
  have hQ : (P.addForm hb (hη.isForm y.1.1)).HasNecks W := hP.addForm hb (hη.isForm y.1.1)
  have hz' : ((P.addForm hb (hη.isForm y.1.1)).problem fun l _ => f l).IsSolution (y.1.2, v + a) :=
    ⟨hz.isField, (universal_equation hb _ y.1.2 (v + a)).symm.trans hz.equation_eq_zero,
      hz.condition_eq_zero⟩
  (Metric.mem_nhds_iff.1 hO).elim fun _ hε => (hQ.exists_hasPhaseGap hN hM hz'
    (hva.exists_mem_withLimits W.isEndSystem hx)).elim fun _ hC =>
    eventually_nhdsWithin_iff.2 ((hP.hasEnds.eventually_exists_universal hb hη.isForm
      hE W.isEndSystem hf (fun k => (hx k).smooth) ha hva hu hz.equation_eq_zero hC
      hu.isBounded_gradient_snd hΨ hΨc hε.1).mono fun _ h1 hy' => hy'.2.2.elim fun a' h2 =>
        (h1 a' h2.1 h2.2.2.1).imp fun _ h3 => ⟨hε.2 (mem_ball_zero_iff.2 h3.1), h3.2.1,
          h3.2.2.elim fun _ h4 =>
          have h5 := hu.isBounded.add h4.2.1
          hP.exists_linearization_add hN hM hK hKU hη hb hf hA h2.1 h4.1 h2.2.1
            (h2.2.2.2.elim fun _ hx => hx.2.exists_mem_withLimits W.isEndSystem hx.1) h2.2.2.1 hy'.1
            hy'.2.1 ⟨h5.isSmooth, h5.exists_bound.imp fun _ hC x => (hC x).1⟩ h4.2.2⟩)

omit hA in
/-- **Charts with self-dual forms as parameters.** -/
theorem HasNecks.isTransverse_universal (v : M → PairSpace) (k : ℕ) :
    (P.universal b η f).IsTransverse v S.targets k (universalSolutions P W η b f v) := fun y hy =>
  have hG : MetricFrame.IsSmoothFamily (P.universal b η f).metric :=
    P.isSmoothFamily_metric.comp (φ := Prod.snd) contDiff_snd
  have hk : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ∞ := mod_cast le_top
  hy.2.2.elim fun a h => h.2.2.2.elim fun _ hx => W.isEndSystem.exists_isSobolevPiece_univ.elim
    fun _ hC => (h.2.1.exists_isSecondSliceMap hη hb hf hC h.2.2.1.equation_eq_zero).elim
      fun Ψ hΨ => (hP.exists_surjective_universal hN hM hK hKU hf h.2.1
        (hx.2.exists_mem_withLimits W.isEndSystem hx.1).choose_spec hη hb (w := y.1.1) (l := y.1.2)
        h.2.2.1 hy.1 hy.2.1).elim fun L hL => exists_apply_eq_zero_iff.elim fun A hA =>
          ⟨L, Ψ, ⟨a, h.1, hL.1⟩, hL.2.1, hΨ.1.isRestrictedChart
            (hasContinuousFixing hG h.2.1.isSmooth) (hΨ.2.of_le hk) hL.1 hL.2.2.1
              (h.2.1.exists_toJet_eq_universal hη hb W hL.1) (π := A)
                (fun _ _ _ _ => (hA _).2 ⟨fun _ => rfl, rfl⟩) fun _ hO =>
                  hP.eventually_mem_universalSolutions hN hM hK hKU hη hb hf
                    (fun p => (hA p).1) hE h.1 h.2.1 h.2.2.1 hx.1 hx.2 hΨ.1 hΨ.2 hO⟩

end FurtherProofs.MonopoleKnot.SpincBundle.Family
