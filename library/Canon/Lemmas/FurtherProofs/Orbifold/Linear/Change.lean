/-
Operators of Dirac type for other metrics, on one space of sections over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Operator
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Rellich
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.JetMap
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.CompactBound

/-!
# Change of the metric over orbifolds

Let two metric bundles over one orbifold, for two Riemannian metrics, be isomorphic.  Then the
covariant derivatives correspond to each other by a field of linear maps, up to a term of order
zero.  So an operator of Dirac type for the second metric becomes an operator of first order on the
sections of the first bundle, up to a compact operator.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.IsChange`: isomorphic bundles for two metrics.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isCompactOperator_fieldMulL`: fields with compact
  support are compact terms.
* `FurtherProofs.Orbifold.MetricBundle.IsChange.exists_diracOperator_eq`: the operators of
  Dirac type for the second metric.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (exists_lpEquiv exists_lpMap)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (symbolMap symbolMap_apply)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [I.Boundaryless] [MeasurableSpace X]
  [BorelSpace X] {n : ℕ} {T T' : MetricFrame I X n} {K : Set X} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] {W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] in
/-- A smooth function with compact support which is one near a compact set. -/
theorem MetricFrame.exists_isBoundedCutoff [T2Space X] (T : MetricFrame I X n) (hK : IsCompact K) :
    ∃ θ : X → ℝ, T.IsBoundedCutoff θ ∧
      HasCompactSupport θ ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, θ y = 1 := by
  have : LocallyCompactSpace X := OrbifoldSpace.locallyCompactSpace_quotient I X
  obtain ⟨L, hL, hKL, -⟩ := exists_compact_between hK isOpen_univ (subset_univ K)
  obtain ⟨θ, hθ, hθ1, hθ0, -⟩ :=
    exists_isSmoothFunction_one_nhds I hK.isClosed hKL
  have hc : HasCompactSupport θ := HasCompactSupport.intro hL hθ0
  exact ⟨θ, MetricBundle.isBoundedCutoff_of_hasCompactSupport T hθ hc, hc,
    fun x hx => hθ1.filter_mono (nhds_le_nhdsSet hx)⟩

namespace MetricBundle

/-- **A bounded field with compact support is a compact term.** -/
theorem isCompactOperator_fieldMulL [FiniteDimensional ℝ V] [T2Space X]
    [CompleteSpace W] (F : MetricBundle T V) {β : X → V →L[ℝ] W}
    (hβ : MemLp β ∞ T.volume) (hK : IsCompact K) (h0 : ∀ x ∉ K, β x = 0) :
    IsCompactOperator (fieldMulL T.volume β hβ ∘L F.jetValue) := by
  obtain ⟨θ, hθ, hc, hθ1⟩ := T.exists_isBoundedCutoff hK
  refine (congrArg IsCompactOperator (funext fun J => Lp.ext ?_)).mp
    ((F.isCompactOperator_jetValue_jetSmul hθ hc).clm_comp (fieldMulL T.volume β hβ))
  refine (coeFn_fieldMulL hβ (F.jetValue (F.jetSmul hθ J))).trans
    (EventuallyEq.trans ?_ (coeFn_fieldMulL hβ (F.jetValue J)).symm)
  filter_upwards [coeFn_jetValue_jetSmul hθ J] with x hx
  by_cases hxK : x ∈ K
  · rw [hx, (hθ1 x hxK).self_of_nhds, one_smul]
  · rw [h0 x hxK, zero_apply, zero_apply]

/-- The bundles `F` and `F'` over an orbifold with two Riemannian metrics are isomorphic by the
fields `Y` and `Z`.  The covariant derivatives correspond by the field `P`, up to a term of order
zero which vanishes off `K`. -/
structure IsChange (F : MetricBundle T V) (F' : MetricBundle T' V') (Y : X → V →L[ℝ] V')
    (Z : X → V' →L[ℝ] V)
    (P : X → (PiLp 2 fun _ : Fin n => V) →L[ℝ] PiLp 2 fun _ : Fin n => V') (K : Set X) : Prop where
  exists_isJetField : ∃ C, IsJetField F F' Y C
  exists_isJetField_symm : ∃ C, IsJetField F' F Z C
  left_inv (x : X) (p : V) : Z x (Y x p) = p
  right_inv (x : X) (p : V') : Y x (Z x p) = p
  stronglyMeasurable : StronglyMeasurable P
  exists_norm_le : ∃ C : ℝ≥0, ∀ x, ‖P x‖ ≤ C
  exists_gradient_eq : ∃ Q : X → V →L[ℝ] PiLp 2 fun _ : Fin n => V', StronglyMeasurable Q ∧
    (∃ C : ℝ≥0, ∀ x, ‖Q x‖ ≤ C) ∧ (∀ x ∉ K, Q x = 0) ∧ ∀ u x, F.IsSmooth u →
      F'.gradient (fun y => Y y (u y)) x = P x (F.gradient u x) + Q x (u x)

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] [T2Space X] {F : MetricBundle T V}
  {F' : MetricBundle T' V'} {Y : X → V →L[ℝ] V'} {Z : X → V' →L[ℝ] V}
  {P : X → (PiLp 2 fun _ : Fin n => V) →L[ℝ] PiLp 2 fun _ : Fin n => V'}

omit [T2Space X] [I.Boundaryless] in
/-- The covariant derivatives of sections of class `L²_1` which correspond to each other. -/
private theorem coeFn_jetGradient_of {C B B' : ℝ≥0} (hν : T'.volume ≤ (C : ℝ≥0∞) • T.volume)
    (hC : 1 ≤ C) (hP : StronglyMeasurable P) (hB : ∀ x, ‖P x‖ ≤ B)
    {Q : X → V →L[ℝ] PiLp 2 fun _ : Fin n => V'} (hQ : StronglyMeasurable Q)
    (hB' : ∀ x, ‖Q x‖ ≤ B') (hd : ∀ u x, F.IsSmooth u →
      F'.gradient (fun y => Y y (u y)) x = P x (F.gradient u x) + Q x (u x))
    {Φ : F.jets →L[ℝ] F'.jets}
    (hΦ : ∀ (J : F.jets) (w : X → V), F.IsJet J.1 w → F'.IsJet (Φ J).1 fun x => Y x (w x))
    (J : F.jets) : F'.jetGradient (Φ J) =ᵐ[T'.volume]
      fun x => P x (F.jetGradient J x) + Q x (F.jetValue J x) := by
  have hac : T'.volume ≪ T.volume := Measure.absolutelyContinuous_of_le_smul hν
  obtain ⟨p, -, hp⟩ := exists_lpMap hν hC hP.aestronglyMeasurable hB
  obtain ⟨q, -, hq⟩ := exists_lpMap hν hC hQ.aestronglyMeasurable hB'
  have h1 (J : F.jets) : (p (F.jetGradient J) + q (F.jetValue J) : Lp _ 2 T'.volume) =ᵐ[T'.volume]
      fun x => P x (F.jetGradient J x) + Q x (F.jetValue J x) :=
    (Lp.coeFn_add _ _).trans ((hp _).add (hq _))
  suffices h2 : F'.jetGradient (Φ J) = p (F.jetGradient J) + q (F.jetValue J) by
    rw [h2]
    exact h1 J
  refine jets_induction (P := fun J => F'.jetGradient (Φ J) =
    p (F.jetGradient J) + q (F.jetValue J)) (isClosed_eq
      (F'.jetGradient.continuous.comp Φ.continuous)
      ((p.continuous.comp F.jetGradient.continuous).add
        (q.continuous.comp F.jetValue.continuous))) (fun J w _ hJ => Lp.ext ?_) J
  refine EventuallyEq.trans ?_ (h1 J).symm
  have h4 : F.jetGradient J =ᵐ[T.volume] F.gradient w := hJ.snd_ae_eq
  have h5 : F.jetValue J =ᵐ[T.volume] w := hJ.fst_ae_eq
  filter_upwards [(hΦ J w hJ).snd_ae_eq, hac.ae_le h4, hac.ae_le h5] with x e1 e5 e6
  rw [e5, e6, ← hd w x hJ.isSmooth]
  exact e1

omit [T2Space X] [I.Boundaryless] in
/-- An operator of Dirac type at sections which correspond to each other. -/
private theorem diracOperator_eq_of (hac : T'.volume ≪ T.volume) {γ : Fin n → V' →L[ℝ] W}
    {A : X → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W} (hA : MemLp A ∞ T.volume)
    (hA' : ∀ x a, A x a = symbolMap γ (P x a)) {Q : X → V →L[ℝ] PiLp 2 fun _ : Fin n => V'}
    (hβ : MemLp (fun x => symbolMap γ ∘L Q x) ∞ T.volume)
    {ι : Lp W 2 T.volume ≃L[ℝ] Lp W 2 T'.volume} (hι : ∀ f, ι f =ᵐ[T'.volume] f)
    {J : F.jets} {J' : F'.jets} (h : F'.jetGradient J' =ᵐ[T'.volume]
      fun x => P x (F.jetGradient J x) + Q x (F.jetValue J x)) : F'.diracOperator γ 0 J' =
        ι (fieldMulL T.volume A hA (F.jetGradient J) + fieldMulL T.volume _ hβ (F.jetValue J)) := by
  refine Lp.ext ((coeFn_diracOperator_zero J').trans (EventuallyEq.trans ?_ (hι _).symm))
  filter_upwards [h, hac.ae_le (Lp.coeFn_add (fieldMulL T.volume A hA (F.jetGradient J))
      (fieldMulL T.volume _ hβ (F.jetValue J))),
    hac.ae_le (coeFn_fieldMulL hA (F.jetGradient J)),
    hac.ae_le (coeFn_fieldMulL hβ (F.jetValue J))] with x e2 e4 e5 e6
  rw [← symbolMap_apply, e4, Pi.add_apply, e5, e6, hA', e2, map_add]
  rfl

namespace IsChange

variable (h : IsChange F F' Y Z P K)
include h

/-- The sections of class `L²_1` for both metrics. -/
private theorem exists_jetEquiv : ∃ (Φ : F.jets ≃L[ℝ] F'.jets)
    (Q : X → V →L[ℝ] PiLp 2 fun _ : Fin n => V'), StronglyMeasurable Q ∧
      (∃ C : ℝ≥0, ∀ x, ‖Q x‖ ≤ C) ∧ (∀ x ∉ K, Q x = 0) ∧
      (∀ (J : F.jets) (w : X → V), F.IsJet J.1 w → F'.IsJet (Φ J).1 fun x => Y x (w x)) ∧
      (∀ J, F'.jetValue (Φ J) =ᵐ[T'.volume] fun x => Y x (F.jetValue J x)) ∧
      ∀ J, F'.jetGradient (Φ J) =ᵐ[T'.volume]
        fun x => P x (F.jetGradient J x) + Q x (F.jetValue J x) := by
  obtain ⟨C, hY⟩ := h.exists_isJetField
  obtain ⟨C', hZ⟩ := h.exists_isJetField_symm
  obtain ⟨Φ, -, -, h1, -, h2⟩ := hY.exists_jetEquiv hZ h.left_inv h.right_inv
  obtain ⟨Q, hQ, ⟨B, hB⟩, hQ0, hQ'⟩ := h.exists_gradient_eq
  obtain ⟨B', hB'⟩ := h.exists_norm_le
  exact ⟨Φ, Q, hQ, ⟨B, hB⟩, hQ0, h1, h2, coeFn_jetGradient_of hY.volume_le hY.one_le
    h.stronglyMeasurable hB' hQ hB hQ' (Φ := Φ) h1⟩

/-- **The operators of Dirac type for the second metric** as operators on the sections of the first
bundle. -/
theorem exists_diracOperator_eq [CompleteSpace W] (hK : IsCompact K)
    (γ : Fin n → V' →L[ℝ] W) {A : X → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W}
    (hA : MemLp A ∞ T.volume) (hA' : ∀ x a, A x a = symbolMap γ (P x a)) :
    ∃ (Φ : F.jets ≃L[ℝ] F'.jets) (ι : Lp W 2 T.volume ≃L[ℝ] Lp W 2 T'.volume)
      (R : F.jets →L[ℝ] Lp W 2 T.volume), IsCompactOperator R ∧
      (∀ (J : F.jets) (w : X → V), F.IsJet J.1 w → F'.IsJet (Φ J).1 fun x => Y x (w x)) ∧
      (∀ J, F'.jetValue (Φ J) =ᵐ[T'.volume] fun x => Y x (F.jetValue J x)) ∧
      (∀ f, ι f =ᵐ[T'.volume] f) ∧ ∀ J, F'.diracOperator γ 0 (Φ J) =
        ι (fieldMulL T.volume A hA (F.jetGradient J) + R J) := by
  obtain ⟨C, hY⟩ := h.exists_isJetField
  obtain ⟨C', hZ⟩ := h.exists_isJetField_symm
  obtain ⟨Φ, Q, hQ, ⟨B, hB⟩, hQ0, h1, h2, h3⟩ := h.exists_jetEquiv
  obtain ⟨ι, hι⟩ := exists_lpEquiv (W := W) hY.volume_le hY.one_le hZ.volume_le hZ.one_le
  have hβ : MemLp (fun x => symbolMap γ ∘L Q x) ∞ T.volume :=
    memLp_top_of_bound ((ContinuousLinearMap.compL ℝ V _ W (symbolMap γ)).continuous
      |>.comp_stronglyMeasurable hQ).aestronglyMeasurable (‖symbolMap γ‖ * B)
        (ae_of_all _ fun x =>
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact hB x))
  exact ⟨Φ, ι, fieldMulL T.volume _ hβ ∘L F.jetValue, F.isCompactOperator_fieldMulL hβ hK
    fun x hx => by rw [hQ0 x hx, ContinuousLinearMap.comp_zero], h1, h2, hι, fun J =>
      diracOperator_eq_of hY.absolutelyContinuous hA hA' hβ hι (h3 J)⟩

end IsChange

end MetricBundle

end FurtherProofs.Orbifold
