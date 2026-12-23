/-
Continuation maps of isomorphic spin-c structures.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Signs

/-!
# Continuation maps of isomorphic spin-c structures

An isomorphism of spin-c structures over two four-manifolds with the same ends carries monopoles to
monopoles.  So the continuation maps agree up to one sign for all metrics and perturbations.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.HasSign`: such a sign.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.IsFlat.exists_hasSign_isMultiple`: the sign is
  that of all corresponding operators with limits.
* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.IsFlat.exists_hasSign`
-/

open scoped ContDiff
open Set Manifold MeasureTheory
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {N N' : CountedDatum} {W : S.Continuation N N'}

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [MeasurableSpace M'] [BorelSpace M'] [BoundarylessManifold I' M']
  [T2Space M'] [SigmaCompactSpace M'] {T' : MetricFrame I' M' 4} {S' : SpincBundle T'}
  {F : S'.Transport S} {W' : S'.Continuation N N'}
  {η : ∀ k, (Continuation.slices N N' k).Slice → Circle}

/-- The continuation maps of equations which correspond to each other agree up to the sign `ε`. -/
def Transport.HasSign (F : S'.Transport S) (W' : S'.Continuation N N') (W : S.Continuation N N')
    (ε : ℤˣ) : Prop :=
  ∀ ⦃P' : S'.Family Unit⦄ ⦃P : S.Family Unit⦄ (hP' : P'.IsCylindrical W') (hP : P.IsCylindrical W),
    F.Carries P' P → Continuation.map W' hP' = ε • Continuation.map W hP

/-- The other metric. -/
def Transport.IsFlat.otherMetric (h : F.IsFlat W' W η) : T.Metric :=
  ⟨F.metric, h.posDef, F.core, F.isCompact_core, fun _ => F.metric_eq_one⟩

open Continuation in
/-- **The continuation maps of isomorphic spin-c structures** agree up to the sign by which signs in
normal form differ at all limits. -/
theorem Transport.IsFlat.exists_hasSign_isMultiple (h : F.IsFlat W' W η) {ρ o ρ' o'}
    {σ : W.NormalSigns (fun _ => 0) parity (endSigns N N') ρ o}
    (hσ : W.signs = (σ.areClassSigns isRegular_slices (orientations N N') parity_eq).signSystem
      isRegular_slices)
    {σ' : W'.NormalSigns (fun _ => 0) parity (endSigns N N') ρ' o'}
    (hσ' : W'.signs = (σ'.areClassSigns isRegular_slices (orientations N N') parity_eq).signSystem
      isRegular_slices) :
    ∃ ε : ℤˣ, F.HasSign W' W ε ∧ ∃ (a : S.pairs.jets ≃L[ℝ] S'.pairs.jets)
      (b : Lp PairSpace 2 T.volume ≃L[ℝ] Lp PairSpace 2 T'.volume),
      (∀ J w, S'.pairs.IsJet (a J).1 (fun x => F.linear x (w (F.map x))) ↔ S.pairs.IsJet J.1 w) ∧
      (∀ f, ∀ᵐ x ∂T'.volume, b f x = F.value x (f (F.map x))) ∧
      ∀ x, IsMultiple ε (W.operators x h.otherMetric) (σ.sign x h.otherMetric)
        ((σ'.sign (fun k => h.turn k • x k) 1).carried a.symm b.symm) := by
  let G := h.otherMetric
  have ha := F.exists_jets.choose_spec
  have hb := F.exists_values.choose_spec
  have h0 : (-1 : ℝ) * -1 = 1 := by norm_num
  -- corresponding operators have the same parity
  have h1 (x : ∀ k, (slices N N' k).Label) :
      σ'.parity (fun k => h.turn k • x k) = σ.parity x := by
    obtain ⟨_, _, K, hK, i⟩ :=
      ((σ.areCoherent.orientsMoving x).isOperatorClass G).exists_isInvertible
    have h1 : corner (carried F.exists_jets.choose F.exists_values.choose K) ∈
        W'.operators (fun k => h.turn k • x k) 1 := by
      rw [corner_carried]
      exact h.comp_comp_mem_operators ha hb rfl hK
    exact (σ'.hasParity _ 1 h1 (isInvertible_carried i)).symm.trans (σ.hasParity x G hK i)
  obtain ⟨c, hc, h2⟩ := h.exists_isMultiple (G := G) isRegular_slices ha hb σ.areCoherent
    σ'.areCoherent
    (fun k => SliceDatum.orients_endSigns ((endSigns N N' k).isNormalLine h0) (W.sign_mul_self k))
    (fun k => SliceDatum.isMultiple_endSigns ((endSigns N N' k).isNormalLine h0)
      (W.sign_mul_self k)) (fun _ _ _ => endSign_mul_self _ _ _)
    (fun _ _ _ => by simp only [endSign, SliceDatum.Label.degree_smul, h1]) rfl
  refine ⟨⟨c, c, hc, hc⟩, fun P' P hP' hP h3 => ?_, _, _, ha, hb, h2⟩
  have h4 (x) : W'.signs.number hP' univ x = c * W.signs.number hP univ x := by
    refine h.number_eq h3 ((W'.signs.isCoherent hP').isInvariant x) ?_
    rw [hσ, hσ']
    refine h.isTurned_signs
      (σ.areClassSigns isRegular_slices (orientations N N') parity_eq)
      (σ'.areClassSigns isRegular_slices (orientations N N') parity_eq)
      isRegular_slices hP hP' h3 (fun B l => ?_) x
    have h5 : hP.metricAt l = G := by
      rw [MetricFrame.Metric.mk.injEq]
      exact h3.metric_eq l
    exact h5 ▸ h2 _
  have := N'.isRegular.finite_criticalClass
  refine Finsupp.lhom_ext fun a n => Finsupp.ext fun b => (mapOfMatrix_single_apply ..).trans ?_
  refine Eq.trans ?_ (congrArg (c * ·) (mapOfMatrix_single_apply ..).symm)
  exact (congrArg (n * ·) (h4 _)).trans (mul_left_comm ..)

/-- The continuation maps of isomorphic spin-c structures agree up to a sign. -/
theorem Transport.IsFlat.exists_hasSign (h : F.IsFlat W' W η) : ∃ ε, F.HasSign W' W ε := by
  obtain ⟨_, _, _, hσ⟩ := W.exists_signs_eq
  obtain ⟨_, _, _, hσ'⟩ := W'.exists_signs_eq
  exact (h.exists_hasSign_isMultiple hσ hσ').imp fun _ h => h.1

end FurtherProofs.MonopoleKnot.SpincBundle
