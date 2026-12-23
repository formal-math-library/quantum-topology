/-
The sign of an equivalence of bundles over closed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.NearOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Transfer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Vanishing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.KernelFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Linearization
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TurnAlong
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Orientations

/-!
# The sign of an equivalence over closed manifolds

Let two closed four-manifolds with perturbed equations correspond under an equivalence of bundles.
Any two connections are joined by a line.  So the equivalence turns orientations of the linearised
equations by the same sign at all connections.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.isFredholm_fieldOperator`: the linearised equations.
* `FurtherProofs.InstantonKnot.Perturbation.exists_isTurned`: two orientations differ by one sign.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsEquivalence.IsImage.exists_isTurned`: **one sign
  for all connections**.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {P : Perturbation F} {A : M → FormSpace} {C : ℝ≥0}

/-- Lines of connections are continuous. -/
private theorem continuous_line {K : Set (Unit × (M → FormSpace))} {a : M → FormSpace}
    (ha : F.forms.IsSmooth a) {f : ℝ → T.FieldSpace K} (hf : ∀ t, (f t).1.2 = A + t • a) :
    Continuous f := by
  have h2 (p : ℝ≥0∞) : MemLp a p T.volume := ha.memLp p (.of_compactSpace _)
  let c := max (eLpNorm a 2 T.volume) (eLpNorm a 4 T.volume)
  have hc : c ≠ ⊤ := (max_lt (h2 2).2 (h2 4).2).ne
  refine LipschitzWith.continuous (K := c.toNNReal) fun t s => ?_
  have e1 : (fun x => (f t).1.2 x - (f s).1.2 x) = (t - s) • a := by
    rw [hf, hf]
    exact funext fun x => by simp [sub_smul]
  refine max_le ((edist_self _).trans_le zero_le) ?_
  rw [MetricFrame.sectionDist_eq (e1 ▸ ((h2 2).const_smul _).1), e1, eLpNorm_const_smul,
    eLpNorm_const_smul, ← mul_max, edist_eq_enorm_sub, ENNReal.coe_toNNReal hc, mul_comm]

namespace Perturbation

omit [CompactSpace M] in
/-- The linearised equation is the derivative of the equation on forms of class `L²_1`. -/
theorem fieldOperator_eq_sliceDeriv [SigmaCompactSpace M] (hA : F.theory.IsField A)
    (hC : F.imaginaryForms.IsEmbedded C) :
    P.problem.fieldOperator ((), A) = P.sliceDeriv hA.1 hA.2 hC 0 := by
  obtain ⟨L, hL⟩ := (P.family Unit).exists_isLinearization (z := ((), A))
    (F.theory.isCondition_of_contDiff (contDiff_const (c := ()))) hA hC
  rw [Problem.IsLinearization.fieldOperator_eq (P := P.problem) hL hA]
  exact ContinuousLinearMap.ext fun J => congrArg Prod.fst
    (linearization_apply hL hA.1 hA.2 hC ((), J))

/-- **The linearised equation over a closed manifold** is a Fredholm operator. -/
theorem isFredholm_fieldOperator (hA : F.theory.IsField A) (hC : F.imaginaryForms.IsEmbedded C) :
    IsFredholm (P.problem.fieldOperator ((), A)) := by
  have h0 : IsFredholm (F.deformationOperator hA.1 hA.2) :=
    (F.isParallelSymbol_imaginarySymbol.isFredholm_of_compactSpace
      isDiracSymbol_imaginarySymbol _).1
  have h1 : P.HasCompactDomain := ⟨univ, isCompact_univ, fun f h hf =>
    congrArg P.majorant.toFun ((eqOn_univ f h).1 hf)⟩
  have h2 : P.sliceDeriv hA.1 hA.2 hC 0 = F.deformationOperator hA.1 hA.2 + P.jetDeriv hA.1 hC 0 :=
    ContinuousLinearMap.ext fun J => by simp [sliceDeriv]
  rw [fieldOperator_eq_sliceDeriv hA hC, h2]
  exact (FloerAnalysis.isFredholm_add_compact h0 (h1.isCompactOperator_jetDeriv hA.1 hC)).1

/-- The linearised equation is continuous along lines of connections. -/
private theorem continuous_fieldOperator (hA : F.IsConnection A)
    (hC : F.imaginaryForms.IsEmbedded C) :
    Continuous fun t : ℝ => P.problem.fieldOperator ((), t • A) := by
  have hf (t : ℝ) : F.theory.IsField (t • A) := ⟨hA.const_smul t,
    (isCompact_range (hA.const_smul t).1.continuous_norm).bddAbove.imp fun _ h x => h ⟨x, rfl⟩⟩
  have h4 : MemLp A 4 T.volume := hA.1.memLp 4 (.of_compactSpace _)
  let c := (eLpNorm A 4 T.volume).toNNReal
  suffices h : LipschitzWith (P.linearBound C * c) fun t : ℝ =>
    P.problem.fieldOperator ((), t • A) from h.continuous
  refine LipschitzWith.of_dist_le_mul fun t s => ?_
  rw [dist_eq_norm, fieldOperator_eq_sliceDeriv (hf t) hC, fieldOperator_eq_sliceDeriv (hf s) hC]
  have e1 : (fun x => (t • A) x - (s • A) x) = (t - s) • A := funext fun x => by simp [sub_smul]
  refine (norm_sliceDeriv_sub_le_of_near (hf s).1 (hf t).1 (hf s).2 (hf t).2 hC
    (δ := ‖t - s‖₊ * c) ?_).trans_eq ?_
  · rw [e1, eLpNorm_const_smul, ENNReal.coe_mul, ENNReal.coe_toNNReal h4.2.ne]
    rfl
  · push_cast
    rw [dist_eq_norm]
    ring

/-- **Two orientations over a closed manifold** differ by one sign at all connections. -/
theorem exists_isTurned (hC : F.imaginaryForms.IsEmbedded C) {S : Set (M → FormSpace)}
    (hS : ∀ A, F.IsConnection A → A ∈ S) (o o' : (P.family Unit).Signs S) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ (A : M → FormSpace) (hA : A ∈ S), F.IsConnection A →
      o.IsTurned o' (⟨((), A), hA⟩ : T.FieldSpace {z : Unit × (M → FormSpace) | z.2 ∈ S})
        ⟨((), A), hA⟩ (.refl ℝ _) (.refl ℝ _) s := by
  have hf {A : M → FormSpace} (hA : F.IsConnection A) : F.theory.IsField A := ⟨hA,
    (isCompact_range hA.1.continuous_norm).bddAbove.imp fun _ h x => h ⟨x, rfl⟩⟩
  have h0 : F.IsConnection 0 := QuaternionBundle.isConnection_zero
  let z : T.FieldSpace {z : Unit × (M → FormSpace) | z.2 ∈ S} := ⟨((), 0), hS 0 h0⟩
  obtain ⟨s, hs, ht⟩ := Orientation.exists_isTurned o o' (z := z) (z' := z) (a := .refl ℝ _)
    (b := .refl ℝ _) (fun _ => rfl) (isFredholm_fieldOperator (hf h0) hC)
  refine ⟨s, hs, fun A hA hAc => ?_⟩
  have hAt (t : ℝ) : F.IsConnection (t • A) := hAc.const_smul t
  let f (t : ℝ) : T.FieldSpace {z : Unit × (M → FormSpace) | z.2 ∈ S} := ⟨((), t • A), hS _ (hAt t)⟩
  have hf1 : Continuous f := continuous_line hAc.1 fun t => (zero_add (t • A)).symm
  have h2 := continuous_fieldOperator (P := P) hAc hC
  have h5 {t : ℝ} {y : T.FieldSpace _} (hy : f t = y) : (o.comap hf1).IsTurned (o'.comap hf1) t t
      (.refl ℝ _) (.refl ℝ _) s ↔ o.IsTurned o' y y (.refl ℝ _) (.refl ℝ _) s := by
    subst hy
    exact ⟨fun h => ⟨h.apply_eq, h.sign_carried⟩, fun h => ⟨h.apply_eq, h.sign_carried⟩⟩
  exact (h5 (y := ⟨((), A), hA⟩) (Subtype.ext (Prod.ext rfl (one_smul ℝ A)))).1
    (((h5 (y := z) (Subtype.ext (Prod.ext rfl (zero_smul ℝ A)))).2 ht).of_preconnectedSpace
      (b := fun _ => .refl ℝ _) h2 h2 (fun t => isFredholm_fieldOperator (hf (hAt t)) hC)
        (fun _ => continuous_const) (fun _ _ => rfl) 1)

end Perturbation

namespace QuaternionBundle.IsEquivalence

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [I'.Boundaryless] [T2Space N]
  [CompactSpace N] {T' : MetricFrame I' N 4} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}
  {h : F'.IsEquivalence F j U K} {P' : Perturbation F'} (hP : h.IsImage P.problem P'.problem)
  (hc : ∀ y, Continuous fun l => (P.problem.metric l).toFun y)
  (hc' : ∀ x, Continuous fun l => (P'.problem.metric l).toFun x) {S : Set (M → FormSpace)}
  {S' : Set (N → FormSpace)} (o : (P.family Unit).Signs S) (o' : (P'.family Unit).Signs S')

/-- **An equivalence over closed manifolds turns orientations by one sign** at all connections. -/
theorem IsImage.exists_isTurned (hC : F.imaginaryForms.IsEmbedded C)
    (hS : ∀ A, F.IsConnection A → A ∈ S) (hS' : ∀ A, F'.IsConnection A → A ∈ S') :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ (A : M → FormSpace) (hA : A ∈ S) (hA' : h.carry A ∈ S'),
      F.IsConnection A →
        o.IsTurned o' (⟨((), A), hA⟩ : T.FieldSpace {z : Unit × (M → FormSpace) | z.2 ∈ S})
          (⟨((), h.carry A), hA'⟩ : T'.FieldSpace {z : Unit × (N → FormSpace) | z.2 ∈ S'})
            (hP.transfer hc hc').jets ((hP.transfer hc hc').values ()) s := by
  have hf {A : M → FormSpace} (hA : F.IsConnection A) : F.theory.IsField A := ⟨hA,
    (isCompact_range hA.1.continuous_norm).bddAbove.imp fun _ h x => h ⟨x, rfl⟩⟩
  have h1 {A : M → FormSpace} (hA : F.IsConnection A) (J : F.imaginaryForms.jets) :
      P'.problem.fieldOperator ((), h.carry A) ((hP.transfer hc hc').jets J) =
        (hP.transfer hc hc').values () (P.problem.fieldOperator ((), A) J) :=
    (hP.transfer hc hc').fieldOperator_pairs (fun _ _ => rfl) (hf hA) J
  have h0 : F.IsConnection 0 := isConnection_zero
  let z : T.FieldSpace {z : Unit × (M → FormSpace) | z.2 ∈ S} := ⟨((), 0), hS 0 h0⟩
  let z' : T'.FieldSpace {z : Unit × (N → FormSpace) | z.2 ∈ S'} :=
    ⟨((), h.carry 0), hS' _ (h.isConnection_carry.2 h0)⟩
  obtain ⟨s, hs, ht⟩ := Orientation.exists_isTurned o o' (z := z) (z' := z') (h1 h0)
    (Perturbation.isFredholm_fieldOperator (hf h0) hC)
  refine ⟨s, hs, fun A hA hA' hAc => ?_⟩
  have hAt (t : ℝ) : F.IsConnection (t • A) := hAc.const_smul t
  let f (t : ℝ) : T.FieldSpace {z : Unit × (M → FormSpace) | z.2 ∈ S} := ⟨((), t • A), hS _ (hAt t)⟩
  let f' (t : ℝ) : T'.FieldSpace {z : Unit × (N → FormSpace) | z.2 ∈ S'} :=
    ⟨((), h.carry (t • A)), hS' _ (h.isConnection_carry.2 (hAt t))⟩
  have hf1 : Continuous f := continuous_line hAc.1 fun t => (zero_add (t • A)).symm
  have hf2 : Continuous f' := continuous_line (A := h.carry 0)
    ((h.isConnection_carry.2 hAc).sub (h.isConnection_carry.2 h0)).1 fun t => funext fun x => by
      simp [f', h.carry_apply, add_comm]
  have h2 := Perturbation.continuous_fieldOperator (P := P) hAc hC
  have h3 (t : ℝ) : P'.problem.fieldOperator ((), h.carry (t • A)) =
      ((hP.transfer hc hc').values () : _ →L[ℝ] _) ∘L P.problem.fieldOperator ((), t • A) ∘L
        ((hP.transfer hc hc').jets.symm : _ →L[ℝ] _) := ContinuousLinearMap.ext fun J => by
    have h4 := h1 (hAt t) ((hP.transfer hc hc').jets.symm J)
    rwa [ContinuousLinearEquiv.apply_symm_apply] at h4
  have h4 : Continuous fun t : ℝ => P'.problem.fieldOperator ((), h.carry (t • A)) := by
    simp only [h3]
    exact continuous_const.clm_comp (h2.clm_comp continuous_const)
  have h5 {t : ℝ} {y : T.FieldSpace _} {y' : T'.FieldSpace _} (hy : f t = y) (hy' : f' t = y') :
      (o.comap hf1).IsTurned (o'.comap hf2) t t (hP.transfer hc hc').jets
        ((hP.transfer hc hc').values ()) s ↔ o.IsTurned o' y y' (hP.transfer hc hc').jets
          ((hP.transfer hc hc').values ()) s := by
    subst hy hy'
    exact ⟨fun h => ⟨h.apply_eq, h.sign_carried⟩, fun h => ⟨h.apply_eq, h.sign_carried⟩⟩
  have h6 := (h5 (y := z) (y' := z') (Subtype.ext (Prod.ext rfl (zero_smul ℝ A)))
    (Subtype.ext (Prod.ext rfl (congrArg h.carry (zero_smul ℝ A))))).2 ht
  have h7 := h6.of_preconnectedSpace (b := fun _ => (hP.transfer hc hc').values ()) h2 h4
    (fun t => Perturbation.isFredholm_fieldOperator (hf (hAt t)) hC) (fun _ => continuous_const)
      (fun t => h1 (hAt t)) 1
  exact (h5 (y := ⟨((), A), hA⟩) (y' := ⟨((), h.carry A), hA'⟩)
    (Subtype.ext (Prod.ext rfl (one_smul ℝ A)))
      (Subtype.ext (Prod.ext rfl (congrArg h.carry (one_smul ℝ A))))).1 h7

end QuaternionBundle.IsEquivalence

end FurtherProofs.InstantonKnot
