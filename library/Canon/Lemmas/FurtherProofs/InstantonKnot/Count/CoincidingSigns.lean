/-
The signs of linearised equations for families which agree at connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Coincidence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.PathEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Comparable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ConstantOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FieldFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends

/-!
# Signs of families which agree at connections

Only the terms at connections matter for the linearised equations.  So a system of signs gives the
same signs for two families where these agree at connections.

## Main results

* `FurtherProofs.InstantonKnot.Family.CoincidesAt.operator_eq`: the linearised equations.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.SignSystem.sign_eq_of_coincidesAt`: **the
  signs**.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.SignSystem.number_eq_of_coincidesAt`: the
  numbers of solutions.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- **The linearised equations** of families which agree at connections. -/
theorem Family.CoincidesAt.operator_eq {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']
    {P : Family F Λ} {P' : Family F Λ'} {l : Λ} {l' : Λ'} (h : P.CoincidesAt l P' l') {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) (A : M → FormSpace) :
    P.operator l A = P'.operator l' A := by
  by_cases hA : F.theory.IsField A
  swap
  · exact (if_neg hA).trans (if_neg hA).symm
  obtain ⟨L, hL, h1⟩ := P.exists_operator_eq l hA hC
  obtain ⟨L', hL', h1'⟩ := P'.exists_operator_eq l' hA hC
  refine ContinuousLinearMap.ext fun J => MetricBundle.jets_induction (P := fun J =>
    P.operator l A J = P'.operator l' A J) (isClosed_eq (ContinuousLinearMap.continuous _)
      (ContinuousLinearMap.continuous _)) (fun J w _ hJ => ?_) J
  rw [h1, h1']
  refine Lp.ext ?_
  filter_upwards [(hL 0 J w hJ).1, (hL' 0 J w hJ).1] with x h2 h3
  refine F.theory.inclusion.injective
    (h2.unique (h3.congr_of_eventuallyEq (.of_forall fun s => ?_)))
  have h4 : F.IsConnection (A + s • fun x => toForm (w x)) :=
    hA.1.add ((QuaternionBundle.isConnection_toForm hJ.isSmooth).const_smul s)
  have h5 := h.2 _ h4
  simp [Problem.sliceEquation, Problem.equation, h.1, h5]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {Q : Perturbation F} {r : κ → ℕ}
  {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs}

/-- **The signs** of a system for two families which agree at connections. -/
theorem QuaternionBundle.Ends.SignSystem.sign_eq_of_coincidesAt (σ : W.SignSystem Q r d o₀)
    {Λ Λ' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] {P : Family F Λ}
    {P' : Family F Λ'} (hP : P.IsOver W Q) (hP' : P'.IsOver W Q) {l : Λ} {l' : Λ'}
    (h : P.CoincidesAt l P' l') {x : ∀ k, (N k).CriticalClass} {A : M → FormSpace}
    (hA : A ∈ W.withLimits x) {p q : ℕ} {S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)} (hS : corner S = P.operator l A)
    (hi : S.IsInvertible) :
    (σ.signs hP x).sign ⟨(l, A), hA⟩ S = (σ.signs hP' x).sign ⟨(l', A), hA⟩ S := by
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have e1 (t : ℝ) : (P.comp (contDiff_const (c := l))).AgreesAt t P l := P.agreesAt_comp _ t
  have e2 (t : ℝ) : (P'.comp (contDiff_const (c := l'))).AgreesAt t P' l' := P'.agreesAt_comp _ t
  obtain ⟨R, hR, hRP⟩ := Family.IsIn.exists_replaced (𝒟 := univ)
    ⟨hP.comp (contDiff_const (c := l)), fun _ => mem_univ _⟩
    ⟨hP'.comp (contDiff_const (c := l')), fun _ => mem_univ _⟩ (fun _ _ => mem_univ _)
    Real.smoothTransition.contDiff
    (fun t => ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩)
    fun t => .inr (.of_forall fun s => (e1 s).coincidesAt.trans (h.trans (e2 s).symm.coincidesAt))
  have h1 (t : ℝ) : R.operator t A = P.operator l A :=
    ((hRP t).1.trans (e1 t).coincidesAt).operator_eq (F.imaginaryForms.isEmbedded hC) A
  let f (t : ℝ) : T.FieldSpace {z : ℝ × (M → FormSpace) | z.2 ∈ W.withLimits x} := ⟨(t, A), hA⟩
  have hf : Continuous f := LipschitzWith.continuous (K := 1) fun t s => by
    rw [ENNReal.coe_one, one_mul]
    exact max_le le_rfl ((T.sectionDist_self A).trans_le zero_le)
  have h2 := (σ.signs hR.toIsOver x).sign_eq_of_eq hf h1 0 1 hS hi
  exact (σ.sign_eq hP hR.toIsOver (((hRP 0).2.1 Real.smoothTransition.zero).trans (e1 0)).symm x hA
    S).trans (h2.trans (σ.sign_eq hR.toIsOver hP'
      (((hRP 1).2.2 Real.smoothTransition.one).trans (e2 1)) x hA S))

/-- **The numbers of solutions** for two families which agree at connections. -/
theorem QuaternionBundle.Ends.SignSystem.number_eq_of_coincidesAt (σ : W.SignSystem Q r d o₀)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P P' : Family F Λ}
    (hP : P.IsOver W Q) (hP' : P'.IsOver W Q) (h : ∀ l, P'.CoincidesAt l P l) (U : Set Λ)
    (x : ∀ k, (N k).CriticalClass) : σ.number hP U x = σ.number hP' U x :=
  ((Family.coincides h).number_eq_mul (e := 1) fun z _ _ _ hS hi => by
    rw [Units.val_one, one_mul]
    exact (σ.sign_eq_of_coincidesAt hP' hP (h z.1.1) z.2 hS hi).symm).trans (one_mul _)

end FurtherProofs.InstantonKnot
