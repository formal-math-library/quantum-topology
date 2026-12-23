/-
The linearised equations on the cylinder over an end as operators with slice terms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Constant
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PathLimit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PathEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FieldFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineOperators

/-!
# Linearised equations with given limits

On the cylinder over an end of a four-manifold the linearised equation along a path of connections
is an operator with a slice term: the part of order zero of the perturbed Hessians.  It tends to the
terms of the limits of the path.

## Main definitions

* `FurtherProofs.InstantonKnot.SliceTerm.limitTerm S hA`: the part of order zero of the Hessian.
* `FurtherProofs.InstantonKnot.QuaternionBundle.End.limitOperator e B`: the linearised equation at
  a constant connection.
* `FurtherProofs.InstantonKnot.QuaternionBundle.End.limitOperators e B C`: the operators with the
  limits of the equations at connections which tend to `B` and `C`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.operator_eq_limitOperator`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isInvertible_limitOperator`: constant
  connections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_operator_mem_limitOperators`:
  connections with given limits.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

set_option maxSynthPendingDepth 3

/-- A function which moves less than one with values between `0` and `1` is bounded. -/
private theorem exists_boundedContinuous {X : Type*} [SeminormedAddCommGroup X] {g : ℝ → X}
    {f : ℝ → ℝ} (hf : Continuous f) (hf' : ∀ t, f t ∈ Icc (0 : ℝ) 1) {D : ℝ}
    (h : ∀ s t, ‖g s - g t‖ ≤ D * |f s - f t|) : ∃ b : ℝ →ᵇ X, ∀ t, b t = g t := by
  refine ⟨.mkOfBound ⟨g, continuous_iff_continuousAt.2 fun s =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun t => h t s)
      (Continuous.tendsto' (by fun_prop) s 0 (by simp)))⟩ |D| fun s t => ?_, fun _ => rfl⟩
  refine (dist_eq_norm _ _).trans_le ((h s t).trans ((mul_le_mul_of_nonneg_right (le_abs_self D)
    (abs_nonneg _)).trans (mul_le_of_le_one_right (abs_nonneg D) (abs_le.2 ⟨?_, ?_⟩))))
  · linarith [(hf' s).1, (hf' t).2]
  · linarith [(hf' s).2, (hf' t).1]

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {A B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The part of order zero of the perturbed Hessian at a connection, on the square integrable
pairs. -/
def SliceTerm.limitTerm (S : SliceTerm F) (hA : F.IsConnection A) :
    Completion (SmoothSection F.imaginaryPairs) →L[ℝ] Completion (SmoothSection F.imaginaryPairs) :=
  (S.exists_coe_hessian_sub hA F.isConnection_zero).choose

theorem SliceTerm.limitTerm_coe (S : SliceTerm F) (hA : F.IsConnection A)
    (v : SmoothSection F.imaginaryPairs) : S.limitTerm hA v =
      ((S.hessian hA v - F.isParallelSymbol_imaginaryPairs.operator v :
        SmoothSection F.imaginaryPairs) : Completion (SmoothSection F.imaginaryPairs)) := by
  rw [← QuaternionBundle.hessian_eq_operator F.isConnection_zero.1]
  exact (S.exists_coe_hessian_sub hA F.isConnection_zero).choose_spec v

/-- Near connections have near terms. -/
private theorem SliceTerm.exists_norm_limitTerm_sub_le (S : SliceTerm F) : ∃ C : ℝ, 0 < C ∧
    ∀ {A B} (hA : F.IsConnection A) (hB : F.IsConnection B) {r : ℝ}, 0 ≤ r →
      (∀ x, ‖A x - B x‖ ≤ r) → ‖S.limitTerm hA - S.limitTerm hB‖ ≤ C * r := by
  obtain ⟨C, hC, h⟩ := S.exists_norm_hessian_sub_le
  refine ⟨C, hC, fun {A B} hA hB r hr hAB => ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    fun x => ?_⟩
  refine Completion.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun u => ?_
  rw [_root_.sub_apply, limitTerm_coe, limitTerm_coe, ← Completion.coe_sub, Completion.norm_coe,
    Completion.norm_coe, sub_sub_sub_cancel_right]
  exact h A B hA hB r hAB u

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace N] [BorelSpace N]
  [T2Space N] [CompactSpace N] in
/-- A path from one connection to another. -/
private theorem isConnectionPath_line (hA : F.IsConnection A) (hB : F.IsConnection B) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) : F.IsConnectionPath fun t => A + f t • (B - A) :=
  ⟨hA.path.isSmooth.add ((hB.sub hA).path.isSmooth.smul (hf.contMDiff.comp contMDiff_fst)),
    fun t => (hA.add ((hB.sub hA).const_smul (f t))).2⟩

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace N] [BorelSpace N]
  [T2Space N] in
/-- The path is bounded. -/
private theorem exists_norm_line_le (hA : F.IsConnection A) (hB : F.IsConnection B) {f : ℝ → ℝ}
    (hf : ∀ t, f t ∈ Icc (0 : ℝ) 1) :
    ∃ K, ∀ p, ‖pathForm (fun t => A + f t • (B - A)) p‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_range hA.1.continuous_norm).bddAbove
  obtain ⟨K', hK'⟩ := (isCompact_range (hB.sub hA).1.continuous_norm).bddAbove
  refine ⟨K + K', fun p => (norm_pathForm _ p).trans_le ((norm_add_le _ _).trans
    (add_le_add (hK ⟨p.2, rfl⟩) (le_trans ?_ (hK' ⟨p.2, rfl⟩))))⟩
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hf _).2

/-- The terms along the path. -/
private theorem SliceTerm.exists_limitTerm_line (S : SliceTerm F) (hA : F.IsConnection A)
    (hB : F.IsConnection B) {f : ℝ → ℝ} (hf : Continuous f) (hf' : ∀ t, f t ∈ Icc (0 : ℝ) 1)
    (h : ∀ t, F.IsConnection (A + f t • (B - A))) :
    ∃ b : ℝ →ᵇ Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
      Completion (SmoothSection F.imaginaryPairs), ∀ t, b t = S.limitTerm (h t) := by
  obtain ⟨K, hK⟩ := (isCompact_range (hB.sub hA).1.continuous_norm).bddAbove
  obtain ⟨D, hD, hS⟩ := S.exists_norm_limitTerm_sub_le
  refine exists_boundedContinuous hf hf' (D := D * |K|) fun s t => (hS (h s) (h t)
    (r := |K| * |f s - f t|) (by positivity) fun x => ?_).trans_eq (mul_assoc D |K| _).symm
  simp only [Pi.add_apply, Pi.smul_apply, add_sub_add_left_eq_sub, ← sub_smul]
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hK ⟨x, rfl⟩).trans (le_abs_self K)) (abs_nonneg _)

/-- An operator with a slice term on pairs of a function and a form on the slice. -/
theorem evolution_toPairJets {b : ℝ →ᵇ Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
      Completion (SmoothSection F.imaginaryPairs)}
    {L : Lp (ImaginaryForm 4) 2 T.cylinder.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.cylinder.volume}
    (h : ∀ f, toPairs T (L f) = F.imaginaryPairs.sliceTerm b (toPairs T f))
    (K : F.cylinder.imaginaryForms.jets) :
    F.imaginaryPairs.evolution (fun i => (hessianSymbol ℍ[ℝ] i).restrict
      (QuaternionBundle.hessianSymbol_mem i)) b (F.toPairJets K) =
        toPairs T (F.cylinder.imaginaryForms.diracOperator imaginarySymbol L K) := by
  refine Eq.symm ((congrArg (toPairs T) (MetricBundle.diracOperator_eq_add K)).trans
    ((map_add _ _ _).trans (congrArg₂ (· + ·) ?_ ((h _).trans (congrArg
      (F.imaginaryPairs.sliceTerm b) (QuaternionBundle.jetValue_toPairJets K).symm)))))
  exact IsParallel.compLpL_diracOperator (T := T.cylinder) (F := F.cylinder.imaginaryForms)
    (F' := F.imaginaryPairs.cylinder)
    (ρ := imaginaryPair.toContinuousLinearEquiv.toContinuousLinearMap)
    (σ := imaginaryPair.toContinuousLinearEquiv.toContinuousLinearMap)
    (Φ := F.toPairJets.toContinuousLinearMap) F.isParallel_imaginaryPair
    (fun i p => Fin.cases (congrArg imaginaryPair (imaginarySymbol_zero p))
      (fun i => imaginaryPair_imaginarySymbol i p) i)
    (fun _ _ => QuaternionBundle.isJet_toPairJets) K

end Slice

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The linearised equation on a cylinder, for one perturbation. -/
private theorem SliceDatum.operator_family (N : SliceDatum J) {A : ℝ × N.Slice → FormSpace}
    (hA : N.bundle.cylinder.IsConnection A) (hb : ∃ K, ∀ p, ‖A p‖ ≤ K) {C : ℝ≥0}
    (hC : N.bundle.cylinder.imaginaryForms.IsEmbedded C) (l : Λ) :
    (N.family Λ).operator l A = N.perturbation.sliceDeriv hA hb hC 0 := by
  obtain ⟨L, hL, e⟩ := (N.family Λ).exists_operator_eq l ⟨hA, hb⟩ hC
  exact ContinuousLinearMap.ext fun K => (e K).trans (Family.linearization_apply_zero
    (fun _ => rfl) (N.perturbation.family_term l).symm hA hL hb hC K)

namespace QuaternionBundle

section End

variable (e : F.End J)

/-- The linearised equation on the cylinder over an end, at the constant connection `B`. -/
def End.limitOperator (B : {B // e.term.IsCritical B}) : e.bundle.cylinder.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 e.toEnd.frame.cylinder.volume :=
  e.bundle.imaginaryPairs.lineOperator e.bundle.cylinder.imaginaryForms imaginarySymbol
    (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary))
    (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4)
    (.const ℝ (e.term.limitTerm B.2.1))

/-- The operators over the cylinder over an end whose limits are `B` and `C`. -/
def End.limitOperators (B C : {B // e.term.IsCritical B}) :
    Set (e.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 e.toEnd.frame.cylinder.volume) :=
  e.bundle.imaginaryPairs.lineOperators e.bundle.cylinder.imaginaryForms imaginarySymbol
    (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary))
    (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4)
    (e.term.limitTerm B.2.1) (e.term.limitTerm C.2.1)

end End

namespace Ends

variable (W : F.Ends N ε) (k : κ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The linearised equation along a path of connections on the slice. -/
private theorem operator_eq_lineOperator {a : ℝ → (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : (N k).bundle.IsConnectionPath a) (hb : ∃ K, ∀ p, ‖pathForm a p‖ ≤ K)
    {b : ℝ →ᵇ Completion (SmoothSection (N k).bundle.imaginaryPairs) →L[ℝ]
      Completion (SmoothSection (N k).bundle.imaginaryPairs)}
    (h : ∀ t, b t = (N k).term.limitTerm (ha.isConnection t)) (l : Λ) :
    ((N k).family Λ).operator l (pathForm a) =
      (W.toEnd k).bundle.imaginaryPairs.lineOperator (W.toEnd k).bundle.cylinder.imaginaryForms
        imaginarySymbol
        (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary))
        (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4)
        b := by
  obtain ⟨C₀, hC₀⟩ := (N k).frame.exists_isSobolevPiece_cylinder
  have hC := (N k).bundle.cylinder.imaginaryForms.isEmbedded hC₀
  have hA := ha.isConnection_pathForm
  rw [(N k).operator_family hA hb hC]
  refine ContinuousLinearMap.ext fun K => (toPairs (N k).frame).injective
    ((SliceTerm.toPairs_sliceDeriv ha hA (fun _ => rfl) (fun _ => rfl) hb hC
      (h0 := (N k).bundle.isConnection_zero.1) (fun t u => ?_) K).trans (evolution_toPairJets
        (fun f => (toPairs (N k).frame).apply_symm_apply _) K))
  rw [h, SliceTerm.limitTerm_coe, hessian_eq_operator]
  rfl

/-- **A constant connection** on the cylinder over an end. -/
theorem operator_eq_limitOperator (B : {B // (N k).term.IsCritical B}) (l : Λ) :
    ((N k).family Λ).operator l (fun p => liftForm (B.1 p.2)) = (W.toEnd k).limitOperator B :=
  W.operator_eq_lineOperator k B.2.1.path (SliceDatum.isField_constant B.2.1).2 (fun _ => rfl) l

theorem isInvertible_limitOperator (hN : (N k).term.IsRegular)
    (B : {B // (N k).term.IsCritical B}) : ((W.toEnd k).limitOperator B).IsInvertible := by
  obtain ⟨C₀, hC₀⟩ := (N k).frame.exists_isSobolevPiece_cylinder
  have hC := (N k).bundle.cylinder.imaginaryForms.isEmbedded hC₀
  obtain ⟨hA, hb⟩ := SliceDatum.isField_constant B.2.1
  rw [← W.operator_eq_limitOperator k B (0 : ℝ)]
  exact ((N k).operator_family hA hb hC (0 : ℝ)).symm ▸
    SliceDatum.isInvertible_sliceDeriv B.2.1 (hN B.1 B.2) hA hb (fun _ => rfl) hC

/-- **A connection** on the cylinder over an end with given limits. -/
theorem exists_operator_mem_limitOperators (B C : {B // (N k).term.IsCritical B}) :
    ∃ A : ℝ × (N k).Slice → FormSpace, (N k).bundle.cylinder.theory.IsField A ∧
      (∀ t y, ε k * t < -1 → A (t, y) = liftForm (B.1 y)) ∧
      (∀ t y, 1 < ε k * t → A (t, y) = liftForm (C.1 y)) ∧
      ∀ l : Λ, ((N k).family Λ).operator l A ∈ (W.toEnd k).limitOperators B C := by
  let f (t : ℝ) : ℝ := Real.smoothTransition ((ε k * t + 1) / 2)
  have hf : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hf' (t : ℝ) : f t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have ha := isConnectionPath_line B.2.1 C.2.1 hf
  have hb := exists_norm_line_le B.2.1 C.2.1 hf'
  obtain ⟨b, h⟩ := (N k).term.exists_limitTerm_line B.2.1 C.2.1 hf.continuous hf' ha.isConnection
  have h0 {t : ℝ} (ht : ε k * t < -1) : B.1 + f t • (C.1 - B.1) = B.1 := by
    simp only [f, Real.smoothTransition.zero_of_nonpos (by linarith : (ε k * t + 1) / 2 ≤ 0),
      zero_smul, add_zero]
  have h1 {t : ℝ} (ht : 1 < ε k * t) : B.1 + f t • (C.1 - B.1) = C.1 := by
    simp only [f, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ (ε k * t + 1) / 2),
      one_smul, add_sub_cancel]
  have h2 {A A' : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : (N k).bundle.IsConnection A)
      (hA' : (N k).bundle.IsConnection A') (e : A = A') :
      (N k).term.limitTerm hA' = (N k).term.limitTerm hA := by
    subst e
    rfl
  have h3 (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, W.sign_mul_self k, one_mul]
  refine ⟨_, ⟨ha.isConnection_pathForm, hb⟩,
    fun t y ht => congrArg liftForm (congrFun (h0 ht) y),
    fun t y ht => congrArg liftForm (congrFun (h1 ht) y), fun l =>
      ⟨b, tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_,
        W.operator_eq_lineOperator k ha hb h l⟩⟩
  · filter_upwards [eventually_lt_atBot (-1)] with t ht
    exact (h2 _ B.2.1 (h0 ((h3 t).trans_lt ht))).trans (h _).symm
  · filter_upwards [eventually_gt_atTop 1] with t ht
    exact (h2 _ C.2.1 (h1 (ht.trans_eq (h3 t).symm))).trans (h _).symm

end Ends

end QuaternionBundle

end FurtherProofs.InstantonKnot
