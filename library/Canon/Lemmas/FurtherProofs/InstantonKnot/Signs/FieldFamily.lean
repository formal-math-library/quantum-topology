/-
The linearised equations of a family at all fields.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.NearOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FieldOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilyDeformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Fields

/-!
# The linearised equations of a family at all fields

In the direction of the fields the linearised equation of a family depends continuously on the
parameter.  For a given parameter it is continuous along the line between two connections whose
difference is bounded and square integrable, and it changes by a compact operator only.

## Main definition

* `FurtherProofs.InstantonKnot.Family.operator P l A`: the linearised equation.

## Main results

* `FurtherProofs.InstantonKnot.isCompactOperator_of_norm_le`: operators bounded by compact ones.
* `FurtherProofs.InstantonKnot.Family.continuous_operator`: other parameters.
* `FurtherProofs.InstantonKnot.Family.continuous_operator_line`: other connections.
* `FurtherProofs.InstantonKnot.Family.operator_sub_mem`: the difference.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace formBracket approximable)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **An operator which is bounded by a compact one** is compact. -/
theorem isCompactOperator_of_norm_le {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {A : X →L[ℝ] Y} {K : X →L[ℝ] Z} (hK : IsCompactOperator K) {c : ℝ}
    (h : ∀ x, ‖A x‖ ≤ c * ‖K x‖) : IsCompactOperator A := by
  refine (isCompactOperator_iff_isCompact_closure_image_ball A.toLinearMap
    (zero_lt_one (α := ℝ))).2 ((TotallyBounded.closure
      (Metric.totallyBounded_iff.2 fun ε hε => ?_)).isCompact_of_isClosed isClosed_closure)
  have hc : 0 < max c 1 := lt_max_of_lt_right one_pos
  obtain ⟨t, ht, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded
    ((hK.isCompact_closure_image_ball 1).totallyBounded.subset subset_closure) (ε / max c 1)
      (div_pos hε hc)
  choose! u hu hu' using fun z (hz : z ∈ t) => ht hz
  refine ⟨(fun z => A (u z)) '' t, hfin.image _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hcover ⟨x, hx, rfl⟩)
  refine mem_iUnion₂.2 ⟨_, ⟨z, hz, rfl⟩, ?_⟩
  have hxz := (dist_eq_norm (K x) z).symm.trans_lt hxz
  rw [← hu' z hz] at hxz
  have h1 := h (x - u z)
  rw [map_sub, map_sub] at h1
  refine (dist_eq_norm (A x) (A (u z))).trans_lt ?_
  exact (h1.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) (norm_nonneg _))).trans_lt
    ((lt_div_iff₀' hc).1 hxz)

namespace Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ} {l : Λ} {A B : M → FormSpace}
  {C : ℝ≥0}

/-- The linearised equation at the connection `A` in the direction of the fields. -/
def operator (P : Family F Λ) (l : Λ) (A : M → FormSpace) :
    F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume :=
  (P.problem fun _ _ => ()).fieldOperator (l, A)

/-- **The linearised equation exists**: it is a part of the linearised problem. -/
theorem exists_operator_eq (P : Family F Λ) (l : Λ) (hA : F.theory.IsField A)
    (hC : F.imaginaryForms.IsEmbedded C) :
    ∃ L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit,
      (P.problem fun _ _ => ()).IsLinearization (l, A) L ∧ ∀ J, P.operator l A J = (L (0, J)).1 := by
  obtain ⟨L, hL⟩ := exists_isLinearization (P := P) (z := (l, A))
    (F.theory.isCondition_of_contDiff (f := fun _ : Λ => ()) contDiff_const) hA hC
  exact ⟨L, hL, fun J => DFunLike.congr_fun (hL.fieldOperator_eq hA) J⟩

/-- The linearised equation in the direction of smooth forms. -/
private theorem represents_operator {Q : Perturbation F} (hQ : Q.toFun = P.term l)
    (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C)
    {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4} (hJ : F.imaginaryForms.IsJet J.1 w) :
    Represents (P.operator l A J)
      (((F.stretch (P.metric l)).deformation ((P.metric l).components A)
        ((P.metric l).components fun y => toForm (w y))) + Q.deriv A fun y => toForm (w y)) := by
  obtain ⟨L, hL, h⟩ := P.exists_operator_eq l ⟨hA, hb⟩ hC
  rw [h]
  exact toForm_linearization hQ hA hL hJ

omit [FiniteDimensional ℝ Λ] in
/-- The same for the metric of the manifold. -/
private theorem represents_sliceDeriv (Q : Perturbation F) (hA : F.IsConnection A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C) {J : F.imaginaryForms.jets}
    {w : M → ImaginaryForm 4} (hJ : F.imaginaryForms.IsJet J.1 w) :
    Represents (Q.sliceDeriv hA hb hC 0 J)
      ((F.deformation A fun y => toForm (w y)) + Q.deriv A fun y => toForm (w y)) := by
  have h2 : Q.sliceDeriv hA hb hC 0 J =
      F.deformationOperator hA hb J + Q.valueDeriv hA hC (F.imaginaryForms.jetValue J) := by
    rw [Perturbation.valueDeriv_jetValue]
    simp [Perturbation.sliceDeriv]
  rw [h2]
  exact .add (QuaternionBundle.toForm_deformationOperator hA hb hJ)
    (Perturbation.toForm_valueDeriv hA hC hJ)

/-- The part of the linearised equation which depends on the metric. -/
private theorem exists_metricPart (P : Family F Λ) (hA : F.IsConnection A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C) :
    ∃ B : Λ → F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume, Continuous B ∧
      ∀ l (Q : Perturbation F), Q.toFun = P.term l →
        P.operator l A = Q.sliceDeriv hA hb hC 0 + B l := by
  obtain ⟨B, hB, hB'⟩ := P.isSmoothFamily_metric.exists_contDiff_deformation P.isCompact_core
    (fun l _ => P.metric_eq_one l) hA.1
  refine ⟨fun l => imaginaryPart.compLpL 2 T.volume ∘L B l,
    continuous_const.clm_comp hB.continuous, fun l Q hQ => ?_⟩
  let D : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume :=
    P.operator l A
  change D = _
  rw [← sub_eq_iff_eq_add']
  refine ContinuousLinearMap.ext fun J => MetricBundle.jets_induction (P := fun J =>
    (D - Q.sliceDeriv hA hb hC 0) J = (imaginaryPart.compLpL 2 T.volume ∘L B l) J)
      (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _))
        (fun J w _ hJ => Lp.ext ?_) J
  filter_upwards [(represents_operator hQ hA hb hC hJ).sub
    (represents_sliceDeriv Q hA hb hC hJ), hB' l J w hJ,
    imaginaryPart.coeFn_compLpL (B l J)] with x h3 h4 h5
  refine (imaginaryPart_toForm _).symm.trans (Eq.trans (congrArg imaginaryPart ?_) h5.symm)
  refine h3.trans (Eq.trans ?_ h4.symm)
  simp

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ Λ] in
/-- The derivative of the term of the family. -/
private theorem ae_deriv_eq {Q : Perturbation F} (hQ : Q.toFun = P.term l) (hA : F.IsConnection A)
    {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4} (hJ : F.imaginaryForms.IsJet J.1 w) :
    ∀ᵐ x ∂T.volume, Q.deriv A (fun y => toForm (w y)) x =
      P.fixedTerm.deriv A (fun y => toForm (w y)) x +
        ∑ m, P.coefficient m l • (P.localTerm m).deriv A (fun y => toForm (w y)) x := by
  have ha := QuaternionBundle.isConnection_toForm (F := F) hJ.isSmooth
  have h1 : eLpNorm (fun y => toForm (w y)) 2 T.volume ≠ ⊤ := by
    rw [eLpNorm_congr_norm_ae (ae_of_all _ fun x => toForm.norm_map (w x)),
      ← eLpNorm_congr_ae hJ.fst_ae_eq]
    exact Lp.eLpNorm_ne_top _
  have h2 (R : Perturbation F) := Perturbation.ae_majorant_ne_top (P := R) ha.1 h1
  filter_upwards [h2 Q, h2 P.fixedTerm, ae_all_iff.2 fun m => h2 (P.localTerm m)] with x h3 h4 h5
  have h6 := Perturbation.hasDerivAt_toFun hA ha x h3
  rw [hQ] at h6
  exact h6.unique ((Perturbation.hasDerivAt_toFun hA ha x h4).add (HasDerivAt.fun_sum fun m _ =>
    (Perturbation.hasDerivAt_toFun hA ha x (h5 m)).const_smul (P.coefficient m l)))

/-- **The linearised equation depends continuously on the parameter.** -/
theorem continuous_operator (P : Family F Λ) (hA : F.theory.IsField A)
    (hC : F.imaginaryForms.IsEmbedded C) :
    Continuous fun l => P.operator l A := by
  obtain ⟨hA, hb⟩ := hA
  obtain ⟨B, hB, hB'⟩ := P.exists_metricPart hA hb hC
  have h (l : Λ) : P.operator l A =
      P.fixedTerm.sliceDeriv hA hb hC 0 +
        ∑ m, P.coefficient m l • (P.localTerm m).jetDeriv hA hC 0 + B l := by
    obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation l
    refine (hB' l Q hQ).trans (congrArg (· + B l) (ContinuousLinearMap.ext fun J => ?_))
    refine MetricBundle.jets_induction (P := fun J => Q.sliceDeriv hA hb hC 0 J =
      (P.fixedTerm.sliceDeriv hA hb hC 0 +
        ∑ m, P.coefficient m l • (P.localTerm m).jetDeriv hA hC 0) J)
          (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _))
            (fun J w _ hJ => ?_) J
    have h1 (m : P.Index) : Represents ((P.localTerm m).jetDeriv hA hC 0 J)
        ((P.localTerm m).deriv A fun y => toForm (w y)) := by
      rw [← Perturbation.valueDeriv_jetValue]
      exact Perturbation.toForm_valueDeriv hA hC hJ
    have h2 := (represents_sliceDeriv P.fixedTerm hA hb hC hJ).add
      (Represents.sum Finset.univ fun m => (h1 m).smul (P.coefficient m l))
    rw [_root_.add_apply, _root_.sum_apply]
    refine Represents.eq (represents_sliceDeriv Q hA hb hC hJ) (h2.mp ?_)
    filter_upwards [ae_deriv_eq hQ hA hJ] with x h3 h4
    refine h4.trans ?_
    simp only [Pi.add_apply, h3, Finset.sum_apply, Pi.smul_apply]
    abel
  have h1 : Continuous fun l => P.fixedTerm.sliceDeriv hA hb hC 0 +
      ∑ m, P.coefficient m l • (P.localTerm m).jetDeriv hA hC 0 + B l :=
    (continuous_const.add (continuous_finsetSum _ fun m _ =>
      (P.contDiff_coefficient m).continuous.smul continuous_const)).add hB
  exact h1.congr fun l => (h l).symm

section Line

variable {Q : Perturbation F} (hQ : Q.toFun = P.term l) (hA : F.IsConnection A)
  (hA' : ∃ K, ∀ x, ‖A x‖ ≤ K) (hB : F.IsConnection B) (hB' : ∃ K, ∀ x, ‖B x‖ ≤ K)
  (hC : F.imaginaryForms.IsEmbedded C)

/-- What the linearised equation for another metric has in addition. -/
private def metricPart (P : Family F Λ) (l : Λ) (Q : Perturbation F) (hA : F.IsConnection A)
    (hA' : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C) :
    F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume :=
  P.operator l A - Q.sliceDeriv hA hA' hC 0

include hQ in
/-- Two connections. -/
private theorem represents_metricPart_sub {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4}
    (hJ : F.imaginaryForms.IsJet J.1 w) :
    Represents ((P.metricPart l Q hB hB' hC - P.metricPart l Q hA hA' hC) J) fun x =>
      formBracket ((P.metric l).components (B - A) x)
        ((P.metric l).components (fun y => toForm (w y)) x) -
          formBracket ((B - A) x) (toForm (w x)) := by
  have h1 := ((represents_operator hQ hB hB' hC hJ).sub
    (represents_sliceDeriv Q hB hB' hC hJ)).sub ((represents_operator hQ hA hA' hC hJ).sub
      (represents_sliceDeriv Q hA hA' hC hJ))
  refine h1.mono fun x hx => Eq.trans hx ?_
  simp only [Pi.sub_apply, Pi.add_apply, QuaternionBundle.deformation_eq]
  have h2 : (P.metric l).components (B - A) =
      (P.metric l).components B - (P.metric l).components A := by
    rw [sub_eq_add_neg B, ← neg_one_smul ℝ A, (P.metric l).components_add,
      (P.metric l).components_smul, neg_one_smul, ← sub_eq_add_neg]
  rw [h2, Pi.sub_apply, map_sub, map_sub, _root_.sub_apply, _root_.sub_apply]
  abel

include hQ in
/-- The part which depends on the metric is affine in the connection. -/
private theorem metricPart_line {t : ℝ} (ht : F.IsConnection (A + t • (B - A)))
    (ht' : ∃ K, ∀ x, ‖(A + t • (B - A)) x‖ ≤ K) :
    P.metricPart l Q ht ht' hC - P.metricPart l Q hA hA' hC =
      t • (P.metricPart l Q hB hB' hC - P.metricPart l Q hA hA' hC) := by
  refine ContinuousLinearMap.ext fun J => MetricBundle.jets_induction (P := fun J =>
    (P.metricPart l Q ht ht' hC - P.metricPart l Q hA hA' hC) J =
      (t • (P.metricPart l Q hB hB' hC - P.metricPart l Q hA hA' hC)) J)
      (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _))
        (fun J w _ hJ => ?_) J
  refine (represents_metricPart_sub hQ hA hA' ht ht' hC hJ).eq
    (((represents_metricPart_sub hQ hA hA' hB hB' hC hJ).smul t).mono fun x hx => hx.trans ?_)
  rw [add_sub_cancel_left, (P.metric l).components_smul]
  simp only [Pi.smul_apply, map_smul, _root_.smul_apply]
  exact smul_sub t _ _

include hQ in
/-- The part which depends on the metric changes by a compact operator. -/
private theorem isCompactOperator_metricPart_sub :
    IsCompactOperator (P.metricPart l Q hB hB' hC - P.metricPart l Q hA hA' hC) := by
  obtain ⟨θ, hθ, hc, hθ1⟩ := T.exists_isBoundedCutoff P.isCompact_core
  obtain ⟨D, hD⟩ := (P.metric l).exists_enorm_components_le ℍ[ℝ] P.isCompact_core
    fun x hx => P.metric_eq_one l hx
  obtain ⟨b, hb⟩ : ∃ b : ℝ≥0, ∀ x, ‖(B - A) x‖ ≤ b := by
    obtain ⟨b, hb⟩ := hB'
    obtain ⟨a, ha⟩ := hA'
    exact ⟨(b + a).toNNReal, fun x => ((norm_sub_le _ _).trans (add_le_add (hb x) (ha x))).trans
      (Real.le_coe_toNNReal _)⟩
  refine isCompactOperator_of_norm_le (F.imaginaryForms.isCompactOperator_jetValue_jetSmul hθ hc)
    (c := 32 * b * (D ^ 2 + 1)) fun J => MetricBundle.jets_induction (P := fun J =>
      ‖(P.metricPart l Q hB hB' hC - P.metricPart l Q hA hA' hC) J‖ ≤ 32 * b * (D ^ 2 + 1) *
        ‖F.imaginaryForms.jetValue (F.imaginaryForms.jetSmul hθ J)‖)
          (isClosed_le (by fun_prop) (by fun_prop)) (fun J w _ hJ => ?_) J
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [represents_metricPart_sub hQ hA hA' hB hB' hC hJ,
    MetricBundle.coeFn_jetValue_jetSmul hθ J, hJ.fst_ae_eq] with x h1 h2 h3
  rw [h2, show F.imaginaryForms.jetValue J x = w x from h3, ← toForm.norm_map, h1]
  by_cases hx : x ∈ P.core
  · have h4 (a : M → FormSpace) : ‖(P.metric l).components a x‖ ≤ D * ‖a x‖ := by
      have h5 := hD a x
      rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h5
      exact h5
    rw [(hθ1 x hx).self_of_nhds, one_smul, ← toForm.norm_map (w x)]
    refine (norm_sub_le _ _).trans ((add_le_add (PropertyP.norm_formBracket_le _ _)
      (PropertyP.norm_formBracket_le _ _)).trans ?_)
    have h5 := mul_le_mul ((h4 (B - A)).trans (mul_le_mul_of_nonneg_left (hb x) D.2))
      (h4 fun y => toForm (w y)) (norm_nonneg _) (by positivity)
    have h6 := mul_le_mul_of_nonneg_right (hb x) (norm_nonneg (toForm (w x)))
    linarith
  · rw [(P.metric l).components_of_eq_one _ (P.metric_eq_one l hx),
      (P.metric l).components_of_eq_one _ (P.metric_eq_one l hx), sub_self, norm_zero]
    positivity

end Line

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ Λ]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The connections on a line are bounded. -/
theorem isField_line (hA : F.theory.IsField A) (hB : F.theory.IsField B) (t : ℝ) :
    F.theory.IsField (A + t • (B - A)) := by
  obtain ⟨hA, a, ha⟩ := hA
  obtain ⟨hB, b, hb⟩ := hB
  refine ⟨hA.add ((hB.sub hA).const_smul t), a + |t| * (b + a), fun x => ?_⟩
  refine (norm_add_le _ _).trans (add_le_add (ha x) ?_)
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hb x) (ha x)))
    (abs_nonneg t)

/-- **The linearised equation is continuous** along a line of connections. -/
theorem continuous_operator_line (P : Family F Λ) (l : Λ) (hA : F.theory.IsField A)
    (hB : F.theory.IsField B) (h : MemLp (fun x => B x - A x) 4 T.volume)
    (hC : F.imaginaryForms.IsEmbedded C) :
    Continuous fun t : ℝ => P.operator l (A + t • (B - A)) := by
  obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation l
  have hf := isField_line hA hB
  let K := P.metricPart l Q hB.1 hB.2 hC - P.metricPart l Q hA.1 hA.2 hC
  have h1 (t : ℝ) : P.operator l (A + t • (B - A)) =
      Q.sliceDeriv (hf t).1 (hf t).2 hC 0 + (P.metricPart l Q hA.1 hA.2 hC + t • K) := by
    rw [← metricPart_line hQ hA.1 hA.2 hB.1 hB.2 hC (hf t).1 (hf t).2, add_sub_cancel]
    exact (add_sub_cancel _ _).symm
  have h2 : Continuous fun t : ℝ => Q.sliceDeriv (hf t).1 (hf t).2 hC 0 := by
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ≥0, δ = eLpNorm (fun x => B x - A x) 4 T.volume :=
      ⟨_, ENNReal.coe_toNNReal h.eLpNorm_ne_top⟩
    have h3 (t s : ℝ) : ‖Q.sliceDeriv (hf t).1 (hf t).2 hC 0 -
        Q.sliceDeriv (hf s).1 (hf s).2 hC 0‖ ≤ (Q.linearBound C * δ : ℝ≥0) * ‖t - s‖ := by
      rw [NNReal.coe_mul, mul_assoc, ← coe_nnnorm (t - s), ← NNReal.coe_mul]
      refine Perturbation.norm_sliceDeriv_sub_le_of_near (hf s).1 (hf t).1 (hf s).2 (hf t).2 hC ?_
      have h4 : (fun x => (A + t • (B - A)) x - (A + s • (B - A)) x) =
          (t - s) • fun x => B x - A x := funext fun x => by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, sub_smul]
        abel
      rw [h4, eLpNorm_const_smul, ← hδ, mul_comm, ENNReal.coe_mul]
      rfl
    have h4 : LipschitzWith (Q.linearBound C * δ) fun t : ℝ =>
        Q.sliceDeriv (hf t).1 (hf t).2 hC 0 :=
      .of_dist_le_mul fun t s => (dist_eq_norm _ _).trans_le (h3 t s)
    exact h4.continuous
  exact (h2.add (continuous_const.add (continuous_id.smul continuous_const))).congr
    fun t => (h1 t).symm

/-- **Near connections** have linearised equations which differ by a limit of operators of finite
rank. -/
theorem operator_sub_mem (P : Family F Λ) (l : Λ) (hA : F.theory.IsField A)
    (hB : F.theory.IsField B) (h : MemLp (fun x => B x - A x) 4 T.volume)
    (hC : F.imaginaryForms.IsEmbedded C) : P.operator l B -
      P.operator l A ∈ approximable _ _ := by
  obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation l
  have h1 := (Perturbation.isCompactOperator_sliceDeriv_sub (P := Q) hA.1 hB.1 hA.2 hB.2 hC h).add
    (isCompactOperator_metricPart_sub hQ hA.1 hA.2 hB.1 hB.2 hC)
  refine PropertyP.mem_approximable_of_isCompactOperator (K := P.operator l B - P.operator l A)
    ((congrArg IsCompactOperator (funext fun J => ?_)).mp h1)
  rw [metricPart, metricPart, Pi.add_apply]
  simp only [_root_.sub_apply]
  abel

end Family

end FurtherProofs.InstantonKnot
