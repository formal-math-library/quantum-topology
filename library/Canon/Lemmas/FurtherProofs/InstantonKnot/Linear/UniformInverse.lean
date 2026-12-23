/-
Right inverses of the linearised equation with uniform bounds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.AdjointPair
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.DualBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.FarOut
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Right inverses from dual bounds

If the adjoint of the linearised equation is bounded below, then the equation has a right inverse
whose norm is bounded by the constant and by bounds for the connection and the curvature.

## Main results

* `FurtherProofs.PropertyP.IsAdjointPair.exists_rightInverse`: the right inverse for an adjoint
  pair.
* `FurtherProofs.InstantonKnot.Perturbation.exists_rightInverse`: the right inverse of the
  linearised equation.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace IsExhaustion IsAdjointPair)

noncomputable section

namespace FurtherProofs

/-- **A right inverse for an adjoint pair.**  If `D'` is bounded below, its adjoint `D` has a right
inverse with values in the orthogonal complement of the kernel. -/
theorem PropertyP.IsAdjointPair.exists_rightInverse {X Y P Q : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [CompleteSpace Q] {j : X →L[ℝ] P} {D : X →L[ℝ] Q} {j' : Y →L[ℝ] Q} {D' : Y →L[ℝ] P}
    (h : IsAdjointPair j' D' j D) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hle : ∀ y, ‖j' y‖ ≤ c * ‖D' y‖) (hD : ∀ x, ‖x‖ ≤ ‖D x‖ + a * ‖j x‖) :
    ∃ R : Q →L[ℝ] X, (∀ w, D (R w) = w) ∧ ‖R‖ ≤ 1 + a * c ∧ ∀ w, ‖j (R w)‖ ≤ c * ‖w‖ := by
  let S := D'.range.topologicalClosure
  have : CompleteSpace S := D'.range.isClosed_topologicalClosure.completeSpace_coe
  let e : Y →ₗ[ℝ] S := D'.toLinearMap.codRestrict S fun y =>
    D'.range.le_topologicalClosure ⟨y, rfl⟩
  have he : DenseRange e := fun x => closure_subtype.2 (by
    rw [← range_comp]
    exact x.2)
  have hle' (y : Y) : ‖j'.toLinearMap y‖ ≤ c * ‖e y‖ := hle y
  let L : S →L[ℝ] Q := j'.toLinearMap.extendOfNorm e
  have hL (y : Y) : L (e y) = j' y := LinearMap.extendOfNorm_eq he ⟨c, hle'⟩ y
  have hLn : ‖L‖ ≤ c := ContinuousLinearMap.opNorm_le_bound _ hc
    (LinearMap.norm_extendOfNorm_apply_le he c hle')
  have key (w : Q) : ∃ x, j x = (ContinuousLinearMap.adjoint L w : S) ∧ D x = w :=
    h.exists_eq _ w fun y => by
      have h1 := ContinuousLinearMap.adjoint_inner_left L (e y) w
      rw [hL] at h1
      exact h1
  choose x hx hDx using key
  let R₀ : Q →ₗ[ℝ] X :=
    { toFun := x
      map_add' v w := h.injective' (by simp [hx])
      map_smul' r w := h.injective' (by simp [hx]) }
  have h1 (w : Q) : ‖j (x w)‖ ≤ c * ‖w‖ := by
    rw [hx]
    refine ((ContinuousLinearMap.adjoint L).le_opNorm w).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    gcongr
  refine ⟨R₀.mkContinuous (1 + a * c) fun w => (hD (x w)).trans ?_, hDx,
    R₀.mkContinuous_norm_le (by positivity) _, h1⟩
  rw [hDx, one_add_mul, mul_assoc]
  gcongr
  exact h1 w

namespace InstantonKnot.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {A : M → FormSpace}
  {C c : ℝ≥0}

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem eLpNorm_toForm (f : M → ImaginaryForm 4) :
    eLpNorm (fun x => toForm (f x)) 2 T.volume = eLpNorm f 2 T.volume :=
  eLpNorm_congr_norm_ae (ae_of_all _ fun x => toForm.norm_map (f x))

/-- The dual bound for sections of class `L²_1`. -/
theorem HasDualBound.norm_jetValue_le (h : P.HasDualBound A univ c) (hA : F.IsConnection A)
    (hb : ∃ k, ∀ x, ‖A x‖ ≤ k) (hC : F.imaginaryForms.IsEmbedded C)
    {B : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hB : P.sliceDeriv hA hb hC 0 = F.imaginaryForms.diracOperator imaginarySymbol B)
    (K : F.imaginaryValues.jets) : ‖F.imaginaryValues.jetValue K‖ ≤
      c * ‖F.imaginaryValues.formalAdjoint imaginarySymbol B K‖ := by
  set D' := F.imaginaryValues.formalAdjoint imaginarySymbol B
  refine MetricBundle.jets_induction (isClosed_le F.imaginaryValues.jetValue.continuous.norm
    (D'.continuous.norm.const_mul _)) (fun K w hw hK => ?_) K
  have h1 := h (fun x => toForm (w x)) (fun x => toForm (D' K x))
    (QuaternionBundle.isParallel_toForm_values.isSmooth hK.isSmooth) (fun x i => re_toForm _ i)
    (hw.comp_left (map_zero toForm)) (subset_univ _)
    (toForm.toContinuousLinearMap.comp_memLp' (Lp.memLp (D' K))) fun a ha hac => ?_
  · rw [eLpNorm_toForm, eLpNorm_toForm, ← eLpNorm_congr_ae hK.fst_ae_eq] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _)) h1
    rwa [ENNReal.toReal_mul] at h2
  · obtain ⟨J, hJ⟩ := ha.isSmooth_imaginaryPart.exists_isJet
      (hac.comp_left (map_zero imaginaryPart))
    have h2 : (fun y => toForm (imaginaryPart (a y))) = a :=
      funext fun y => toForm_imaginaryPart (ha.2 y)
    have h3 := P.toForm_sliceDeriv hA hb hC hJ
    have h4 := QuaternionBundle.isParallelSymbol_imaginarySymbol.inner_diracOperator (B := B) J K
    rw [← hB, L2.inner_def, L2.inner_def] at h4
    refine Eq.trans (integral_congr_ae ?_) (h4.trans (integral_congr_ae ?_))
    · filter_upwards [h3, hK.fst_ae_eq] with x h5 h6
      rw [h2] at h5
      rw [← h5, toForm.inner_map_map]
      exact congrArg _ h6.symm
    · filter_upwards [hJ.fst_ae_eq] with x h5
      rw [← toForm.inner_map_map]
      exact congrArg (fun b => ⟪b, toForm (D' K x)⟫) ((congrArg toForm h5).trans (congrFun h2 x))

/-- **Right inverses** at bounded connections with a dual bound.  Their norms are bounded in terms
of the constants only. -/
theorem exists_rightInverse {τ : M → ℝ} (hτ : IsExhaustion T.frame τ) {n : ℝ}
    (hn : F.imaginaryForms.IsCurvatureBound n) (hC : F.imaginaryForms.IsEmbedded C)
    (hA : F.IsConnection A) {k : ℝ≥0} (hk : ∀ x, ‖A x‖ ≤ k) (h : P.HasDualBound A univ c) :
    ∃ R : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] F.imaginaryForms.jets,
      (∀ w, P.sliceDeriv hA ⟨k, hk⟩ hC 0 (R w) = w) ∧
        ‖R‖ ≤ 1 + (1 + 16 * n + (‖imaginaryBracket ∘L imaginaryPart‖ * k + P.majorant.bound)) * c ∧
          ∀ w, ‖F.imaginaryForms.jetValue (R w)‖ ≤ c * ‖w‖ := by
  set β := imaginaryBracket ∘L imaginaryPart
  set b : ℝ := ‖β‖ * k + P.majorant.bound
  have hb0 : 0 ≤ b := by positivity
  have hn0 := hn.nonneg
  have hb : ∃ k, ∀ x, ‖A x‖ ≤ k := ⟨k, hk⟩
  obtain ⟨hm, e⟩ := P.exists_sliceDeriv_eq hA hC hb
  set B := fieldMulL T.volume _ hm + P.valueDeriv hA hC
  have hB : ‖B‖ ≤ b := ContinuousLinearMap.opNorm_le_bound _ hb0 fun w => by
    rw [add_mul]
    exact norm_add_le_of_le (norm_fieldMulL_apply_le hm w (ae_of_all _ fun x _ =>
      (β.le_opNorm (A x)).trans (by gcongr; exact hk x)))
      (LinearMap.norm_extendOfNorm_apply_le F.imaginaryForms.denseRange_jetValue _
        (norm_jetDeriv_apply_le hA hC 0) w)
  have hγ := QuaternionBundle.isParallelSymbol_imaginarySymbol (F := F)
  have h1 := hγ.adjoint.isAdjointPair isDiracSymbol_imaginarySymbol.adjoint hτ hn
    (ContinuousLinearMap.adjoint B)
  have h2 : F.imaginaryForms.formalAdjoint (fun i => -ContinuousLinearMap.adjoint
      (imaginarySymbol i)) (ContinuousLinearMap.adjoint B) =
        F.imaginaryForms.diracOperator imaginarySymbol B := by simp [MetricBundle.formalAdjoint]
  rw [h2, ← e] at h1
  refine h1.exists_rightInverse (by positivity) c.2 (h.norm_jetValue_le hA hb hC e) fun J => ?_
  rw [e]
  refine (hγ.norm_le_diracOperator isDiracSymbol_imaginarySymbol hn B J).trans ?_
  norm_num
  gcongr

end InstantonKnot.Perturbation

end FurtherProofs
