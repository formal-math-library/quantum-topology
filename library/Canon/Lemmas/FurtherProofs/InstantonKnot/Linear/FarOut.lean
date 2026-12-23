/-
Operators on square-integrable sections which are small far out.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SmoothJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Homotopy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.TestSections

/-!
# Operators of order zero on manifolds with ends

Let `τ` be a smooth function with compact sublevel sets, which measures how far out a point is.  A
bounded operator on the square-integrable sections of a metric bundle is compact on the sections of
class `L²_1` if it is small on those with support far out.  It is a term of lower order if it
commutes far out with the functions of `τ`.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_extension`: linear maps on smooth sections
  which are bounded for the norm of `L²` extend.
* `FurtherProofs.InstantonKnot.MetricBundle.isCompactOperator_comp_jetValue`: operators which are
  small far out are compact on sections of class `L²_1`.
* `FurtherProofs.InstantonKnot.MetricBundle.isLowerTerm_comp_jetValue`: operators which commute
  far out with the functions of `τ` are terms of lower order.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (IsLayered coeFn_lpSmul contDiff_stepCutoff lpSmul stepCutoff
  stepCutoff_eq_one stepCutoff_eq_zero stepCutoff_le_one stepCutoff_nonneg)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {n : ℕ}
  {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {τ : M → ℝ} {B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume}

/-- Linear maps on smooth sections which are bounded for the norm of `L²` are operators on
square-integrable sections. -/
theorem exists_extension (F : MetricBundle T V) (A : F.smoothSections →ₗ[ℝ] (M → W))
    (hA : ∀ w, AEStronglyMeasurable (A w) T.volume) {C : ℝ≥0}
    (hC : ∀ w, eLpNorm (A w) 2 T.volume ≤ C * eLpNorm w.1 2 T.volume) :
    ∃ B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume,
      ∀ w, B (F.jetValue (F.smoothJet w)) =ᵐ[T.volume] A w := by
  have h1 (w : F.smoothSections) : eLpNorm w.1 2 T.volume = ‖F.jetValue (F.smoothJet w)‖ₑ := by
    rw [← eLpNorm_congr_ae (isJet_smoothJet w).fst_ae_eq, ← Lp.enorm_def]
    rfl
  have h2 (w : F.smoothSections) : MemLp (A w) 2 T.volume :=
    ⟨hA w, (hC w).trans_lt (by rw [h1]; exact ENNReal.mul_lt_top (by simp) (by simp))⟩
  let A' : F.smoothSections →ₗ[ℝ] Lp W 2 T.volume :=
    { toFun w := (h2 w).toLp
      map_add' w v := by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (by rw [map_add])
      map_smul' c w := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (by rw [map_smul]) }
  refine ⟨A'.extendOfNorm (F.jetValue.toLinearMap ∘ₗ F.smoothJet), fun w => ?_⟩
  have h3 := LinearMap.extendOfNorm_eq (f := A') (e := F.jetValue.toLinearMap ∘ₗ F.smoothJet)
    (F.denseRange_jetValue.comp F.denseRange_smoothJet F.jetValue.continuous) ⟨C, fun w => ?_⟩ w
  · exact (congrArg (fun f : Lp W 2 T.volume => ⇑f =ᵐ[T.volume] A w) h3).mpr (h2 w).coeFn_toLp
  · have h4 : ‖(h2 w).toLp‖ₑ ≤ (C : ℝ≥0∞) * ‖F.jetValue (F.smoothJet w)‖ₑ := by
      rw [Lp.enorm_toLp, ← h1]
      exact hC w
    have h5 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top enorm_ne_top) h4
    rwa [ENNReal.toReal_mul, toReal_enorm, toReal_enorm] at h5

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- The steps of the function `τ`. -/
private theorem isBoundedCutoff_step (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (hτ' : ∀ R, IsCompact {x | τ x ≤ R}) (R : ℝ) :
    HasCompactSupport (fun x => stepCutoff R (τ x)) ∧
      IsBoundedCutoff T.frame (fun x => stepCutoff R (τ x)) ∧
        IsBoundedCutoff T.frame fun x => 1 - stepCutoff R (τ x) := by
  have h : ContMDiff I 𝓘(ℝ) ∞ fun x => stepCutoff R (τ x) :=
    (contDiff_stepCutoff R).contMDiff.comp hτ
  have hc : HasCompactSupport fun x => stepCutoff R (τ x) :=
    .intro (hτ' (R + 1)) fun x hx => stepCutoff_eq_zero (not_le.1 hx).le
  have hb := isBoundedCutoff_of_hasCompactSupport T h hc
  refine ⟨hc, hb, contMDiff_const.sub h, ?_⟩
  obtain ⟨C, hC⟩ := hb.exists_bound
  refine ⟨1 + C, fun x => ⟨(abs_sub _ _).trans (by simpa using (hC x).1), fun i => ?_⟩⟩
  have h1 : frameDeriv T.frame i (fun x => 1 - stepCutoff R (τ x)) x =
      -frameDeriv T.frame i (fun x => stepCutoff R (τ x)) x := by
    have h2 := mfderiv_sub (I := I) (z := x) (f := fun _ : M => (1 : ℝ))
      (g := fun x => stepCutoff R (τ x)) mdifferentiableAt_const
      (h.mdifferentiableAt (by simp))
    rw [mfderiv_const] at h2
    exact (congrArg (fun L => L (T.frame i x)) h2).trans
      (zero_sub (frameDeriv T.frame i (fun x => stepCutoff R (τ x)) x))
  rw [h1, abs_neg]
  linarith [(hC x).2 i]

/-- **Operators which are small far out** are compact on the sections of class `L²_1`. -/
theorem isCompactOperator_comp_jetValue (F : MetricBundle T V) (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (hτ' : ∀ R, IsCompact {x | τ x ≤ R}) (hB : ∀ ε > 0, ∃ R, ∀ f : Lp V 2 T.volume,
      (∀ᵐ x ∂T.volume, τ x ≤ R → f x = 0) → ‖B f‖ ≤ ε * ‖f‖) :
    IsCompactOperator (B ∘L F.jetValue) := by
  refine isClosed_setOfPred_isCompactOperator.closure_subset
    ((Metric.mem_closure_iff (α := F.jets →L[ℝ] Lp W 2 T.volume)).2 fun ε hε => ?_)
  obtain ⟨R, hR⟩ := hB (ε / (2 * (‖F.jetValue‖ + 1))) (by positivity)
  obtain ⟨hc, hθ, hθ'⟩ := isBoundedCutoff_step (T := T) hτ hτ' R
  refine ⟨B ∘L F.jetValue ∘L F.jetSmul hθ,
    (F.isCompactOperator_jetValue_jetSmul hθ hc).clm_comp B, ?_⟩
  have h1 : ‖B ∘L F.jetValue - B ∘L F.jetValue ∘L F.jetSmul hθ‖ ≤ ε / 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun J => ?_
  · exact (dist_eq_norm (B ∘L F.jetValue) (B ∘L F.jetValue ∘L F.jetSmul hθ)).trans_lt
      (h1.trans_lt (half_lt_self hε))
  have h2 : F.jetValue J - F.jetValue (F.jetSmul hθ J) = lpSmul V hθ' (F.jetValue J) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (F.jetValue J) (F.jetValue (F.jetSmul hθ J)),
      coeFn_jetValue_jetSmul hθ J, coeFn_lpSmul hθ' (F.jetValue J)] with x h1 h2 h3
    rw [h1, h3, Pi.sub_apply, h2, sub_smul, one_smul]
  refine (congrArg norm ((map_sub B _ _).symm.trans (congrArg B h2))).trans_le ((hR _ ?_).trans ?_)
  · filter_upwards [coeFn_lpSmul hθ' (F.jetValue J)] with x h3 hx
    rw [h3, stepCutoff_eq_one hx, sub_self, zero_smul]
  · have h3 : ‖lpSmul V hθ' (F.jetValue J)‖ ≤ 1 * ‖F.jetValue J‖ :=
      norm_fieldMulL_apply_le _ _ (ae_of_all _ fun x _ => by
        rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans
          (abs_le.2 ⟨?_, ?_⟩) <;> linarith [stepCutoff_nonneg R (τ x), stepCutoff_le_one R (τ x)])
    have h4 := F.jetValue.le_opNorm J
    calc ε / (2 * (‖F.jetValue‖ + 1)) * ‖lpSmul V hθ' (F.jetValue J)‖
        ≤ ε / (2 * (‖F.jetValue‖ + 1)) * ((‖F.jetValue‖ + 1) * ‖J‖) := by
          gcongr
          nlinarith [norm_nonneg J]
      _ = ε / 2 * ‖J‖ := by field_simp

/-- **Operators which commute far out with the functions of `τ`** are terms of lower order. -/
theorem isLowerTerm_comp_jetValue (F : MetricBundle T V) (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (hτ' : ∀ R, IsCompact {x | τ x ≤ R}) (hB : IsLayered τ B) :
    F.IsLowerTerm (B ∘L F.jetValue) where
  isCompactOperator_comp_jetSmul hθ hc :=
    (F.isCompactOperator_jetValue_jetSmul hθ hc).clm_comp B
  isCompactOperator_lpSmul_comp {θ} hθ hc := by
    obtain ⟨R, hR⟩ := hB
    obtain ⟨R', hR'⟩ := hc.isCompact.bddAbove_image (f := τ) hτ.continuous.continuousOn
    obtain ⟨hc', hψ, hψ'⟩ := isBoundedCutoff_step (T := T) hτ hτ' (max R R')
    have h1 : lpSmul W hθ ∘L B ∘L F.jetValue =
        (lpSmul W hθ ∘L B) ∘L (F.jetValue ∘L F.jetSmul hψ) := by
      refine ContinuousLinearMap.ext fun J => ?_
      have h2 := hR (fun t => 1 - stepCutoff (max R R') t) hψ' (fun t ht => by
        rw [stepCutoff_eq_one (ht.trans (le_max_left _ _)), sub_self]) (F.jetValue J)
      have h3 : F.jetValue J = F.jetValue (F.jetSmul hψ J) + lpSmul V hψ' (F.jetValue J) := by
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_add (F.jetValue (F.jetSmul hψ J)) (lpSmul V hψ' (F.jetValue J)),
          coeFn_jetValue_jetSmul hψ J, coeFn_lpSmul hψ' (F.jetValue J)] with x h1 h2 h3
        rw [h1, Pi.add_apply, h2, h3, ← add_smul, add_sub_cancel, one_smul]
      have h4 : lpSmul W hθ (lpSmul W hψ' (B (F.jetValue J))) = 0 := by
        refine Lp.ext ?_
        filter_upwards [coeFn_lpSmul hθ (lpSmul W hψ' (B (F.jetValue J))),
          coeFn_lpSmul hψ' (B (F.jetValue J)), Lp.coeFn_zero W 2 T.volume] with x h1 h2 h3
        rw [h1, h2, h3]
        by_cases hx : x ∈ tsupport θ
        · rw [stepCutoff_eq_one ((hR' (mem_image_of_mem τ hx)).trans (le_max_right _ _)), sub_self,
            zero_smul, smul_zero]
          rfl
        · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
          rfl
      have h5 : B (F.jetValue J) =
          B (F.jetValue (F.jetSmul hψ J)) + lpSmul W hψ' (B (F.jetValue J)) :=
        (congrArg B h3).trans ((map_add B _ _).trans (congrArg (_ + ·) h2))
      exact show lpSmul W hθ (B (F.jetValue J)) = lpSmul W hθ (B (F.jetValue (F.jetSmul hψ J))) by
        rw [h5, map_add, h4, add_zero]
    rw [h1]
    exact (F.isCompactOperator_jetValue_jetSmul hψ hc').clm_comp (lpSmul W hθ ∘L B)

end FurtherProofs.InstantonKnot.MetricBundle
