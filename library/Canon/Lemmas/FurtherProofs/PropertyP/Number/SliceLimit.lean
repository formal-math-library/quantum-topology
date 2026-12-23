/-
Limits of forms whose errors in the equation of anti-self-duality tend to zero.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.GaugePart
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.NearSolution
import Canon.Lemmas.FurtherProofs.PropertyP.Number.ComplexGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Number.KernelFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Number.TestForm
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.SliceEquation
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Nearby
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.TorusEnds

/-!
# Limits in the slice

Test forms in the slice of a connection converge in `L²` with their derivatives if their differences
and their errors in the equation of anti-self-duality are summable.  The limit is smooth.

## Main results

* `FurtherProofs.PropertyP.sliceEquation_add`: the equation for a sum of two forms.
* `FurtherProofs.PropertyP.exists_isSmoothJet_of_seq`: the limit.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 4 → M → ℍ[ℝ]}

/-- **The equation for a sum of two forms.** -/
theorem sliceEquation_add (hA : IsConnection I q A) {w b : M → FormSpace}
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (hb : ContMDiff I 𝓘(ℝ, FormSpace) ∞ b) (x : M) :
    sliceEquation he (0 : Perturbation (I := I) e q) A (w + b) x =
      sliceEquation he (0 : Perturbation (I := I) e q) A w x +
        WithLp.toLp 2 (fun i => deformation he A (components b) i x) + (1 / 2 : ℝ) •
          (formBracket (w x) (b x) + formBracket (b x) (w x) + formBracket (b x) (b x)) := by
  have h0 : ∀ v : M → FormSpace, variation (0 : Perturbation (I := I) e q) A v x = 0 := fun _ =>
    (selfDualForm_sub 0 0 x).trans (sub_self _)
  have h1 : ∀ k, frameDeriv e k (w + b) x = frameDeriv e k w x + frameDeriv e k b x := fun k =>
    frameDeriv_fun_add e k (hw.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp))
  have h2 : ∀ k, (WithLp.toLp 2 fun i => frameDeriv e k (components b i) x) =
      frameDeriv e k b x := fun k => by
    ext i : 1
    exact frameDeriv_clm_apply e k (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i)
      (hb.mdifferentiableAt (by simp))
  have h3 : (WithLp.toLp 2 fun i => components b i x) = b x := rfl
  rw [sliceEquation_eq hA (hw.add hb), sliceEquation_eq hA hw, toLp_deformation, h0, h0]
  simp only [h1, h2, h3, Pi.add_apply, map_add, add_apply, Finset.sum_add_distrib, add_zero,
    smul_add]
  abel


variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Fintype G]

/-- The deformation operator on smooth forms. -/
theorem IsSmoothJet.coeFn_deformationOperator (ht : IsTwist e q) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace} (h : IsSmoothJet J w) :
    (deformationOperator ht hA hm J).1 =ᵐ[frameVolume e]
      toForm (deformation he A (components w)) := by
  filter_upwards [FurtherProofs.PropertyP.coeFn_deformationOperator ht hA hm J, h.ae_eq]
    with x h1 h2
  have h3 : ∀ k, (WithLp.toLp 2 fun i => frameDeriv e k (components w i) x) =
      frameDeriv e k w x := fun k => by
    ext i : 1
    exact frameDeriv_clm_apply e k (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i)
      (h.contMDiff.mdifferentiableAt (by simp))
  refine (h1.trans ?_).trans (toLp_deformation he A (components w) x).symm
  rw [h2]
  simp only [h3]
  rfl

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Fintype G] in
/-- The equation without perturbation. -/
theorem sliceEquation_eq_functionForm (A : Fin 4 → M → ℍ[ℝ]) (w : M → FormSpace) (x : M) :
    sliceEquation he (0 : Perturbation (I := I) e q) A w x =
      functionForm (covDivergence he A (components w) x) +
        selfDualForm (selfDualCurvature he (A + components w)) x := by
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (add_zero _).symm
  · exact (add_zero _).trans (zero_add _).symm
variable {X : Type*} {κ : X → Measure M}

/-- **Limits in the slice.**  Test forms whose differences are summable and whose errors tend to
zero converge to a smooth solution. -/
theorem exists_isSmoothJet_of_seq (ht : IsTwist e q) (hA : IsConnection I q A)
    (hF : HasCompactSupport (selfDualForm (selfDualCurvature he A))) {w : ℕ → M → FormSpace}
    (hw : ∀ n, IsTestForm I q (w n)) {C : ℝ≥0} (hwC : ∀ n, fieldNorm (frameVolume e) κ (w n) ≤ C)
    (hwn : ∀ n, fieldNorm (frameVolume e) κ (w (n + 1) - w n) ≤ (C / 2 ^ n : ℝ≥0))
    (hFn : ∀ n, sourceNorm (frameVolume e) κ
      (selfDualForm (selfDualCurvature he (A + components (w n)))) ≤ (C / 2 ^ n : ℝ≥0))
    (hdn : ∀ n, sourceNorm (frameVolume e) κ (covDivergence he A (components (w n))) ≤
      (C / 2 ^ n : ℝ≥0))
    (hE : finrank ℝ E = 4) {τ : M → ℝ} (hτ : IsExhaustion e τ) {S : ℝ≥0}
    (hS : IsSobolevPiece I e univ S) {T : ℝ≥0}
    (hT : IsSliceBound he (0 : Perturbation (I := I) e q) A T) :
    ∃ (J : TwistedJets (twistForm q) imaginaryForms he) (v : M → FormSpace), IsSmoothJet J v ∧
      sliceEquation he (0 : Perturbation (I := I) e q) A v = 0 ∧
      Tendsto (fun n => eLpNorm (w n - v) 2 (frameVolume e)) atTop (𝓝 0) := by
  have hTw : ∀ n, Continuous (sliceEquation he (0 : Perturbation (I := I) e q) A (w n)) ∧
      sourceNorm (frameVolume e) κ (sliceEquation he (0 : Perturbation (I := I) e q) A (w n)) ≤
        (2 * (C / 2 ^ n) : ℝ≥0) := fun n => by
    have h1 : Continuous fun x => functionForm (covDivergence he A (components (w n)) x) :=
      functionForm.continuous.comp ((hw n).covDivergence he ht hA).contMDiff.continuous
    have h2 := ((hw n).selfDualForm ht hA hF).contMDiff.continuous
    have h3 : sliceEquation he (0 : Perturbation (I := I) e q) A (w n) =
        (fun x => functionForm (covDivergence he A (components (w n)) x)) +
          selfDualForm (selfDualCurvature he (A + components (w n))) :=
      funext (sliceEquation_eq_functionForm A (w n))
    rw [h3]
    refine ⟨h1.add h2, (sourceNorm_add_le h1 h2).trans ((add_le_add ((sourceNorm_le_mul (c := 1)
      fun x => by rw [norm_functionForm, NNReal.coe_one, one_mul]).trans
        ((one_mul _).trans_le (hdn n))) (hFn n)).trans_eq ?_)⟩
    rw [two_mul, ENNReal.coe_add]
  have hD : ∀ n, sourceNorm (frameVolume e) κ
      (toForm (deformation he A (components (w (n + 1) - w n)))) ≤
        ((4 * C + 64 * C ^ 2) / 2 ^ n : ℝ≥0) := fun n => by
    set b := w (n + 1) - w n with hb
    have hbt : IsTestForm I q b := (hw (n + 1)).sub (hw n)
    have h1 := sliceEquation_add (he := he) hA (hw n).contMDiff hbt.contMDiff
    rw [hb, add_sub_cancel, ← hb] at h1
    have h2 := (hw n).contMDiff.continuous
    have h3 := hbt.contMDiff.continuous
    refine (sourceNorm_le_sum (c := 1) (g := ![
      fun x => ‖sliceEquation he (0 : Perturbation (I := I) e q) A (w (n + 1)) x‖,
      fun x => ‖sliceEquation he (0 : Perturbation (I := I) e q) A (w n) x‖,
      fun x => 32 * (‖w n x‖ * ‖b x‖), fun x => 16 * (‖b x‖ * ‖b x‖)])
      (fun i => ?_) fun x => ?_).trans ?_
    · fin_cases i
      exacts [(hTw (n + 1)).1.norm, (hTw n).1.norm, continuous_const.mul (h2.norm.mul h3.norm),
        continuous_const.mul (h3.norm.mul h3.norm)]
    · have h4 : toForm (deformation he A (components b)) x =
          sliceEquation he (0 : Perturbation (I := I) e q) A (w (n + 1)) x -
            sliceEquation he (0 : Perturbation (I := I) e q) A (w n) x - (1 / 2 : ℝ) •
              (formBracket (w n x) (b x) + formBracket (b x) (w n x) +
                formBracket (b x) (b x)) := by
        rw [h1 x]
        show WithLp.toLp 2 (fun i => deformation he A (components b) i x) = _
        abel
      have h5 : ‖(1 / 2 : ℝ) • (formBracket (w n x) (b x) + formBracket (b x) (w n x) +
          formBracket (b x) (b x))‖ ≤ 32 * (‖w n x‖ * ‖b x‖) + 16 * (‖b x‖ * ‖b x‖) := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        have h6 := norm_add_le_of_le (norm_add_le_of_le (norm_formBracket_le (w n x) (b x))
          (norm_formBracket_le (b x) (w n x))) (norm_formBracket_le (b x) (b x))
        linarith
      rw [h4, NNReal.coe_one, one_mul, Fin.sum_univ_four]
      refine (norm_sub_le_of_le (norm_sub_le _ _) h5).trans (le_of_eq ?_)
      simp
      ring
    · have h4 := fun m => (sourceNorm_le_mul (c := 1) (κ := κ) (μ := frameVolume e)
        (f := fun x => ‖sliceEquation he (0 : Perturbation (I := I) e q) A (w m) x‖)
        fun x => by rw [norm_norm, NNReal.coe_one, one_mul]).trans ((one_mul _).trans_le (hTw m).2)
      have h5 := (sourceNorm_le_fieldNorm_mul (c := 32) (κ := κ) (μ := frameVolume e)
        (h := fun x => 32 * (‖w n x‖ * ‖b x‖)) h2 h3 fun x => by simp).trans
          (mul_le_mul_right (mul_le_mul' (hwC n) (hwn n)) _)
      have h6 := (sourceNorm_le_fieldNorm_mul (c := 16) (κ := κ) (μ := frameVolume e)
        (h := fun x => 16 * (‖b x‖ * ‖b x‖)) h3 h3 fun x => by simp).trans
          (mul_le_mul_right (mul_le_mul' (hwn n) (hwn n)) _)
      rw [ENNReal.coe_one, one_mul, Fin.sum_univ_four]
      refine (add_le_add (add_le_add (add_le_add (h4 (n + 1)) (h4 n)) h5) h6).trans ?_
      have h7 : 2 * (C / 2 ^ (n + 1)) + 2 * (C / 2 ^ n) + 32 * (C * (C / 2 ^ n)) +
          16 * (C / 2 ^ n * (C / 2 ^ n)) ≤ (4 * C + 64 * C ^ 2) / 2 ^ n := by
        have h8 : C / 2 ^ n ≤ C := div_le_self C.2 (one_le_pow₀ one_le_two)
        have h9 : C / 2 ^ (n + 1) ≤ C / 2 ^ n := by
          rw [pow_succ, ← div_div]
          exact half_le_self zero_le
        calc _ ≤ 2 * (C / 2 ^ n) + 2 * (C / 2 ^ n) + 32 * (C * (C / 2 ^ n)) +
              16 * (C * (C / 2 ^ n)) := by gcongr
          _ = (4 * C + 48 * C ^ 2) / 2 ^ n := by ring
          _ ≤ _ := by gcongr; norm_num
      exact_mod_cast h7
  choose J hJ using fun n => exists_isSmoothJet (he := he) ht (hw n).contMDiff
    (hw n).hasCompactSupport (hw n).isCarried
  have hm : MemLp (deformationPotential he A) ∞ (frameVolume e) :=
    memLp_top_of_bound (E := FormSpace →L[ℝ] FormSpace)
      (continuous_deformationPotential he fun i => (hA i).1.continuous).aestronglyMeasurable T
      (ae_of_all _ hT.potential_le)
  have hC := hτ.isEmbedded he hS q
  have hd : DenseRange (smoothJet (twistForm q) imaginaryForms he) :=
    denseRange_smoothJet ht ht.isIsometricAction_twistForm.isTwistedProjection hτ
  have hnorm : ∀ {f : Lp FormSpace 2 (frameVolume e)} {g : M → FormSpace} {c : ℝ≥0},
      f =ᵐ[frameVolume e] g → eLpNorm g 2 (frameVolume e) ≤ c → ‖f‖ ≤ c := fun hfg hg => by
    rw [Lp.norm_def, eLpNorm_congr_ae hfg]
    exact ENNReal.toReal_le_coe_of_le_coe hg
  have hJc : ∀ n, dist (J n) (J (n + 1)) ≤
      ellipticBound T * (4 * C + 64 * C ^ 2 + C) * (1 / 2) ^ n := fun n => by
    have h1 := (hJ (n + 1)).sub (hJ n)
    have h2 : ‖deformationOperator ht hA hm (J (n + 1) - J n)‖ ≤
        ((4 * C + 64 * C ^ 2) / 2 ^ n : ℝ≥0) :=
      hnorm (h1.coeFn_deformationOperator ht hA hm) (sourceNorm_le_iff.1 (hD n)).1
    have h3 : ‖jetValue he FormSpace (J (n + 1) - J n).1‖ ≤ (C / 2 ^ n : ℝ≥0) :=
      hnorm (by
        filter_upwards [coeFn_jetValue he (J (n + 1) - J n).1, h1.ae_eq] with x h4 h5
        rw [h4, h5]) (fieldNorm_le_iff.1 (hwn n)).1
    rw [dist_comm, dist_eq_norm]
    refine (hT.norm_le hτ ht hA hm _).trans ((mul_le_mul_of_nonneg_left (add_le_add h2 h3)
      (NNReal.coe_nonneg _)).trans_eq ?_)
    push_cast
    rw [one_div, inv_pow]
    ring
  obtain ⟨J', hJ'⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ one_half_lt_one hJc)
  have h0 : selfDualCurvature he A + (0 : Perturbation (I := I) e q).toFun A =
      selfDualCurvature he A := add_zero _
  have hF' : IsTestForm I q (selfDualForm (selfDualCurvature he A)) := by
    have h1 := ((hw 0).smul 0).selfDualForm ht hA hF
    have h2 : A + components ((0 : ℝ) • w 0) = A := by
      rw [zero_smul]
      exact add_zero A
    rwa [h2] at h1
  have hF0 : MemLp (selfDualForm (selfDualCurvature he A + (0 : Perturbation (I := I) e q).toFun A))
      2 (frameVolume e) := by
    have := isLocallyFiniteMeasure_frameVolume he
    rw [h0]
    exact hF'.contMDiff.continuous.memLp_of_hasCompactSupport hF
  have herr : (-errorForm ht hA hF0).1 =ᵐ[frameVolume e]
      -selfDualForm (selfDualCurvature he A) := by
    have h1 : (-errorForm ht hA hF0).1 = -hF0.toLp := rfl
    rw [h1]
    filter_upwards [Lp.coeFn_neg hF0.toLp, hF0.coeFn_toLp] with x h2 h3
    rw [h2, Pi.neg_apply, h3, h0, Pi.neg_apply]
  have hlim : Tendsto (fun n => sliceMap 0 ht hA hm hC hd (J n)) atTop
      (𝓝 (-errorForm ht hA hF0)) := by
    have h1 : ∀ n, (sliceMap 0 ht hA hm hC hd (J n) - -errorForm ht hA hF0).1 =ᵐ[frameVolume e]
        sliceEquation he 0 A (w n) := fun n => by
      filter_upwards [Lp.coeFn_sub (sliceMap 0 ht hA hm hC hd (J n)).1 (-errorForm ht hA hF0).1,
        coeFn_sliceMap (P := 0) ht hA hm hC hd (hJ n), herr] with x h2 h3 h4
      refine h2.trans ?_
      rw [Pi.sub_apply, h3, h4, sliceEquation_zero, h0, Pi.neg_apply, sub_neg_eq_add,
        sub_add_cancel]
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      (norm_eq_norm_coe _).trans_le (hnorm (h1 n) (sourceNorm_le_iff.1 (hTw n).2).1)) ?_)
    push_cast
    simpa using (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).const_mul 2
  have hcont : Continuous (sliceMap 0 ht hA hm hC hd) := continuous_iff_continuousAt.2 fun K =>
    (hasFDerivAt_sliceMap ht hA hm hC hd K).continuousAt
  have heq : sliceMap 0 ht hA hm hC hd J' = -errorForm ht hA hF0 :=
    tendsto_nhds_unique ((hcont.tendsto J').comp hJ') hlim
  obtain ⟨v, hv⟩ := exists_isSmoothJet_of_sliceMap (P := 0) ht hA hm hC hd hE hτ
    hT.structureFunction_le (hτ.eLpNorm_four_le hS) (J := J')
    (h := -selfDualForm (selfDualCurvature he A)) hF'.contMDiff.neg (heq ▸ herr)
  refine ⟨J', v, hv, hv.sliceEquation_eq_zero ht hA hm hC hd hF0 heq, ?_⟩
  have h1 : Tendsto (fun n => ‖jetValue he FormSpace (J n - J').1‖ₑ) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => jetValue he FormSpace (J n - J').1) atTop
        (𝓝 (jetValue he FormSpace (J' - J').1)) :=
      (((jetValue he FormSpace).continuous.comp continuous_subtype_val).tendsto _).comp
        (hJ'.sub_const J')
    have h3 : (J' - J').1 = 0 := sub_self J'.1
    rw [h3, map_zero] at h2
    simpa using h2.enorm
  refine h1.congr fun n => ?_
  rw [Lp.enorm_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [coeFn_jetValue he (J n - J').1, ((hJ n).sub hv).ae_eq] with x h4 h5
  rw [h4, h5]

end FurtherProofs.PropertyP
