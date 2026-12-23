/-
Series of perturbations on one-forms of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SecondOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.PerturbationSeries
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Series of perturbations on forms of class `L²_1`

The terms of a summable sequence of perturbations, with coefficients which are coordinates in a
Banach space, are together a map of class `C²` from forms of class `L²_1` to linear maps from the
Banach space to `L²`.

## Main results

* `FurtherProofs.InstantonKnot.contDiff_two_tsum_smulRight`: series of maps of class `C²`.
* `FurtherProofs.InstantonKnot.ae_eq_of_hasSum`: series of integrable functions at a point.
* `FurtherProofs.InstantonKnot.Perturbation.IsSummable.exists_contDiff`: the map.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold
open FurtherProofs.PropertyP (FormSpace)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

section Abstract

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **Series of maps of class `C²`** with variable coefficients. -/
theorem contDiff_two_tsum_smulRight [CompleteSpace Y] {f : ℕ → Z → Y}
    (hf : ∀ i, ContDiff ℝ 2 (f i)) {b : ℕ → ℝ≥0} (hb : Summable b) (h0 : ∀ i x, ‖f i x‖ ≤ b i)
    (h1 : ∀ i x, ‖fderiv ℝ (f i) x‖ ≤ b i)
    (h2 : ∀ i, LipschitzWith (b i) (fderiv ℝ (f i))) {c : ℕ → X →L[ℝ] ℝ} (hc : ∀ i, ‖c i‖ ≤ 1) :
    ContDiff ℝ 2 fun x => ∑' i, (c i).smulRight (f i x) := by
  have hL (i : ℕ) : ‖ContinuousLinearMap.smulRightL ℝ X Y (c i)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y =>
      (ContinuousLinearMap.norm_smulRight_apply _ _).trans_le
        (mul_le_mul_of_nonneg_right (hc i) (norm_nonneg y))
  refine contDiff_tsum (N := 2) (v := fun _ i => b i)
    (fun i => (ContinuousLinearMap.smulRightL ℝ X Y (c i)).contDiff.comp (hf i))
    (fun _ _ => NNReal.summable_coe.2 hb) fun k i x hk => ?_
  refine ((ContinuousLinearMap.smulRightL ℝ X Y (c i)).norm_iteratedFDeriv_comp_left
    (hf i).contDiffAt (by exact_mod_cast hk)).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (hL i)).trans ?_
  have hk' : k ≤ 2 := by exact_mod_cast hk
  interval_cases k
  · rw [norm_iteratedFDeriv_zero]
    exact h0 i x
  · rw [norm_iteratedFDeriv_one]
    exact h1 i x
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    exact norm_fderiv_le_of_lipschitz ℝ (h2 i)

/-- The sum of a series of integrable functions is its sum at almost every point. -/
theorem ae_eq_of_hasSum {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {f : ℕ → Lp Y p μ} {g : Lp Y p μ} (hg : HasSum f g) (ι : Y →L[ℝ] Z) {s : α → Z}
    (hs : ∀ᵐ x ∂μ, HasSum (fun i => ι (f i x)) (s x)) : ∀ᵐ x ∂μ, ι (g x) = s x := by
  obtain ⟨n, hn, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hg.tendsto_sum_nat).exists_seq_tendsto_ae
  have h1 := ae_all_iff.2 fun N : ℕ => Lp.coeFn_finsetSum (Finset.range N) f
  filter_upwards [hae, hs, h1] with x h2 h3 h4
  refine tendsto_nhds_unique ((ι.continuous.tendsto _).comp h2)
    ((h3.tendsto_sum_nat.comp hn.tendsto_atTop).congr fun i => ?_)
  refine (map_sum ι _ _).symm.trans (congrArg ι ?_)
  exact (Finset.sum_apply x _ _).symm.trans (h4 (n i)).symm

end Abstract

namespace Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {A : M → FormSpace} {L : Set M}

section Terms

variable [BoundarylessManifold I M] {P : Perturbation F} (hA : F.IsConnection A)
include hA

/-- A term with compact support is square integrable. -/
private theorem memLp_toFun [T2Space M] (hL : IsCompact L) (hP : P.support ⊆ L) :
    MemLp (fun x => imaginaryPart (P.toFun A x)) 2 T.volume :=
  imaginaryPart.comp_memLp' ((P.isSmooth hA).memLp (p := 2)
    (HasCompactSupport.intro hL fun _ hx => P.eq_zero fun h => hx (hP h)))

end Terms

variable [BoundarylessManifold I M] [T2Space M] {Q : ℕ → Perturbation F}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {c : ℕ → X →L[ℝ] ℝ} {C : ℝ≥0}

/-- **Series of perturbations on forms of class `L²_1`.** -/
theorem IsSummable.exists_contDiff (hQ : IsSummable Q L) (hc : ∀ i, ‖c i‖ ≤ 1)
    (hA : F.IsConnection A) (hC : F.imaginaryForms.IsEmbedded C) :
    ∃ S : F.imaginaryForms.jets → X →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume, ContDiff ℝ 2 S ∧
      ∀ (J : F.imaginaryForms.jets) (w : M → ImaginaryForm 4), F.imaginaryForms.IsJet J.1 w →
        ∀ u, ∀ᵐ x ∂T.volume, toForm (S J u x) =
          ∑' i, c i u • (Q i).toFun (A + fun y => toForm (w y)) x := by
  let q (i : ℕ) : Lp (ImaginaryForm 4) 2 T.volume :=
    (memLp_toFun hA hQ.isCompact (hQ.support_subset i)).toLp _
  let f (i : ℕ) (J : F.imaginaryForms.jets) : Lp (ImaginaryForm 4) 2 T.volume :=
    q i + (Q i).jetMap hA hC J
  have hf (i : ℕ) {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4}
      (hJ : F.imaginaryForms.IsJet J.1 w) :
      ∀ᵐ x ∂T.volume, toForm (f i J x) = (Q i).toFun (A + fun y => toForm (w y)) x := by
    filter_upwards [(memLp_toFun hA hQ.isCompact (hQ.support_subset i)).coeFn_toLp,
      toForm_jetMap (P := Q i) hA hC hJ, Lp.coeFn_add (q i) ((Q i).jetMap hA hC J)] with x h1 h2 h3
    rw [h3, Pi.add_apply, map_add, h2, h1,
      toForm_imaginaryPart fun j => (Q i).re_eq_zero x j hA, add_sub_cancel]
  have hd (i : ℕ) (J : F.imaginaryForms.jets) :
      HasFDerivAt (f i) ((Q i).jetDeriv hA hC J) J :=
    (hasFDerivAt_jetMap hA hC J).const_add _
  obtain ⟨V, hV⟩ : ∃ V : ℝ≥0, T.volume L ^ (1 / (2 : ℝ≥0∞).toReal) = V :=
    ⟨_, (ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      hQ.isCompact.measure_lt_top.ne)).symm⟩
  have hf0 (i : ℕ) (J : F.imaginaryForms.jets) : ‖f i J‖ ≤ (V * (Q i).bound : ℝ≥0) := by
    refine F.imaginaryForms.denseRange_smoothJet.induction_on J (isClosed_le
      (continuous_iff_continuousAt.2 fun J => (hd i J).continuousAt).norm continuous_const)
        fun w => ?_
    have h1 := hf i (MetricBundle.isJet_smoothJet w)
    have h2 := hA.add (QuaternionBundle.isConnection_toForm (F := F)
      (MetricBundle.isJet_smoothJet w).isSmooth)
    have h3 : eLpNorm (f i (F.imaginaryForms.smoothJet w)) 2 T.volume ≤
        (V * (Q i).bound : ℝ≥0) := by
      refine (eLpNorm_mono_enorm_ae (g := L.indicator fun _ => ((Q i).bound : ℝ))
        (h1.mono fun x hx => ?_)).trans_eq ?_
      · rw [← toForm.enorm_map, hx]
        by_cases hxL : x ∈ L
        · rw [indicator_of_mem hxL, Real.enorm_eq_ofReal (NNReal.coe_nonneg _),
            ENNReal.ofReal_coe_nnreal]
          exact (Q i).enorm_le x h2
        · rw [(Q i).eq_zero fun h => hxL (hQ.support_subset i h), enorm_zero]
          exact zero_le
      · rw [eLpNorm_indicator_const hQ.isCompact.measurableSet two_ne_zero ENNReal.ofNat_ne_top, hV,
          Real.enorm_eq_ofReal (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, mul_comm,
          ENNReal.coe_mul]
    exact (Lp.norm_def _).trans_le (ENNReal.toReal_mono ENNReal.coe_ne_top h3)
  let b (i : ℕ) : ℝ≥0 := V * (Q i).bound + (Q i).jetBound C
  have hb : Summable b := by
    refine (hQ.summable_bound.mul_left V).add (hQ.summable_majorant.add ?_)
    have h1 := hQ.summable_majorant.mul_right C
    refine NNReal.summable_of_le (fun i => ?_)
      (h1.mul_right (∑' i, (Q i).majorant.bound * C))
    rw [sq]
    exact mul_le_mul' le_rfl (h1.le_tsum i fun _ _ => zero_le)
  have h2 := contDiff_two_tsum_smulRight (f := f) (b := b) (c := c)
    (fun i => contDiff_const.add (contDiff_two_jetMap hA hC)) hb ?_ ?_ ?_ hc
  · refine ⟨_, h2, fun J w hJ u => ?_⟩
    have h3 : Summable fun i => (c i).smulRight (f i J) := by
      refine .of_norm_bounded (NNReal.summable_coe.2 hb) fun i => ?_
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hc i)).trans
        ((hf0 i J).trans (NNReal.coe_le_coe.2 le_self_add))
    have h4 := (ContinuousLinearMap.apply ℝ (Lp (ImaginaryForm 4) 2 T.volume) u).hasSum h3.hasSum
    refine ae_eq_of_hasSum h4 toForm.toContinuousLinearMap ?_
    have ht : 0 < 1 + ‖u‖₊ := by positivity
    have h5 (i : ℕ) : ‖c i u‖₊ ≤ 1 + ‖u‖₊ :=
      le_add_of_nonneg_of_le zero_le_one
        (show ‖c i u‖ ≤ ‖u‖ by simpa using (c i).le_of_opNorm_le (hc i) u)
    have h6 := hasSum_toFun (hQ.rescale ht h5 fun i => (h5 i).trans
      (le_self_pow₀ le_self_add three_ne_zero)) (hA.add (QuaternionBundle.isConnection_toForm
        (F := F) hJ.isSmooth))
    filter_upwards [ae_all_iff.2 fun i => hf i hJ, ae_all_iff.2 fun i =>
      Lp.coeFn_smul (c i u) (f i J)] with x h7 h8
    refine (h6 x).congr fun s => Finset.sum_congr rfl fun i _ => .symm ?_
    refine (congrArg toForm (h8 i)).trans ?_
    rw [Pi.smul_apply, map_smul, h7]
    rfl
  · exact fun i J => (hf0 i J).trans (NNReal.coe_le_coe.2 le_self_add)
  · refine fun i J => ((hd i J).fderiv ▸ ContinuousLinearMap.opNorm_le_bound _
      (NNReal.coe_nonneg _) fun K => (norm_jetDeriv_apply_le hA hC J K).trans ?_)
    refine mul_le_mul (NNReal.coe_le_coe.2 ?_) (MetricBundle.norm_jetValue_le K) (norm_nonneg _)
      (NNReal.coe_nonneg _)
    exact le_self_add.trans le_add_self
  · refine fun i => .of_dist_le_mul fun J J' => ?_
    rw [(hd i J).fderiv, (hd i J').fderiv, dist_eq_norm, dist_eq_norm]
    exact (norm_jetDeriv_sub_le hA hC J J').trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 le_add_self) (norm_nonneg _))

end Perturbation

end FurtherProofs.InstantonKnot
