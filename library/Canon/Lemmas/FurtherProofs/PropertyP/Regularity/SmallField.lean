/-
Weak solutions of systems of Dirac type with a potential which is small in `L⁴`.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.FormalAdjoint
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.SmallTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.WeakSolution

/-!
# Potentials which are small in `L⁴`

In dimension four the quadratic part of the equation of anti-self-duality is a potential in `L⁴`,
which is of the order of the operator.  If it is small, square integrable weak solutions are still
of class `L²_1`.

## Main results

* `FurtherProofs.PropertyP.exists_mul_of_memLp_four`: the potential as an operator.
* `FurtherProofs.PropertyP.exists_jet_of_smallField`: weak solutions are of class `L²_1`.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

variable [BoundarylessManifold I M] {he : IsLocalFrameOn I E ∞ e univ} {γ : ι → V →L[ℝ] W}

omit [FiniteDimensional ℝ W] in
/-- Multiplication of functions of class `L²_1` by a field in `L⁴`, if their values are in `L⁴`. -/
theorem exists_mul_of_memLp_four {S : ℝ≥0}
    (hS : ∀ J : ↥(frameSobolevJets V he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ‖J‖ₑ)
    {b : M → V →L[ℝ] W} (hb : MemLp b 4 (frameVolume e)) :
    ∃ β : ↥(frameSobolevJets V he) →L[ℝ] Lp W 2 (frameVolume e),
      (∀ J, β J =ᵐ[frameVolume e] fun x => b x (J.1 x).1) ∧
        ∀ J, ‖β J‖ ≤ S * (eLpNorm b 4 (frameVolume e)).toReal * ‖J‖ := by
  have hJm : ∀ J : ↥(frameSobolevJets V he),
      AEStronglyMeasurable (fun x => (J.1 x).1) (frameVolume e) := fun J =>
    ((ContinuousLinearMap.fst ℝ V (ι → V)).comp_memLp' (Lp.memLp J.1)).1
  have hle : ∀ J : ↥(frameSobolevJets V he),
      eLpNorm (fun x => b x (J.1 x).1) 2 (frameVolume e) ≤
        eLpNorm b 4 (frameVolume e) * (S * ‖J‖ₑ) := fun J => by
    have h1 : eLpNorm (fun x => b x (J.1 x).1) 2 (frameVolume e) ≤
        eLpNorm (fun x => ‖b x‖ₑ * ‖(J.1 x).1‖ₑ) 2 (frameVolume e) :=
      eLpNorm_mono_enorm fun x => by
        rw [enorm_eq_self]
        exact (b x).le_opENorm _
    refine h1.trans ((eLpNorm_mul_le_two hb.1.enorm (hJm J).enorm).trans ?_)
    rw [eLpNorm_enorm, eLpNorm_enorm]
    exact mul_le_mul_right (hS J) _
  have hm : ∀ J : ↥(frameSobolevJets V he), MemLp (fun x => b x (J.1 x).1) 2 (frameVolume e) :=
    fun J => ⟨isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hb.1.prodMk (hJm J)), (hle J).trans_lt (ENNReal.mul_lt_top hb.2
        (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top))⟩
  have hn : ∀ J, ‖(hm J).toLp _‖ ≤ S * (eLpNorm b 4 (frameVolume e)).toReal * ‖J‖ := fun J => by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hb.2.ne
      (ENNReal.mul_ne_top ENNReal.coe_ne_top enorm_ne_top)) (hle J)
    rw [Lp.norm_toLp]
    refine h1.trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_enorm]
    ring
  refine ⟨LinearMap.mkContinuous
    { toFun := fun J => (hm J).toLp _
      map_add' := fun J K => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add J.1 K.1] with x hx
        rw [Submodule.coe_add, hx]
        exact map_add (b x) _ _
      map_smul' := fun c J => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c J.1] with x hx
        rw [Submodule.coe_smul, hx]
        exact map_smul (b x) _ _ }
    (S * (eLpNorm b 4 (frameVolume e)).toReal) hn, fun J => (hm J).coeFn_toLp, hn⟩

variable [T2Space M] [SigmaCompactSpace M] [DecidableEq ι]

/-- **Weak solutions with a potential which is small in `L⁴`** are of class `L²_1`. -/
theorem exists_jet_of_smallField {τ : M → ℝ} (hτ : IsExhaustion e τ) (hγ : IsDiracSymbol γ)
    {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) {S : ℝ≥0}
    (hV : ∀ J : ↥(frameSobolevJets V he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ‖J‖ₑ)
    (hW : ∀ J : ↥(frameSobolevJets W he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ‖J‖ₑ) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ b : M → V →L[ℝ] W, MemLp b 4 (frameVolume e) →
      eLpNorm b 4 (frameVolume e) ≤ ε → ∀ (h : M → V) (k : M → W), MemLp h 2 (frameVolume e) →
        MemLp k 2 (frameVolume e) → IsWeakSolution he γ h (fun x => k x - b x (h x)) →
          ∃ J : ↥(frameSobolevJets V he), (∀ᵐ x ∂frameVolume e, (J.1 x).1 = h x) ∧
            ∀ᵐ x ∂frameVolume e, ∑ i, γ i ((J.1 x).2 i) = k x - b x (h x) := by
  have := completeSpace_frameSobolevJets (V := V) he
  have := completeSpace_frameSobolevJets (V := W) he
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ≥0, (∀ J : ↥(frameSobolevJets V he),
      ‖J‖ ≤ c * (‖diracOperator he γ 0 J‖ + ‖jetValue he V J‖)) ∧
      ∀ K : ↥(frameSobolevJets W he), ‖K‖ ≤ c * (‖formalAdjoint hN γ 0 K‖ + ‖jetValue he W K‖) := by
    set B := ContinuousLinearMap.adjoint
      (0 : Lp V 2 (frameVolume e) →L[ℝ] Lp W 2 (frameVolume e)) -
        fieldMulL (frameVolume e) _ (memLp_top_divergence hN γ)
    set c₁ := diracConstant γ N * (1 + ‖(0 : Lp V 2 (frameVolume e) →L[ℝ] Lp W 2 (frameVolume e))‖)
    set c₂ := diracConstant (fun i => -ContinuousLinearMap.adjoint (γ i)) N * (1 + ‖B‖)
    refine ⟨(max c₁ c₂).toNNReal, fun J => ?_, fun K => ?_⟩
    · exact (norm_le_diracOperator hτ hγ hN 0 J).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (Real.le_coe_toNNReal _)) (by positivity))
    · exact (norm_le_diracOperator hτ hγ.adjoint hN B K).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (Real.le_coe_toNNReal _)) (by positivity))
  refine ⟨(4 * (c * S + 1))⁻¹, by positivity, fun b hb hbε h k hh hk hweak => ?_⟩
  set b' : M → W →L[ℝ] V := fun x => ContinuousLinearMap.adjoint (b x)
  have hb' : MemLp b' 4 (frameVolume e) := hb.of_le
    ((LinearIsometryEquiv.continuous ContinuousLinearMap.adjoint).comp_aestronglyMeasurable hb.1)
    (ae_of_all _ fun x => (LinearIsometryEquiv.norm_map _ (b x)).le)
  have hbε' : eLpNorm b' 4 (frameVolume e) ≤ ((4 * (c * S + 1))⁻¹ : ℝ≥0) :=
    (eLpNorm_mono fun x => (LinearIsometryEquiv.norm_map _ (b x)).le).trans hbε
  obtain ⟨β, hβ, hβn⟩ := exists_mul_of_memLp_four hV hb
  obtain ⟨β', hβ', hβn'⟩ := exists_mul_of_memLp_four hW hb'
  have hadj := isAdjointPair_diracOperator hτ hγ hN
    (0 : Lp V 2 (frameVolume e) →L[ℝ] Lp W 2 (frameVolume e))
  have hββ' : ∀ J K, ⟪β J, jetValue he W K⟫ = ⟪jetValue he V J, β' K⟫ := fun J K => by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hβ J, hβ' K, coeFn_jetValue he J, coeFn_jetValue he K] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, ContinuousLinearMap.adjoint_inner_right]
  have hweak' : ∀ K : ↥(frameSobolevJets W he),
      ⟪hh.toLp h, formalAdjoint hN γ 0 K + β' K⟫ = ⟪hk.toLp k, jetValue he W K⟫ := by
    refine hτ.induction_on_smooth (isClosed_eq (continuous_const.inner
      ((formalAdjoint hN γ 0).continuous.add β'.continuous))
      (continuous_const.inner (jetValue he W).continuous)) fun K φ hφ hφc hK => ?_
    have e1 : ⟪hh.toLp h, formalAdjoint hN γ 0 K⟫ =
        ∫ x, ⟪k x - b x (h x), φ x⟫ ∂frameVolume e := by
      rw [hweak φ hφ hφc, L2.inner_def, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp, coeFn_formalAdjoint (γ := γ) (B := 0) hN K, hK,
        Lp.coeFn_zero V 2 (frameVolume e)] with x h1 h2 h3 h4
      rw [h1, h2, h3, map_zero, _root_.zero_apply, h4, Pi.zero_apply, zero_sub, inner_neg_right,
        inner_sum]
      simp only [ContinuousLinearMap.adjoint_inner_right]
    have e2 : ⟪hk.toLp k, jetValue he W K⟫ - ⟪hh.toLp h, β' K⟫ =
        ∫ x, ⟪k x - b x (h x), φ x⟫ ∂frameVolume e := by
      rw [L2.inner_def, L2.inner_def, ← integral_sub (L2.integrable_inner _ _)
        (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp, hk.coeFn_toLp, hβ' K, coeFn_jetValue he K, hK]
        with x h1 h2 h3 h4 h5
      rw [h1, h2, h3, h4, h5, ContinuousLinearMap.adjoint_inner_right, inner_sub_left]
    rw [inner_add_right, e1, ← e2, sub_add_cancel]
  have hS0 : ∀ a : ℝ≥0∞, a ≤ ((4 * (c * S + 1))⁻¹ : ℝ≥0) → ∀ r : ℝ, 0 ≤ r →
      S * a.toReal * r ≤ S * ((4 * (c * S + 1))⁻¹ : ℝ≥0) * r := fun a ha r hr =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_le_coe_of_le_coe ha) S.coe_nonneg) hr
  have hsmall : 4 * ((c : ℝ) * (S * ((4 * (c * S + 1))⁻¹ : ℝ≥0))) ≤ 1 := by
    push_cast
    have h1 : (0 : ℝ) < 4 * (c * S + 1) := by positivity
    rw [← mul_assoc, ← mul_assoc, ← div_eq_mul_inv, div_le_one h1]
    linarith
  obtain ⟨J, hJ, hJT⟩ := hadj.exists_eq_of_small c.coe_nonneg hc0 hc hββ' (by positivity)
    (fun J => (hβn J).trans (hS0 _ hbε _ (norm_nonneg _)))
    (fun K => (hβn' K).trans (hS0 _ hbε' _ (norm_nonneg _))) hsmall hweak'
  have e1 := coeFn_jetValue he J
  rw [hJ] at e1
  have e2 : ∀ᵐ x ∂frameVolume e, (J.1 x).1 = h x := by
    filter_upwards [e1, hh.coeFn_toLp] with x h1 h2
    rw [← h1, h2]
  refine ⟨J, e2, ?_⟩
  filter_upwards [e2, hβ J, coeFn_diracOperator_zero (γ := γ) J, hk.coeFn_toLp,
    Lp.coeFn_add (diracOperator he γ 0 J) (β J)] with x h1 h2 h3 h4 h5
  rw [hJT, h4, Pi.add_apply, h2, h3, h1] at h5
  rw [h5, add_sub_cancel_right]

end FurtherProofs.PropertyP
