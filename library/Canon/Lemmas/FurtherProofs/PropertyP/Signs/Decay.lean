/-
Multiplication by decaying fields as a limit of operators of finite rank.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Local
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Decay.Core

/-!
# Multiplication by decaying fields

Let functions of class `L²_1` be in `L⁴`.  Then multiplication by a continuous field of linear maps
of class `L⁴` is a limit of operators of finite rank from `L²_1` to `L²`.

## Main results

* `FurtherProofs.PropertyP.mem_approximable_of_memLp_four`: multiplication by a decaying field.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open MeasureTheory Set Manifold Filter
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {G : Type*} [Group G] [MulAction G M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {s : G → W →L[ℝ] W} {W₀ : Submodule ℝ W}

/-- **Multiplication by a decaying field** is a limit of operators of finite rank. -/
theorem mem_approximable_of_memLp_four
    {T : TwistedJets r V₀ he →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)} {κ : M → V →L[ℝ] W}
    (hκ : Continuous κ) (hκ4 : MemLp κ 4 (frameVolume e)) {C : ℝ≥0}
    (hC : ∀ J : TwistedJets r V₀ he,
      eLpNorm (fun x => (J.1.1 x).1) 4 (frameVolume e) ≤ C * ‖J‖ₑ)
    (hT : ∀ J, (T J).1 =ᵐ[frameVolume e] fun x => κ x (J.1.1 x).1) :
    T ∈ approximable (TwistedJets r V₀ he) (TwistedLp s W₀ 2 (frameVolume e)) := by
  let i : TwistedJets r V₀ he →L[ℝ] ↥(frameSobolevJets V he) := (twistedJets r V₀ he).subtypeL
  let j : TwistedLp s W₀ 2 (frameVolume e) →L[ℝ] Lp W 2 (frameVolume e) :=
    (twistedLp s W₀ 2 (frameVolume e)).subtypeL
  have key : ∀ ε : ℝ, 0 < ε → ∃ F : TwistedJets r V₀ he →L[ℝ] Lp W 2 (frameVolume e),
      IsCompactOperator F ∧ ∀ J, ‖(j ∘L T - F) J‖ ≤ ε * ‖J‖ := fun ε hε => by
    obtain ⟨K, hK, hKε⟩ := exists_isCompact_eLpNorm_compl_le hκ4 (by simp) (by simp)
      (ε := ENNReal.ofReal (ε / (C + 1))) (by simpa using by positivity)
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.compl] at hKε
    obtain ⟨θ, hθ, hθc, hθ1⟩ := exists_isBoundedCutoff he hK
    obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hκ.continuousOn
    have hκK : MemLp (K.indicator κ) ∞ (frameVolume e) :=
      memLp_top_of_bound (hκ.aestronglyMeasurable.indicator hK.measurableSet) (max D 0)
        (ae_of_all _ fun x => by
          by_cases hx : x ∈ K
          · simpa [hx] using .inl (hD x hx)
          · simp [hx])
    refine ⟨fieldMulL (frameVolume e) _ hκK ∘L (jetValue he V ∘L jetSmul he hθ) ∘L i,
      ((isCompactOperator_jetValue_jetSmul hθ hθc).comp_clm i).clm_comp
        (fieldMulL (frameVolume e) _ hκK), fun J => ?_⟩
    have h1 : (T J).1 - fieldMulL (frameVolume e) _ hκK (jetValue he V (jetSmul he hθ J.1))
        =ᵐ[frameVolume e] fun x => Kᶜ.indicator κ x (J.1.1 x).1 := by
      filter_upwards [Lp.coeFn_sub (T J).1 (fieldMulL (frameVolume e) _ hκK
        (jetValue he V (jetSmul he hθ J.1))), hT J, coeFn_fieldMulL hκK
        (jetValue he V (jetSmul he hθ J.1)), coeFn_jetValue he (jetSmul he hθ J.1),
        coeFn_jetSmul he hθ J.1] with x h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, h3, h4, h5]
      by_cases hx : x ∈ K
      · simp [hx, hθ1 x hx]
      · simp [hx]
    have h2 : eLpNorm (fun x => Kᶜ.indicator κ x (J.1.1 x).1) 2 (frameVolume e) ≤
        ENNReal.ofReal (ε / (C + 1)) * (C * ‖J‖ₑ) := by
      have h442 : ENNReal.HolderTriple 4 4 2 := SeibergWitten.holderTriple_four
      have h3 := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 4) (q := 4) (r := 2)
        (hκ4.1.indicator hK.measurableSet.compl) (Lp.aestronglyMeasurable J.1.1).fst
        (fun (A : V →L[ℝ] W) v => A v) 1 (ae_of_all _ fun x => by
          rw [one_mul]
          exact (Kᶜ.indicator κ x).le_opNNNorm _)
      rw [ENNReal.coe_one, one_mul] at h3
      exact h3.trans (mul_le_mul' hKε (hC J))
    have h3 : ENNReal.ofReal (ε / (C + 1)) * (C * ‖J‖ₑ) ≤ ENNReal.ofReal (ε * ‖J‖) := by
      rw [← ofReal_norm J, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, div_mul_eq_mul_div]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (norm_nonneg J))
      rw [div_le_iff₀ (by positivity)]
      nlinarith [C.coe_nonneg]
    have h4 : ‖(T J).1 - fieldMulL (frameVolume e) _ hκK (jetValue he V (jetSmul he hθ J.1))‖ ≤
        ε * ‖J‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae h1]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h2.trans h3)
    exact h4
  choose F hF hTF using fun n : ℕ => key (1 / (n + 1)) Nat.one_div_pos_of_nat
  have hlim : Tendsto F atTop (𝓝 (j ∘L T)) := by
    refine (tendsto_iff_norm_sub_tendsto_zero (f := F) (b := j ∘L T)).2 ?_
    refine squeeze_zero (fun n => norm_nonneg (F n - j ∘L T)) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine (norm_sub_rev (F n) (j ∘L T)).trans_le ?_
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (hTF n)
  have hj : IsCompactOperator (j ∘L T) :=
    isCompactOperator_of_tendsto (F := F) (l := atTop) hlim (Eventually.of_forall hF)
  have h1 := hj.codRestrict (V := twistedLp s W₀ 2 (frameVolume e)) (fun J => (T J).2)
    (isClosed_twistedLp W₀.closed_of_finiteDimensional)
  exact mem_approximable_of_isCompactOperator h1

end FurtherProofs.PropertyP
