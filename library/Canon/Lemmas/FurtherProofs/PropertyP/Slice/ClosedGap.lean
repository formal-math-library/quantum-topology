/-
Connections without parallel functions on closed manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.CovariantProjection
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Smooth

/-!
# Connections without parallel functions on closed manifolds

Let a connection on a closed manifold have no parallel twisted functions with imaginary values.
Then twisted functions are bounded in `L²` by their covariant derivatives.

## Main result

* `FurtherProofs.PropertyP.exists_eLpNorm_le_sum_covDeriv`: the bound.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {A : ι → M → ℍ[ℝ]}

/-- The bracket with the coefficients of a connection. -/
private def bracketField (A : ι → M → ℍ[ℝ]) (i : ι) (x : M) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (A i x) - ContinuousLinearMap.mul ℝ ℍ[ℝ] (A i x)

private theorem contMDiff_bracketField (hA : IsConnection I q A) (i : ι) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ (bracketField A i) :=
  ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contDiff.comp_contMDiff (hA i).1).sub
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contDiff.comp_contMDiff (hA i).1)

/-- The derivatives in terms of the covariant derivatives. -/
private theorem frameDeriv_eq_covDeriv_add (A : ι → M → ℍ[ℝ]) (h : M → ℍ[ℝ]) (i : ι) :
    frameDeriv e i h = covDeriv e A h i + fun x => bracketField A i x (h x) := by
  funext x
  simp only [Pi.add_apply, covDeriv, bracketField, Ring.lie_def, sub_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
  abel

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Fintype ι]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [Fintype ι] in
private theorem continuous_covDeriv (he : IsLocalFrameOn I E ∞ e univ) (hA : IsConnection I q A)
    {h : M → ℍ[ℝ]} (hh : IsTwistedTest I q h) (i : ι) : Continuous (covDeriv e A h i) :=
  (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hh.contMDiff
    (by simp)).add (((hA i).1.continuous.mul hh.contMDiff.continuous).sub
      (hh.contMDiff.continuous.mul (hA i).1.continuous))

/-- The derivatives are bounded in terms of the covariant derivatives. -/
private theorem exists_sum_eLpNorm_frameDeriv_le (he : IsLocalFrameOn I E ∞ e univ)
    (hA : IsConnection I q A) : ∃ B : ℝ≥0, ∀ h, IsTwistedTest I q h → ∀ i,
      eLpNorm (frameDeriv e i h) 2 (frameVolume e) ≤
        eLpNorm (covDeriv e A h i) 2 (frameVolume e) + B * eLpNorm h 2 (frameVolume e) := by
  choose C hC using fun i => (HasCompactSupport.of_compactSpace
    (A i)).exists_bound_of_continuous (hA i).1.continuous
  refine ⟨∑ i, (2 * C i).toNNReal, fun h hh i => ?_⟩
  have hhc := hh.contMDiff.continuous
  have h1 : eLpNorm (fun x => bracketField A i x (h x)) 2 (frameVolume e) ≤
      ENNReal.ofReal (2 * C i) * eLpNorm h 2 (frameVolume e) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2
    show ‖h x * A i x - A i x * h x‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    nlinarith [hC i x, norm_nonneg (h x), norm_nonneg (A i x)]
  rw [frameDeriv_eq_covDeriv_add]
  refine (eLpNorm_add_le (continuous_covDeriv he hA hh i).aestronglyMeasurable
    ((hhc.mul (hA i).1.continuous).sub ((hA i).1.continuous.mul hhc)).aestronglyMeasurable
      one_le_two).trans (add_le_add le_rfl (h1.trans (mul_le_mul' ?_ le_rfl)))
  exact ENNReal.coe_le_coe.2 (Finset.single_le_sum (f := fun i => (2 * C i).toNNReal)
    (fun _ _ => zero_le) (Finset.mem_univ i))

variable [BoundarylessManifold I M] [T2Space M] [Countable G]

/-- A sequence of functions of norm one whose covariant derivatives tend to zero has a parallel
limit. -/
private theorem exists_parallel_of_tendsto (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (hA : IsConnection I q A) {k : ℕ → M → ℍ[ℝ]}
    (hk : ∀ n, IsTwistedTest I q (k n)) (hk1 : ∀ n, eLpNorm (k n) 2 (frameVolume e) = 1)
    (hkD : ∀ n i, eLpNorm (covDeriv e A (k n) i) 2 (frameVolume e) ≤ (n + 1 : ℝ≥0∞)⁻¹) :
    ∃ h, IsTwistedTest I q h ∧ (∀ i x, covDeriv e A h i x = 0) ∧ h ≠ 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  set μ := frameVolume e
  have hm {f : M → ℍ[ℝ]} (hf : Continuous f) : MemLp f 2 μ :=
    hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hkm (n : ℕ) : MemLp (k n) 2 μ := hm (hk n).contMDiff.continuous
  have hL := contMDiff_bracketField hA
  obtain ⟨B, hB⟩ := exists_sum_eLpNorm_frameDeriv_le he hA
  obtain ⟨φ, F, hφ, hF, hlim⟩ := SobolevEmbedding.exists_subseq_tendsto_eLpNorm he (f := k)
    (g := fun n i => frameDeriv e i (k n)) hkm (A := 1 + ∑ _i : ι, (1 + B)) (fun n i =>
      hm (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous
        (hk n).contMDiff (by simp))) (fun n i => isWeakFrameDeriv_frameDeriv he i
        ((hk n).contMDiff.of_le (by simp))) fun n => by
      push_cast
      refine add_le_add (hk1 n).le (Finset.sum_le_sum fun i _ => (hB _ (hk n) i).trans
        (add_le_add ((hkD n i).trans (ENNReal.inv_le_one.2 le_add_self)) ?_))
      rw [hk1, mul_one]
  have c1 : ConvergesInMean 2 μ (fun n => k (φ n)) F := ⟨fun n => hkm _, hF, hlim⟩
  have hD (i : ι) : Tendsto (fun n => eLpNorm (covDeriv e A (k (φ n)) i - 0) 2 μ) atTop (𝓝 0) := by
    simp only [sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n : ℕ => (n + 1 : ℝ≥0∞)⁻¹) ?_ (fun _ => zero_le) fun n => (hkD _ i).trans ?_
    · exact ((tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero).congr fun n => by
        push_cast
        rfl
    · exact ENNReal.inv_le_inv.2 (by exact_mod_cast add_le_add_left (hφ.id_le n) 1)
  have c2 (i : ι) : ConvergesInMean 2 μ (fun n => frameDeriv e i (k (φ n)))
      fun x => bracketField A i x (F x) := by
    have h1 : ConvergesInMean 2 μ (fun n => covDeriv e A (k (φ n)) i) 0 :=
      ⟨fun n => hm (continuous_covDeriv he hA (hk _) i), MemLp.zero, hD i⟩
    exact (h1.add (c1.clm_field (hL i).continuous)).congr (fun n => ae_of_all _ fun x =>
      congrFun (frameDeriv_eq_covDeriv_add A (k (φ n)) i).symm x) (ae_of_all _ fun x => zero_add _)
  obtain ⟨v, hv, hFv, hdv⟩ := IsLocalJet.exists_contMDiff (he := he) hL (f := F)
    ⟨fun K _ => hF.restrict K, fun i K _ => (c2 i).2.1.restrict K, fun i =>
      isWeakFrameDeriv_of_convergesLocally (fun n => isWeakFrameDeriv_frameDeriv he i
        ((hk (φ n)).contMDiff.of_le (by simp))) (ConvergesLocally.of_two c1.convergesLocally)
          (ConvergesLocally.of_two (c2 i).convergesLocally)⟩
  obtain ⟨ψ, hψ, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun n => (c1.1 n).1)
    c1.2.1.1 c1.2.2).exists_seq_tendsto_ae
  have hae' : ∀ᵐ x ∂μ, Tendsto (fun n => k (φ (ψ n)) x) atTop (𝓝 (v x)) := by
    filter_upwards [hae, hFv] with x hx hx'
    rwa [← hx']
  refine ⟨v, ⟨hv, HasCompactSupport.of_compactSpace v, congrFun (f := fun x => (v x).re)
    (g := fun _ => 0) ((Continuous.ae_eq_iff_eq μ (Quaternion.continuous_re.comp hv.continuous)
      continuous_const).1 ?_), fun g => congrFun (f := fun x => v (g • x))
        (g := fun x => q g * v x * (q g)⁻¹) ((Continuous.ae_eq_iff_eq μ (hv.continuous.comp
          (ht.contMDiff_smul g).continuous) ((continuous_const.mul hv.continuous).mul
            continuous_const)).1 ?_)⟩, fun i x => ?_, fun h => ?_⟩
  · filter_upwards [hae'] with x hx
    exact tendsto_nhds_unique ((Quaternion.continuous_re.tendsto _).comp hx)
      (tendsto_const_nhds.congr fun n => ((hk _).re_eq_zero x).symm)
  · filter_upwards [hae', ht.ae_smul hae'] with x hx hx'
    exact tendsto_nhds_unique ((hx' g).congr fun n => (hk _).isTwisted g x)
      ((hx.const_mul (q g)).mul_const _)
  · have h1 := congrFun (frameDeriv_eq_covDeriv_add (e := e) A v i) x
    rw [hdv, Pi.add_apply] at h1
    exact (right_eq_add.1 h1)
  · refine one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_) hlim)
    rw [← hk1 (φ n)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hFv] with x hx
    rw [Pi.sub_apply, hx, h, Pi.zero_apply, sub_zero]

/-- **Connections without parallel functions on closed manifolds** bound twisted functions by their
covariant derivatives. -/
theorem exists_eLpNorm_le_sum_covDeriv (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hA : IsConnection I q A)
    (h0 : ∀ h, IsTwistedTest I q h → (∀ i x, covDeriv e A h i x = 0) → h = 0) :
    ∃ C : ℝ≥0, ∀ h, IsTwistedTest I q h →
      eLpNorm h 2 (frameVolume e) ≤ C * ∑ i, eLpNorm (covDeriv e A h i) 2 (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  set μ := frameVolume e
  by_contra! hcon
  have hseq (n : ℕ) : ∃ h, IsTwistedTest I q h ∧ eLpNorm h 2 μ = 1 ∧
      ∀ i, eLpNorm (covDeriv e A h i) 2 μ ≤ (n + 1 : ℝ≥0∞)⁻¹ := by
    obtain ⟨h, hh, hlt⟩ := hcon (n + 1)
    have h1 : eLpNorm h 2 μ ≠ 0 := hlt.ne_bot
    have h2 : eLpNorm h 2 μ ≠ ⊤ :=
      (hh.contMDiff.continuous.memLp_of_hasCompactSupport hh.hasCompactSupport).2.ne
    set c := (eLpNorm h 2 μ).toReal⁻¹
    have hc : ‖c‖ₑ = (eLpNorm h 2 μ)⁻¹ := by
      rw [Real.enorm_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos
        (ENNReal.toReal_pos h1 h2), ENNReal.ofReal_toReal h2]
    refine ⟨c • h, hh.smul c, ?_, fun i => ?_⟩
    · rw [eLpNorm_const_smul, hc, ENNReal.inv_mul_cancel h1 h2]
    · have h3 : covDeriv e A (c • h) i = c • covDeriv e A h i := funext fun x => by
        have h4 : frameDeriv e i (c • h) x = c • frameDeriv e i h x :=
          frameDeriv_clm_apply e i (c • ContinuousLinearMap.id ℝ ℍ[ℝ])
            (hh.contMDiff.mdifferentiableAt (by simp))
        simp only [covDeriv, h4, Pi.smul_apply, smul_add, Ring.lie_def, mul_smul_comm,
          smul_mul_assoc, smul_sub]
      rw [h3, eLpNorm_const_smul, hc, ← ENNReal.div_eq_inv_mul, ENNReal.div_le_iff h1 h2,
        ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
      refine le_trans (mul_le_mul' le_rfl (Finset.single_le_sum
        (f := fun i => eLpNorm (covDeriv e A h i) 2 μ) (fun _ _ => zero_le)
          (Finset.mem_univ i))) ?_
      exact_mod_cast hlt.le
  choose k hk hk1 hkD using hseq
  obtain ⟨h, hh, hhD, hne⟩ := exists_parallel_of_tendsto he ht hA hk hk1 hkD
  exact hne (h0 h hh hhD)

end FurtherProofs.PropertyP
