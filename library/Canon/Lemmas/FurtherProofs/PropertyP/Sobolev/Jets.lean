/-
The inequality of Sobolev for functions of class `L²_1` on framed manifolds of dimension four.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Algebra
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Exhaustion
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Compact
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Kato
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Functions of class `L²_1` in dimension four

The inequality of Sobolev passes from smooth functions with compact support to their limits in
`L²_1`.  So the values of jets of class `L²_1` lie in `L⁴`, and so do functions of class `L²_1`
which vanish outside a compact set.

## Main results

* `FurtherProofs.PropertyP.IsSobolevPiece.eLpNorm_four_le`: jets with compact support.
* `FurtherProofs.PropertyP.IsExhaustion.eLpNorm_four_le`: all jets.
* `FurtherProofs.PropertyP.memLp_four_of_memFrameL2Sobolev`: functions of class `L²_1`.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}

section Closed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Bounds of the values of jets in `L⁴` pass to limits. -/
theorem isClosed_setOf_eLpNorm_four_le (c : ℝ≥0) :
    IsClosed {J : ↥(frameSobolevJets V he) |
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ c * ‖J‖ₑ} := by
  refine isSeqClosed_iff_isClosed.1 fun J K hJ hK => ?_
  have h1 : Tendsto (fun n => (J n).1) atTop (𝓝 K.1) := (tendsto_subtype_rng.1 hK)
  obtain ⟨φ, hφ, hlim⟩ :=
    (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  have h2 : Tendsto (fun n => (c : ℝ≥0∞) * ‖J (φ n)‖ₑ) atTop (𝓝 (c * ‖K‖ₑ)) :=
    ENNReal.Tendsto.const_mul (hK.comp hφ.tendsto_atTop).enorm (Or.inr ENNReal.coe_ne_top)
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun n x => ((J (φ n)).1 x).1)
    (fun n => (Lp.aestronglyMeasurable _).fst) (fun x => (K.1 x).1) ?_).trans
    ((liminf_le_liminf (Eventually.of_forall fun n => hJ (φ n))).trans_eq h2.liminf_eq)
  filter_upwards [hlim] with x hx using (continuous_fst.tendsto _).comp hx

end Closed

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : Set M} {C : ℝ≥0}

/-- The inequality for the jet of a smooth function. -/
private theorem eLpNorm_four_le_of_smooth (h : IsSobolevPiece I e S C)
    {J : ↥(frameSobolevJets V he)} {w : M → V} (hw : ContMDiff I 𝓘(ℝ, V) ∞ w)
    (hc : HasCompactSupport w) (hs : tsupport w ⊆ S)
    (hJ : ∀ᵐ x ∂frameVolume e, J.1 x = (w x, fun i => frameDeriv e i w x)) :
    eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤
      (C * (1 + Fintype.card ι) ^ 2 + 1 : ℝ≥0) * ‖J‖ₑ := by
  set D : ℝ≥0 := C * (1 + Fintype.card ι) ^ 2 + 1
  have hD : C * (1 + Fintype.card ι) ^ 2 ≤ D ^ 4 :=
    le_self_add.trans (le_self_pow₀ le_add_self four_ne_zero)
  have h1 : ∫⁻ x, (‖w x‖ₑ ^ 2 + ∑ i, ‖‖frameDeriv e i w x‖‖ₑ ^ 2) ∂frameVolume e ≤
      (1 + Fintype.card ι) * ‖J‖ₑ ^ 2 := by
    have h2 : ‖J‖ₑ ^ 2 = ∫⁻ x, ‖J.1 x‖ₑ ^ 2 ∂frameVolume e := by
      rw [← eLpNorm_pow_eq_lintegral]
      exact congrArg (· ^ 2) (Lp.enorm_def J.1)
    rw [h2, ← lintegral_const_mul'' _ ((Lp.aestronglyMeasurable _).enorm.pow_const 2)]
    refine lintegral_mono_ae ?_
    filter_upwards [hJ] with x hx
    have h3 : ‖w x‖ₑ ≤ ‖J.1 x‖ₑ := by
      rw [hx, ← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_fst_le (w x, fun i => frameDeriv e i w x))
    have h4 (i : ι) : ‖‖frameDeriv e i w x‖‖ₑ ≤ ‖J.1 x‖ₑ := by
      rw [hx, enorm_norm, ← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_le_pi_norm (fun i => frameDeriv e i w x) i).trans
        (norm_snd_le (w x, fun i => frameDeriv e i w x)))
    rw [add_mul, one_mul]
    refine add_le_add (pow_le_pow_left' h3 2) ((Finset.sum_le_sum fun i _ =>
      pow_le_pow_left' (h4 i) 2).trans (le_of_eq ?_))
    simp
  have h5 : eLpNorm w 4 (frameVolume e) ^ 4 ≤ (D * ‖J‖ₑ) ^ 4 :=
    calc eLpNorm w 4 (frameVolume e) ^ 4
        = ∫⁻ x, ‖w x‖ₑ ^ 4 ∂frameVolume e := eLpNorm_pow_eq_lintegral w _ 4
      _ ≤ C * ((1 + Fintype.card ι) * ‖J‖ₑ ^ 2) ^ 2 :=
          (h.lintegral_pow_four_le hw hc hs (g := fun i x => ‖frameDeriv e i w x‖) fun i x => by
            rw [abs_norm]
            exact abs_real_inner_le_norm _ _).trans (by gcongr)
      _ = (C * (1 + Fintype.card ι) ^ 2 : ℝ≥0) * ‖J‖ₑ ^ 4 := by
          push_cast
          ring
      _ ≤ (D ^ 4 : ℝ≥0) * ‖J‖ₑ ^ 4 := by gcongr
      _ = _ := by rw [mul_pow, ENNReal.coe_pow]
  refine (eLpNorm_congr_ae ?_).trans_le ((ENNReal.pow_le_pow_left_iff four_ne_zero).1 h5)
  filter_upwards [hJ] with x hx
  rw [hx]

variable [T2Space M] [SigmaCompactSpace M]

/-- **The inequality of Sobolev for jets with compact support.** -/
theorem IsSobolevPiece.eLpNorm_four_le (h : IsSobolevPiece I e S C) {K : Set M} (hK : IsCompact K)
    (hKS : K ⊆ interior S) {J : ↥(frameSobolevJets V he)} (hJ : J ∈ supportedJets V he K) :
    eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤
      (C * (1 + Fintype.card ι) ^ 2 + 1 : ℝ≥0) * ‖J‖ₑ := by
  obtain ⟨Jn, w, hw, hc, hs, hJn, hlim⟩ := exists_seq_smooth_tendsto isOpen_interior hK hKS hJ
  exact (isClosed_setOf_eLpNorm_four_le _).mem_of_tendsto hlim (Eventually.of_forall fun n =>
    eLpNorm_four_le_of_smooth h (hw n) (hc n) ((hs n).trans interior_subset) (hJn n))

/-- **The inequality of Sobolev for jets** on a manifold with an exhaustion. -/
theorem IsExhaustion.eLpNorm_four_le {τ : M → ℝ} (hτ : IsExhaustion e τ)
    (h : IsSobolevPiece I e univ C) (J : ↥(frameSobolevJets V he)) :
    eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤
      (C * (1 + Fintype.card ι) ^ 2 + 1 : ℝ≥0) * ‖J‖ₑ :=
  hτ.induction_on_smooth (isClosed_setOf_eLpNorm_four_le _)
    (fun _ _ hw hc hJ => eLpNorm_four_le_of_smooth h hw hc (subset_univ _) hJ) J

/-- **Functions of class `L²_1` in dimension four** which vanish outside a compact set are of class
`L⁴`. -/
theorem memLp_four_of_memFrameL2Sobolev {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (hE : finrank ℝ E = 4) {K : Set M} (hK : IsCompact K) {f : M → W}
    (hf : MemFrameL2Sobolev he 1 f) (hf0 : ∀ x ∉ K, f x = 0) : MemLp f 4 (frameVolume e) := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  set T := toEuclidean (E := W)
  have h1 : MemFrameL2Sobolev he 1 fun x => T (f x) := hf.clm_comp T.toContinuousLinearMap
  obtain ⟨L, hL, hKL, g, hg0, hg⟩ :=
    h1.exists_deriv_of_compact hK fun x hx => by rw [hf0 x hx, map_zero]
  obtain ⟨L', hL', hLL'⟩ := exists_compact_superset hL
  obtain ⟨C, hC⟩ := exists_isSobolevPiece_of_isCompact hE he hL'
  have hF : MemLp (fun x => (T (f x), fun i => g i x)) 2 (frameVolume e) :=
    memLp_prod_iff.2 ⟨h1.memLp, memLp_pi_iff.2 fun i => (hg i).2.memLp⟩
  set J := sobolevJetOf he _ hF fun i => (hg i).1
  have hJ := sobolevJetOf_ae he _ hF fun i => (hg i).1
  have hJL : J ∈ supportedJets _ he L := by
    filter_upwards [hJ] with x hx hxL
    rw [hx, hf0 x fun h => hxL (hKL h), map_zero]
    exact Prod.ext rfl (funext fun i => hg0 i x hxL)
  have h2 := (hC.eLpNorm_four_le hL hLL' hJL).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top)
  have h3 : MemLp (fun x => T (f x)) 4 (frameVolume e) :=
    ⟨h1.memLp.1, (eLpNorm_congr_ae (hJ.mono fun x hx => congrArg Prod.fst hx)).symm.trans_lt h2⟩
  exact (T.symm.toContinuousLinearMap.comp_memLp' h3).ae_eq
    (ae_of_all _ fun x => T.symm_apply_apply (f x))

end FurtherProofs.PropertyP
