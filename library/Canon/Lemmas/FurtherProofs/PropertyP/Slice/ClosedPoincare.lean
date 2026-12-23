/-
The inequality of Poincaré on closed manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Poincare
import Canon.Lemmas.SeibergWitten.Compactness.Poincare

/-!
# The inequality of Poincaré on closed manifolds

On a closed connected manifold a function is bounded in `L²` by its derivatives along a frame and by
its integral.

## Main result

* `FurtherProofs.PropertyP.exists_integral_sq_le_of_connected`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- **The inequality of Poincaré** on a closed connected manifold. -/
theorem exists_integral_sq_le_of_connected (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u → ∫ x, u x ^ 2 ∂frameVolume e ≤
      C * (∫ x, ∑ i, frameDeriv e i u x ^ 2 ∂frameVolume e + (∫ x, u x ∂frameVolume e) ^ 2) := by
  have := isOpenPosMeasure_frameVolume he
  have := SeibergWitten.isFiniteMeasure_frameVolume he
  have := completeSpace_frameSobolevJets (V := ℝ) he
  set μ := frameVolume e
  set T : ↥(frameSobolevJets ℝ he) →L[ℝ] Lp (ι → ℝ) 2 μ :=
    (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).compLpL 2 μ ∘L (frameSobolevJets ℝ he).subtypeL
  have hT : ∀ J, T J =ᵐ[μ] fun x => (J.1 x).2 := fun J =>
    (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).coeFn_compLp J.1
  set π : ↥(frameSobolevJets ℝ he) →L[ℝ] ℝ :=
    innerSL ℝ ((memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ)) : Lp ℝ 2 μ) ∘L jetValue he ℝ
  have hπ : ∀ J, π J = ∫ x, (J.1 x).1 ∂μ := fun J => by
    refine (L2.inner_def _ _).trans (integral_congr_ae ?_)
    filter_upwards [(memLp_const (μ := μ) (p := 2) (1 : ℝ)).coeFn_toLp, coeFn_jetValue he J]
      with x h1 h2
    rw [h1]
    exact (congrArg (inner ℝ 1) h2).trans (by simp)
  obtain ⟨C, hC0, hC⟩ := SeibergWitten.exists_norm_le_of_forall_eq_zero (D := ⊤) (T := T) (π := π)
    isClosed_univ (SeibergWitten.isCompactOperator_jetValue (V := ℝ) he) zero_le_one
    (fun J _ => by
      rw [one_mul, add_comm]
      exact norm_le_fst_add_snd J.1) fun J _ hJ hJπ => by
    have h1 : (fun x => (J.1 x).2) =ᵐ[μ] 0 := by
      refine (hT J).symm.trans ?_
      rw [hJ]
      exact Lp.coeFn_zero _ _ _
    obtain ⟨v, hv, hfv, hd⟩ := IsLocalJet.exists_contMDiff (he := he) (L := fun _ _ => 0)
      (f := fun x => (J.1 x).1) (fun _ => contMDiff_const)
      ⟨fun L _ => ((ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).comp_memLp' (Lp.memLp J.1)).restrict L,
        fun i L _ => MemLp.zero, fun i => (J.2 i).congr (ae_eq_refl _) (h1.mono fun x hx =>
          congrFun hx i)⟩
    have hc : ∀ x y, v x = v y := fun x y => by
      have h2 := (isClopen_of_frameDeriv_eq_zero he hv hd (v y)).eq_univ ⟨y, rfl⟩
      exact h2.ge (mem_univ x)
    refine frameSobolevJets_eq_zero_of_fst_ae_eq_zero he J (hfv.trans (ae_of_all _ fun y => ?_))
    rw [hπ, integral_congr_ae (hfv.trans (ae_of_all _ fun x => hc x y)), integral_const,
      smul_eq_mul, mul_eq_zero] at hJπ
    exact hJπ.resolve_left measureReal_univ_pos.ne'
  refine ⟨2 * C ^ 2, by positivity, fun u hu => ?_⟩
  obtain ⟨J, hJ⟩ := exists_jet_of_hasCompactSupport he hu (HasCompactSupport.of_compactSpace u)
  have h1 := hC J trivial
  have h2 : π J = ∫ x, u x ∂μ := by
    rw [hπ]
    exact integral_congr_ae (hJ.mono fun x hx => congrArg Prod.fst hx)
  have h3 : ∫ x, u x ^ 2 ∂μ = ‖jetValue he ℝ J‖ ^ 2 := by
    rw [SeibergWitten.norm_sq_lp]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_jetValue he J, hJ] with x h3 h4
    rw [h3, h4, Real.norm_eq_abs, sq_abs]
  have h4 : ‖T J‖ ^ 2 ≤ ∫ x, ∑ i, frameDeriv e i u x ^ 2 ∂μ := by
    have h4 : Continuous fun x => ∑ i, frameDeriv e i u x ^ 2 := continuous_finsetSum _ fun i _ =>
      (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hu
        (by simp)).pow 2
    rw [SeibergWitten.norm_sq_lp]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
      (h4.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
    filter_upwards [hT J, hJ] with x h5 h6
    rw [h5, h6]
    refine (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)).1 ?_
    exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.abs_le_sqrt
      (Finset.single_le_sum (f := fun i => frameDeriv e i u x ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i))
  have h5 : ‖jetValue he ℝ J‖ ≤ ‖J‖ := Lp.norm_le_norm_of_ae_le (by
    filter_upwards [coeFn_jetValue he J] with x hx
    rw [hx]
    exact norm_fst_le _)
  have h6 := pow_le_pow_left₀ (norm_nonneg _) (h5.trans h1) 2
  rw [h3]
  refine h6.trans ?_
  rw [h2, mul_pow, Real.norm_eq_abs]
  have h7 := mul_le_mul_of_nonneg_left (add_sq_le (a := ‖T J‖) (b := |∫ x, u x ∂μ|))
    (sq_nonneg C)
  rw [sq_abs] at h7
  nlinarith [sq_nonneg C]

end FurtherProofs.PropertyP
