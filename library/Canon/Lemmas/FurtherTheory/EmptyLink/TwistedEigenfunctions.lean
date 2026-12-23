/-
Eigenfunctions of the twisted Dirac operator of a connection of Sobolev class.
-/
import Canon.Lemmas.FurtherTheory.EmptyLink.BoundedProduct
import Canon.Lemmas.FurtherTheory.EmptyLink.DiracGain
import Canon.Lemmas.FurtherTheory.EmptyLink.FiniteOrder
import Canon.Lemmas.FurtherTheory.EmptyLink.TwistedDirac
import Canon.Lemmas.SpectralFlow.CompactResolvent.Eigenvectors

/-!
# Eigenfunctions of the twisted Dirac operator

Let `b` be an imaginary quaternionic one-form of class `L²_k`, `3 ≤ k`, on a closed three-manifold
with a frame.  The eigenfunctions of the Dirac operator twisted by `b` are of class `L²_{k+1}`, and
a finite sum of them is as near to the constant function `1` as desired.

* `FurtherTheory.EmptyLink.memFrameL2Sobolev_succ_of_twistedDirac`: regularity.
* `FurtherTheory.EmptyLink.exists_eigenfunctions`: the sums near `1`.
-/

open Set MeasureTheory Module Manifold Manifold.FrameHodge
open FurtherProofs.PropertyP
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherTheory.EmptyLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace 𝓘(ℝ, E) x} {he : IsLocalFrameOn 𝓘(ℝ, E) E ∞ e univ}
  {b : Fin 3 → M → ℍ[ℝ]} {k : ℕ}

/-- On a closed three-manifold functions of class `L²_3` are bounded. -/
theorem exists_norm_le_of_memFrameL2Sobolev (hE : finrank ℝ E = 3) (hk : 3 ≤ k) {f : M → ℍ[ℝ]}
    (hf : MemFrameL2Sobolev he k f) : ∃ C, ∀ᵐ x ∂frameVolume e, ‖f x‖ ≤ C := by
  obtain ⟨f₀, hf₀, h⟩ := exists_contMDiff_ae_eq_of_memFrameL2Sobolev he 0
    (memFrameL2Sobolev_mono (by omega) hf)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf₀.continuous.continuousOn
  exact ⟨C, h.mono fun x hx => hx ▸ hC x (mem_univ x)⟩

/-- **Products on a closed three-manifold.**  A bilinear expression in functions of the classes
`L²_l` and `L²_k` with `l ≤ k` and `3 ≤ k` is of class `L²_l`. -/
theorem memFrameL2Sobolev_mul (hE : finrank ℝ E = 3) (hk : 3 ≤ k) {l : ℕ} (hl : l ≤ k)
    (B : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ]) {f g : M → ℍ[ℝ]} (hf : MemFrameL2Sobolev he k f)
    (hg : MemFrameL2Sobolev he l g) : MemFrameL2Sobolev he l fun x => B (f x) (g x) := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_memFrameL2Sobolev hE hk hf
  rcases hl.lt_or_eq with h | rfl
  · exact memFrameL2Sobolev_bilin_of_bound hE B (memFrameL2Sobolev_mono h hf) hC hg
  · obtain ⟨C', hC'⟩ := exists_norm_le_of_memFrameL2Sobolev hE hk hg
    exact memFrameL2Sobolev_bilin_of_bounds hE B hf hC hg hC'

/-- **Regularity for the twisted Dirac operator.** -/
theorem memFrameL2Sobolev_succ_of_twistedDirac (hE : finrank ℝ E = 3) (hk : 3 ≤ k)
    (hb : ∀ i, MemFrameL2Sobolev he k (b i)) {m : ℕ} (hm : m ≤ k) (c : ℝ)
    (J : ↥(frameSobolevJets ℍ[ℝ] he)) {w : M → ℍ[ℝ]} (hw : MemFrameL2Sobolev he m w)
    (h : ∀ᵐ x ∂frameVolume e, twistedDiracAt he b x (J.1 x) = w x + c • (J.1 x).1) :
    MemFrameL2Sobolev he (m + 1) fun x => (J.1 x).1 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hu : MemLp (fun x => (J.1 x).1) 2 (frameVolume e) :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℍ[ℝ])).comp_memLp' (Lp.memLp J.1)
  have hsol : IsWeakSolution he unitMul (fun x => (J.1 x).1) fun x => w x + c • (J.1 x).1 +
      ∑ i, unitMul i ((J.1 x).1 * b i x + (-frameDivergence he i x / 2) • (J.1 x).1) :=
    (isWeakSolution_of_isWeakFrameDeriv unitMul (hu.locallyIntegrable one_le_two) J.2).congr
      (ae_eq_refl _) (h.mono fun x hx => by
        simp only [← hx, twistedDiracAt, ← Finset.sum_add_distrib, ← map_add, neg_div, neg_smul]
        exact Finset.sum_congr rfl fun i _ => congrArg _ (by abel))
  suffices H : ∀ l ≤ m + 1, MemFrameL2Sobolev he l fun x => (J.1 x).1 from H _ le_rfl
  intro l
  induction l with
  | zero => exact fun _ => hu
  | succ l ih =>
    intro hl
    have hul := ih (by omega)
    refine memFrameL2Sobolev_succ_of_isWeakSolution inner_unitMul unitMul_comp hu ?_ hsol
    refine ((memFrameL2Sobolev_mono (by omega) hw).add (hul.const_smul c)).add
      (MemFrameL2Sobolev.sum _ fun i _ => MemFrameL2Sobolev.clm_comp ?_ (unitMul i))
    refine (memFrameL2Sobolev_mul hE hk (by omega) (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (hb i)
      hul).add (hul.clm_field
        (A := fun x => (-frameDivergence he i x / 2) • ContinuousLinearMap.id ℝ ℍ[ℝ]) ?_)
    exact ((ContMDiff.sum fun j _ => contMDiff_structureFunction he j i j).neg.div_const 2).smul
      contMDiff_const

omit [T2Space M] [CompactSpace M] in
/-- The resolvent of the twisted Dirac operator: its argument and its value. -/
theorem twistedDiracAt_resolvent {T : ↥(frameSobolevJets ℍ[ℝ] he) →L[ℝ] Lp ℍ[ℝ] 2 (frameVolume e)}
    (hT : ∀ J, T J =ᵐ[frameVolume e] fun x => twistedDiracAt he b x (J.1 x)) (c : ℝ)
    {J : ↥(frameSobolevJets ℍ[ℝ] he)} {y : Lp ℍ[ℝ] 2 (frameVolume e)}
    (hy : (T - c • SeibergWitten.jetValue he ℍ[ℝ]) J = y) :
    ∀ᵐ x ∂frameVolume e, twistedDiracAt he b x (J.1 x) = y x + c • (J.1 x).1 := by
  have h0 : T J = y + c • SeibergWitten.jetValue he ℍ[ℝ] J := sub_eq_iff_eq_add.1 hy
  filter_upwards [hT J, SeibergWitten.coeFn_jetValue he J,
    Lp.coeFn_add y (c • SeibergWitten.jetValue he ℍ[ℝ] J),
    Lp.coeFn_smul c (SeibergWitten.jetValue he ℍ[ℝ] J)] with x h1 h2 h3 h4
  rw [← h1, h0, h3, Pi.add_apply, h4, Pi.smul_apply, h2]

/-- A function of class `L²_{m+1}` is the value of a jet which a shift of the twisted Dirac operator
sends to a function of class `L²_m`. -/
theorem exists_jet_twistedDirac (hE : finrank ℝ E = 3) (hk : 3 ≤ k)
    (hb : ∀ i, MemFrameL2Sobolev he k (b i))
    {T : ↥(frameSobolevJets ℍ[ℝ] he) →L[ℝ] Lp ℍ[ℝ] 2 (frameVolume e)}
    (hT : ∀ J, T J =ᵐ[frameVolume e] fun x => twistedDiracAt he b x (J.1 x)) (c : ℝ) {m : ℕ}
    (hm : m ≤ k) {y : Lp ℍ[ℝ] 2 (frameVolume e)} (hy : MemFrameL2Sobolev he (m + 1) y) :
    ∃ J : ↥(frameSobolevJets ℍ[ℝ] he), SeibergWitten.jetValue he ℍ[ℝ] J = y ∧
      MemFrameL2Sobolev he m ((T - c • SeibergWitten.jetValue he ℍ[ℝ]) J) := by
  obtain ⟨-, g, hg⟩ := id hy
  set F : M → ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) := fun x => (y x, fun i => g i x)
  have hF : MemLp F 2 (frameVolume e) :=
    memLp_prod_iff.mpr ⟨hy.memLp, memLp_pi_iff.mpr fun i => (hg i).2.memLp⟩
  set J := sobolevJetOf he F hF fun i => (hg i).1
  have hJ : ∀ᵐ x ∂frameVolume e, J.1 x = F x := sobolevJetOf_ae he F hF fun i => (hg i).1
  refine ⟨J, Lp.ext ?_, ?_⟩
  · filter_upwards [SeibergWitten.coeFn_jetValue he J, hJ] with x h1 h2
    rw [h1, h2]
  · refine ((MemFrameL2Sobolev.sum Finset.univ fun i _ => MemFrameL2Sobolev.clm_comp
      (((hg i).2.add ((memFrameL2Sobolev_mul hE hk hm (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (hb i)
        hy.of_succ).const_smul (-1))).add (hy.of_succ.clm_field
          (A := fun x => (frameDivergence he i x / 2) • ContinuousLinearMap.id ℝ ℍ[ℝ])
          (((ContMDiff.sum fun j _ => contMDiff_structureFunction he j i j).div_const 2).smul
            contMDiff_const))) (unitMul i)).add (hy.of_succ.const_smul (-c))).congr_ae ?_
    filter_upwards [twistedDiracAt_resolvent hT c (J := J) rfl, hJ] with x h1 h2
    rw [h2] at h1
    rw [neg_smul, ← sub_eq_add_neg, sub_eq_iff_eq_add, ← h1]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (by simp [F, sub_eq_add_neg])

/-- **Sums of eigenfunctions near the constant function `1`.** -/
theorem exists_eigenfunctions (hE : finrank ℝ E = 3) (hk : 3 ≤ k) (hbc : ∀ i, Continuous (b i))
    (hre : ∀ i x, (b i x).re = 0) (hb : ∀ i, MemFrameL2Sobolev he k (b i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (J : Fin n → ↥(frameSobolevJets ℍ[ℝ] he)) (μ : Fin n → ℝ) (f : C(M, ℍ[ℝ])),
      (∀ a, ∀ᵐ x ∂frameVolume e, twistedDiracAt he b x ((J a).1 x) = μ a • ((J a).1 x).1) ∧
      (f =ᵐ[frameVolume e] fun x => ∑ a, ((J a).1 x).1) ∧ ∀ x, ‖f x - 1‖ < ε := by
  have := SeibergWitten.isFiniteMeasure_frameVolume (e := e) he
  have := completeSpace_frameSobolevJets (V := ℍ[ℝ]) he
  have := isOpenPosMeasure_frameVolume he
  obtain ⟨T, hT, hTJ⟩ := exists_twistedDirac he hbc hre
  obtain ⟨c, hc⟩ := hT.exists_bijective
  set j := SeibergWitten.jetValue he ℍ[ℝ]
  set q := SpectralFlow.CompactResolvent.equivOfBijective hc
  set S : Lp ℍ[ℝ] 2 (frameVolume e) →L[ℝ] Lp ℍ[ℝ] 2 (frameVolume e) :=
    j ∘L (q.symm : Lp ℍ[ℝ] 2 (frameVolume e) →L[ℝ] _)
  have hS : ∀ m ≤ k, ∀ y : Lp ℍ[ℝ] 2 (frameVolume e), MemFrameL2Sobolev he m y →
      MemFrameL2Sobolev he (m + 1) (S y) := fun m hm y hy =>
    (memFrameL2Sobolev_succ_of_twistedDirac hE hk hb hm c (q.symm y) hy
      (twistedDiracAt_resolvent hTJ c (q.apply_symm_apply y))).congr_ae
        (SeibergWitten.coeFn_jetValue he (q.symm y)).symm
  have hS' : ∀ m ≤ k, ∀ y : Lp ℍ[ℝ] 2 (frameVolume e), MemFrameL2Sobolev he (m + 1) y →
      ∃ z : Lp ℍ[ℝ] 2 (frameVolume e), MemFrameL2Sobolev he m z ∧ S z = y := fun m hm y hy => by
    obtain ⟨J, hJ, hJm⟩ := exists_jet_twistedDirac hE hk hb hTJ c hm hy
    exact ⟨q J, hJm, (congrArg j (q.symm_apply_apply J)).trans hJ⟩
  have hone : ∀ y : Lp ℍ[ℝ] 2 (frameVolume e), y =ᵐ[frameVolume e] (fun _ => (1 : ℍ[ℝ])) →
      MemFrameL2Sobolev he 3 y := fun y hy =>
    (memFrameL2Sobolev_of_contMDiff he 3 contMDiff_const).congr_ae hy.symm
  obtain ⟨y₁, h1, hy₁⟩ := hS' 2 (by omega) _ (hone _ (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ)
    (frameVolume e) (ContinuousMap.const M (1 : ℍ[ℝ]))))
  obtain ⟨y₂, h2, hy₂⟩ := hS' 1 (by omega) y₁ h1
  obtain ⟨y₃, -, hy₃⟩ := hS' 0 (by omega) y₂ h2
  have hZ : ∀ y, ∃ z : C(M, ℍ[ℝ]), ContinuousMap.toLp 2 (frameVolume e) ℝ z = (S ^ 3) y :=
    fun y => by
    obtain ⟨f, hf, hfe⟩ := exists_contMDiff_ae_eq_of_memFrameL2Sobolev he 0
      (by rw [hE]; exact hS 2 (by omega) _ (hS 1 (by omega) _ (hS 0 (by omega) y (Lp.memLp y))))
    exact ⟨⟨f, hf.continuous⟩, Lp.ext ((ContinuousMap.coeFn_toLp (frameVolume e) _).trans hfe.symm)⟩
  have hz₀ : ContinuousMap.toLp 2 (frameVolume e) ℝ (ContinuousMap.const M (1 : ℍ[ℝ])) =
      (S ^ 3) y₃ := by
    rw [← hy₁, ← hy₂, ← hy₃]
    rfl
  obtain ⟨n, J, μ, f, hJ, hf, hf1⟩ := hT.exists_sum_eigenvectors_near hc 3
    (i := ContinuousMap.toLp 2 (frameVolume e) ℝ) (ContinuousMap.toLp_injective _) hZ hz₀ hε
  refine ⟨n, J, μ, f, fun a => ?_, ?_, fun x => ?_⟩
  · filter_upwards [hTJ (J a), SeibergWitten.coeFn_jetValue he (J a),
      Lp.coeFn_smul (μ a) (j (J a))] with x h1 h2 h3
    rw [← h1, hJ, h3, Pi.smul_apply, h2]
  · have h1 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (frameVolume e) f
    rw [hf] at h1
    filter_upwards [h1, Lp.coeFn_fun_finsetSum Finset.univ fun a => j (J a),
      ae_all_iff.2 fun a => SeibergWitten.coeFn_jetValue he (J a)] with x h2 h3 h4
    rw [← h2, h3]
    exact Finset.sum_congr rfl fun a _ => h4 a
  · exact ((f - ContinuousMap.const M (1 : ℍ[ℝ])).norm_coe_le_norm x).trans_lt hf1

end FurtherTheory.EmptyLink
