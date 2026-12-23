/-
Limits of approximate solutions of the perturbed equation of anti-self-duality.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Elliptic
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.GaugeSequence
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Invariant
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.NearSolution
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.SliceEquation
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.CurvatureBracket
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Inequality
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.NearGap
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.TorusEnds

/-!
# Limits of approximate solutions

A family of approximate solutions which is Cauchy modulo gauge transformations converges to a
solution: a sequence of transforms has a limit in `L²` and in `L⁴`, and a transform of this limit in
the slice through a late member of the sequence is smooth.

## Main results

* `FurtherProofs.PropertyP.exists_isSolution_add`: the solution near an approximate solution.
* `FurtherProofs.PropertyP.exists_isSolution_isClose`: the limit.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}
  {A₀ A : Fin 4 → M → ℍ[ℝ]}

/-- **The solution near an approximate solution**: a limit of approximate solutions which is close
to the approximate solution `A` has a smooth transform near `A`. -/
theorem exists_isSolution_add (hE : finrank ℝ E = 4) (ht : IsTwist e q) {χ : ℕ → M → ℝ}
    (hχ : IsSlowCutoff e G χ) {τ : M → ℝ} (hτ : IsExhaustion e τ) {N₀ : ℝ}
    (hN₀ : ∀ x i j k, |structureFunction he i j k x| ≤ N₀) {S : ℝ≥0}
    (hS : IsSobolevPiece I e univ S) (hA : IsConnection I q A) {K₀ : ℝ} (hK₀ : ∀ i x, ‖A i x‖ ≤ K₀)
    (hint : Integrable (energyDensity he A) (frameVolume e))
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) {C₀ : ℝ≥0}
    (hgap : HasGap (I := I) e q A C₀) {L : ℝ} (hL : ∀ i x, ‖selfDualCurvature he A i x‖ ≤ L)
    {K θ δ : ℝ≥0} (hK : ∀ J : TwistedJets (twistForm q) imaginaryForms he,
      eLpNorm (fun x => (J.1.1 x).1) 4 (frameVolume e) ≤
        K * (‖deformationOperator ht hA hm J‖ₑ + ‖jetValue he FormSpace J.1‖ₑ))
    (herr : ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞),
      eLpNorm (selfDualForm (selfDualCurvature he A + P.toFun A)) p (frameVolume e) ≤ θ)
    (hsmall : K * (θ + (4 * P.majorant.bound +
      2 * (P.bound * C₀ + (S + 1) ^ 2 * (C₀ + 3) * θ) + 1) * θ + 2 * δ ^ 2 +
        2 * (2 * ((S + 1) ^ 2 * (C₀ + 3) * θ)) * δ) < δ)
    (h : IsLimitSolution he P A₀) {b₀ : M → FormSpace} {u₀ : M → ℍ[ℝ]}
    (h₀ : IsWeakTransform he q A₀ A b₀ u₀) (h2 : eLpNorm b₀ 2 (frameVolume e) ≤ θ)
    (h4 : eLpNorm b₀ 4 (frameVolume e) ≤ δ) :
    ∃ (w : M → FormSpace) (u : M → ℍ[ℝ]), ContMDiff I 𝓘(ℝ, FormSpace) ∞ w ∧
      IsConnection I q (components w) ∧ sliceEquation he P A w = 0 ∧
      IsSolution he P (A + components w) ∧ IsWeakGauge he q A₀ (A + components w) u ∧
      eLpNorm w 2 (frameVolume e) ≤ θ ∧ eLpNorm w 4 (frameVolume e) ≤ δ := by
  set μ := frameVolume e
  have hC := hτ.isEmbedded he hS q
  have hd := denseRange_smoothJet (he := he) ht
    ht.isIsometricAction_twistForm.isTwistedProjection hτ
  have hF := hA.memLp_selfDualForm (herr 2 (by simp))
  have hFc : ∀ i j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (curvature he A i j) :=
    contMDiff_curvature he fun i => (hA i).1
  obtain ⟨J, b, u, hJ, hbu, -, hb2, hb4, -, hsol⟩ := exists_sliceMap_eq ht hχ hτ hN₀ hA hm hC hd
    hgap hL hK (fun η ζ hηζ h1 => hηζ.eLpNorm_curvatureBracket_le hS hA h1 hF.1 (L := P.bound)
      (fun x => by
        rw [selfDualForm_add, sub_add_cancel_left, norm_neg]
        exact P.norm_selfDualForm_le hA x) (herr (12 / 5) (by simp))) (herr 2 (by simp)) hsmall h
      h₀ h2 h4
  obtain ⟨w, hw⟩ := exists_isSmoothJet_of_sliceMap (P := P) ht hA hm hC hd hE hτ hN₀
    (hτ.eLpNorm_four_le hS) (J := J)
    (h := fun x => -selfDualForm (selfDualCurvature he A + P.toFun A) x) (by
      refine ContMDiff.neg ((PiLp.continuousLinearEquiv 2 ℝ
        fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.comp_contMDiff (contMDiff_pi_space.2 fun j => ?_))
      refine Fin.cases contMDiff_const (fun i => ?_) j
      exact ((hFc _ _).add (hFc _ _)).add (P.contMDiff i hA)) hsol
  have hs : sliceEquation he P A w = 0 := by
    refine hw.sliceEquation_eq_zero ht hA hm hC hd hF (Subtype.ext (Lp.ext (hsol.trans ?_)))
    filter_upwards [Lp.coeFn_neg hF.toLp, hF.coeFn_toLp] with x h5 h6
    exact (congrArg Neg.neg h6.symm).trans h5.symm
  have hbw : b =ᵐ[μ] w := hJ.symm.trans (by
    filter_upwards [hw.ae_eq] with x hx
    rw [hx])
  refine ⟨w, u, hw.contMDiff, hw.isConnection, hs, hw.isSolution_add hA hC hint hN₀ hK₀ hs,
    hbu.isWeakGauge.congr fun i => ?_, (eLpNorm_congr_ae hbw).symm.trans_le (hb2.trans h2),
    (eLpNorm_congr_ae hbw).symm.trans_le hb4.le⟩
  filter_upwards [hbw] with x hx
  rw [hx]
  rfl

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- Small forms which tend to zero far out. -/
theorem exists_isClose_add {w : M → FormSpace} (hw : Continuous w)
    (h0 : Tendsto w (cocompact M) (𝓝 0)) {ε : ℝ≥0∞} (hε : 0 < ε)
    (h : ∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm w p (frameVolume e) ≤ ε) :
    ∃ K, IsCompact K ∧ IsClose e K (A + components w) A ε := by
  have h1 : toForm (A + components w - A) = w := by
    funext x
    ext i : 1
    exact add_sub_cancel_left (A i x) (w x i)
  obtain ⟨K, hK, hKw⟩ := mem_cocompact.1 (h0.enorm.eventually (ge_mem_nhds (by simpa using hε)))
  obtain ⟨L, hL, hLw⟩ := mem_cocompact.1
    (h0.norm.eventually (ge_mem_nhds (by simp : ‖(0 : FormSpace)‖ < 1)))
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn hw.continuousOn
  refine ⟨K, hK, ⟨max C 1, fun x => ?_⟩, fun p hp => ?_, fun x hx => ?_⟩
  · rw [h1]
    by_cases hx : x ∈ L
    exacts [(hC x hx).trans (le_max_left _ _), (hLw hx).trans (le_max_right _ _)]
  · rw [h1]
    exact h p hp
  · rw [h1]
    exact hKw hx

omit [Fintype G] in
/-- The limit of a Cauchy sequence of approximate solutions, which need not be smooth. -/
theorem exists_isLimitSolution {B : ℕ → Fin 4 → M → ℍ[ℝ]} (hB : ∀ i, IsConnection I q (B i))
    (h : ∀ i j, i ≤ j → IsClose e univ (B j) (B i) (2⁻¹ ^ i))
    (hF : ∀ i, eLpNorm (selfDualForm (selfDualCurvature he (B i) + P.toFun (B i))) 2
      (frameVolume e) ≤ 2⁻¹ ^ i) :
    ∃ A₀, IsLimitSolution he P A₀ ∧ (∀ k x, (A₀ k x).re = 0) ∧
      (∃ b, MemLp b 4 (frameVolume e) ∧
        Tendsto (fun i => eLpNorm (toForm (B i - B 0) - b) 4 (frameVolume e)) atTop (𝓝 0)) ∧
      ∀ i, ∃ b, IsWeakTransform he q A₀ (B i) b 1 ∧
        ∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm b p (frameVolume e) ≤ 2⁻¹ ^ i := by
  set μ := frameVolume e
  have h2i : Tendsto (fun i : ℕ => (2⁻¹ : ℝ≥0∞) ^ i) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)
  have hsq : ∀ {f : ℕ → ℝ≥0∞}, (∀ i, f i ≤ 2⁻¹ ^ i) → Tendsto f atTop (𝓝 0) := fun hf =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2i (fun _ => zero_le) hf
  obtain ⟨b, hbt, hbm, hbB⟩ := exists_isCarried_limit hB h
  set A₀ : Fin 4 → M → ℍ[ℝ] := fun k x => B 0 k x + b x k with hA₀
  set β := fun i x => b x - toForm (B i - B 0) x with hβ
  have hβA : ∀ i, A₀ = fun k x => B i k x + β i x k := fun i => by
    funext k x
    simp only [hA₀, hβ, PiLp.sub_apply, toForm_apply, Pi.sub_apply]
    abel
  have hβm : ∀ i, AEStronglyMeasurable (β i) μ := fun i =>
    hbm.sub ((hB i).continuous_toForm_sub (hB 0)).aestronglyMeasurable
  have hw : ∀ i, IsWeakTransform he q A₀ (B i) (β i) 1 := fun i => by
    rw [hβA i]
    have h1 := (hB i).sub (hB 0)
    refine isWeakTransform_one he ⟨hβm i, (hbB i 2 (by simp)).trans_lt (by simp)⟩ ⟨fun x =>
      imaginaryForms.sub_mem (hbt.mem x) fun k => (h1 k).2.1 x, fun g x => ?_⟩
    have h2 : toForm (B i - B 0) (g • x) = twistForm q g (toForm (B i - B 0) x) := by
      ext k : 1
      exact (h1 k).2.2 g x
    simp only [hβ, hbt.smul, h2, map_sub]
  refine ⟨A₀, ⟨B, hB, ?_, fun i => ?_, .zero, ?_⟩, fun k x => ?_, ⟨b, ?_, hsq fun i => ?_⟩,
    fun i => ⟨β i, hw i, hbB i⟩⟩
  · have h1 : (fun i x => (WithLp.toLp 2 fun k => B i k x - A₀ k x : FormSpace)) =
        fun i => -β i := by
      funext i x
      ext k : 1
      rw [hβA i]
      simp
    rw [h1]
    refine ⟨fun i => (hw i).memLp.neg, .zero, hsq fun i => ?_⟩
    rw [sub_zero, eLpNorm_neg]
    exact hbB i 2 (by simp)
  · exact (hB i).memLp_selfDualForm (κ := 2⁻¹ ^ i) ((hF i).trans_eq (by simp [ENNReal.inv_pow]))
  · simpa only [sub_zero] using hsq hF
  · rw [hA₀, Quaternion.re_add, (hB 0 k).2.1, zero_add]
    exact hbt.mem x k
  · have h1 := hbB 0 4 (by simp)
    have h2 : (fun x => b x - toForm (B 0 - B 0) x) = b := by
      funext x
      rw [toForm_sub, sub_self, Pi.zero_apply, sub_zero]
    rw [h2] at h1
    exact ⟨hbm, h1.trans_lt (by simp)⟩
  · rw [← eLpNorm_neg, neg_sub]
    exact hbB i 4 (by simp)

/-- **The limit of approximate solutions** which are Cauchy modulo gauge transformations. -/
theorem exists_isSolution_isClose (hE : finrank ℝ E = 4) (ht : IsTwist e q) {χ : ℕ → M → ℝ}
    (hχ : IsSlowCutoff e G χ) {τ : M → ℝ} (hτ : IsExhaustion e τ) {N₀ : ℝ}
    (hN₀ : ∀ x i j k, |structureFunction he i j k x| ≤ N₀) {S : ℝ≥0}
    (hS : IsSobolevPiece I e univ S) {κ : Type*} {l : Filter κ} [l.NeBot]
    {A : κ → Fin 4 → M → ℍ[ℝ]} (hA : ∀ n, IsConnection I q (A n))
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∃ s ∈ l, ∀ m ∈ s, ∀ n ∈ s, ∃ g ∈ gaugeGroup I q,
      IsClose e K (gaugeTransform e g (A m)) (A n) ε)
    (hb : ∀ᶠ n in l, ∃ B, IsGaugeEquivalent e q (A n) B ∧ ∃ K : ℝ, ∀ i x, ‖B i x‖ ≤ K)
    (hint : ∀ᶠ n in l, Integrable (energyDensity he (A n)) (frameVolume e))
    (hL : ∀ᶠ n in l, ∃ L : ℝ, ∀ i x, ‖selfDualCurvature he (A n) i x‖ ≤ L) {C₀ : ℝ≥0}
    (hgap : ∀ᶠ n in l, HasGap (I := I) e q (A n) C₀)
    (herr : ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞), Tendsto (fun n => eLpNorm
      (selfDualForm (selfDualCurvature he (A n) + P.toFun (A n))) p (frameVolume e)) l (𝓝 0))
    (hzero : ∀ᶠ n in l, ∀ (B : Fin 4 → M → ℍ[ℝ]) (w : M → FormSpace),
      IsGaugeEquivalent e q (A n) B →
      (∃ K : ℝ, ∀ i x, ‖B i x‖ ≤ K) → ContMDiff I 𝓘(ℝ, FormSpace) ∞ w →
      IsConnection I q (components w) → MemLp w 2 (frameVolume e) → MemLp w 4 (frameVolume e) →
      sliceEquation he P B w = 0 → Tendsto w (cocompact M) (𝓝 0)) :
    ∃ B, IsSolution he P B ∧ (∃ K : ℝ, ∀ i x, ‖B i x‖ ≤ K) ∧ HasGap (I := I) e q B (2 * C₀) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∀ᶠ n in l,
        ∃ g ∈ gaugeGroup I q, IsClose e K (gaugeTransform e g (A n)) B ε := by
  set μ := frameVolume e
  set F := fun B : Fin 4 → M → ℍ[ℝ] => selfDualForm (selfDualCurvature he B + P.toFun B) with hFdef
  have hpos : ∀ i : ℕ, (0 : ℝ≥0∞) < 2⁻¹ ^ i := fun i => ENNReal.pow_pos (by simp) i
  have hθ : ∀ i : ℕ, ((2⁻¹ ^ i : ℝ≥0) : ℝ≥0∞) = 2⁻¹ ^ i := fun i => by simp [ENNReal.inv_pow]
  have hθ0 : Tendsto (fun i : ℕ => (2⁻¹ : ℝ≥0) ^ i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) (by norm_num)
  obtain ⟨T, hT, hTn⟩ := (hgap.and (hint.and (hL.and hzero))).exists_mem
  -- a Cauchy sequence of transforms
  obtain ⟨B, hBA, hBK, hBc, hBn⟩ := exists_seq_isClose he ht hA h hb
    (t := fun i => {n | ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞), eLpNorm (F (A n)) p μ ≤ 2⁻¹ ^ i} ∩ T)
      fun i => inter_mem (by
        filter_upwards [(herr 2 (by simp)).eventually (ge_mem_nhds (hpos i)),
          (herr (12 / 5) (by simp)).eventually (ge_mem_nhds (hpos i))] with n h1 h2
        rintro p (rfl | rfl)
        exacts [h1, h2]) hT
  have hB : ∀ i, IsConnection I q (B i) := fun i => by
    obtain ⟨n, -, u, hu, h1⟩ := hBA i
    exact h1 ▸ (hA n).gaugeTransform ht he hu
  have hBF : ∀ i, ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞), eLpNorm (F (B i)) p μ ≤ 2⁻¹ ^ i := by
    intro i p hp
    obtain ⟨n, hn, u, hu, h1⟩ := hBA i
    refine (eLpNorm_congr_norm_ae (ae_of_all _ fun x => ?_)).trans_le (hn.1 p hp)
    rw [← h1]
    exact norm_selfDualForm_gaugeTransform (hA n) hu x
  have hBgap : ∀ i, HasGap (I := I) e q (B i) C₀ := fun i => by
    obtain ⟨n, hn, u, hu, h1⟩ := hBA i
    exact h1 ▸ (hTn n hn.2).1.gaugeTransform ht hu
  have hm : ∀ i, MemLp (deformationPotential he (B i)) ∞ μ := fun i => by
    obtain ⟨K, hK⟩ := hBK i
    exact memLp_top_deformationPotential (fun k => (hB i k).1.continuous) hN₀ hK
  obtain ⟨A₀, hA₀, hAre, ⟨b, hb4, hbB⟩, hw⟩ :=
    exists_isLimitSolution hB hBc fun i => hBF i 2 (by simp)
  obtain ⟨K, hK⟩ :=
    exists_eLpNorm_four_le_of_tendsto ht hτ hN₀ (hτ.isEmbedded he hS q) hB hm hb4 hbB
  have key : ∀ δ : ℝ≥0, 0 < δ → K * (2 * δ ^ 2) < δ → ∀ᶠ i in atTop,
      ∃ B' u, IsSolution he P B' ∧ IsWeakGauge he q A₀ B' u ∧
        ∃ K, IsCompact K ∧ IsClose e K B' (B i) δ := fun δ hδ hKδ => by
    have hf : Continuous fun θ : ℝ≥0 => K * (θ + (4 * P.majorant.bound + 2 * (P.bound * C₀ +
        (S + 1) ^ 2 * (C₀ + 3) * θ) + 1) * θ + 2 * δ ^ 2 +
          2 * (2 * ((S + 1) ^ 2 * (C₀ + 3) * θ)) * δ) := by fun_prop
    have h1 := (hf.tendsto 0).comp hθ0
    filter_upwards [hK, h1.eventually (gt_mem_nhds (by simpa using hKδ)),
      hθ0.eventually (ge_mem_nhds hδ)] with i hKi hi hi'
    obtain ⟨b, hb, hbp⟩ := hw i
    obtain ⟨n, hn, v, hv, hni⟩ := hBA i
    obtain ⟨K₀, hK₀⟩ := hBK i
    obtain ⟨-, hint, ⟨L, hL⟩, hzero⟩ := hTn n hn.2
    obtain ⟨w, u, hwc, hwI, hws, hsol, hu, hw2, hw4⟩ :=
      exists_isSolution_add hE ht hχ hτ hN₀ hS (hB i) hK₀ (by
        refine hint.congr (ae_of_all _ fun x => ?_)
        rw [← hni, energyDensity_gaugeTransform hv (hA n)]) (hm i) (hBgap i) (L := L) (fun k x => by
        rw [← hni, selfDualCurvature_gaugeTransform he hv.1 (ne_zero_of_mem_gaugeGroup hv)
          fun k => (hA n k).1]
        simpa [hv.2.1 x] using hL k x) hKi (fun p hp => (hBF i p hp).trans_eq (hθ i).symm) hi hA₀ hb
      ((hbp 2 (by simp)).trans_eq (hθ i).symm)
      ((hbp 4 (by simp)).trans ((hθ i).symm.trans_le (ENNReal.coe_le_coe.2 hi')))
    have hwm := hwc.continuous.aestronglyMeasurable (μ := μ)
    refine ⟨B i + components w, u, hsol, hu, exists_isClose_add hwc.continuous
      (hzero (B i) w ⟨v, hv, hni⟩ ⟨K₀, hK₀⟩ hwc hwI ⟨hwm, hw2.trans_lt ENNReal.coe_lt_top⟩
        ⟨hwm, hw4.trans_lt ENNReal.coe_lt_top⟩ hws) (ENNReal.coe_pos.2 hδ) ?_⟩
    rintro p (rfl | rfl)
    exacts [hw2.trans (ENNReal.coe_le_coe.2 hi'), hw4]
  have hδ₁ : ∀ δ : ℝ≥0, 0 < δ → δ ≤ 1 / (4 * (K + 1)) → K * (2 * δ ^ 2) < δ := fun δ hδ h1 => by
    rw [le_div_iff₀ (by positivity), ← NNReal.coe_le_coe] at h1
    rw [← NNReal.coe_pos] at hδ
    rw [← NNReal.coe_lt_coe]
    push_cast at h1 ⊢
    nlinarith [mul_le_mul_of_nonneg_left h1 hδ.le, mul_pos hδ hδ]
  have hδ₀ : 0 < 1 / (4 * (K + 1)) := by positivity
  have hδ₂ : 0 < 1 / (4 * ((S + 1) * (C₀ ^ 2 + 1))) := by positivity
  obtain ⟨i, B', u, hB', hu, L, -, hLc⟩ :=
    (key _ (lt_min hδ₀ hδ₂) (hδ₁ _ (lt_min hδ₀ hδ₂) (min_le_left _ _))).exists
  refine ⟨B', hB', ?_, (hBgap i).of_near he hS (hB i) hB'.isConnection (hLc.eLpNorm_le 4 (by simp))
    ?_, fun ε hε => ?_⟩
  · obtain ⟨b, hb⟩ := hLc.exists_norm_le
    obtain ⟨c, hc⟩ := hBK i
    refine ⟨b + c, fun k x => ?_⟩
    have h1 := norm_add_le_of_le ((PiLp.norm_apply_le _ k).trans (hb x)) (hc k x)
    rwa [toForm_apply, Pi.sub_apply, Pi.sub_apply, sub_add_cancel] at h1
  · have h1 : 0 < (S + 1) * (C₀ ^ 2 + 1) := by positivity
    refine (mul_le_mul' le_rfl (mul_le_mul' (min_le_right _ _) le_rfl)).trans_eq ?_
    field_simp
  obtain ⟨δ', hδ', hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.half_pos hε.ne')
  have hδ : 0 < min δ' (1 / (4 * (K + 1))) := lt_min (ENNReal.coe_pos.1 hδ') hδ₀
  obtain ⟨j, ⟨B'', u', hB'', hu', L, hL, hLc⟩, hj⟩ :=
    ((key _ hδ (hδ₁ _ hδ (min_le_right _ _))).and (hθ0.eventually (ge_mem_nhds hδ))).exists
  obtain ⟨v, hv, hvB⟩ := hu'.isGaugeEquivalent ht hu hAre hB''.isConnection hB'.isConnection
  obtain ⟨L', hL', hL'c⟩ := hBn j
  refine ⟨L' ∪ L, hL'.union hL, ?_⟩
  filter_upwards [hL'c] with n ⟨g, hg, hgc⟩
  refine ⟨g * v, (gaugeGroup I q).mul_mem hg hv, ?_⟩
  rw [gaugeTransform_mul (hg.1.mdifferentiable (by simp)) (hv.1.mdifferentiable (by simp))
    (ne_zero_of_mem_gaugeGroup hg), ← hvB]
  have h1 := hgc.trans hLc.symm ((hA n).gaugeTransform ht he hg) (hB j) hB''.isConnection
  refine (h1.gaugeTransform hv.2.1).mono subset_rfl
    (le_trans (add_le_add ?_ ?_) (ENNReal.add_halves ε).le)
  · rw [← hθ]
    exact (ENNReal.coe_le_coe.2 (hj.trans (min_le_left _ _))).trans hδε.le
  · exact (ENNReal.coe_le_coe.2 (min_le_left _ _)).trans hδε.le

end FurtherProofs.PropertyP
