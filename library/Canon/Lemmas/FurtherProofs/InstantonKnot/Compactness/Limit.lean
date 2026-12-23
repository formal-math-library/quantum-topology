/-
Limits of approximate solutions of the perturbed equation of anti-self-duality.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Elliptic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.GaugeSequence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.QuietEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.CurvatureBracket
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.LimitSolution
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.SliceSolution
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Smooth

/-!
# Limits of approximate solutions

A family of approximate solutions which is Cauchy modulo gauge transformations converges to a
solution: a sequence of transforms has a limit in `L²` and in `L⁴`, and a transform of this limit in
the slice through a late member of the sequence is smooth.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsWeakGauge.isGaugeEquivalent`: two smooth
  transforms of a form which need not be smooth are equivalent.
* `FurtherProofs.InstantonKnot.Perturbation.exists_isClose_of_cauchy`: the limit.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace IsExhaustion IsSobolevPiece selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]

section Close

variable {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V} {w : M → V}

/-- **Small sections which tend to zero far out.** -/
theorem MetricBundle.IsSmooth.exists_isClose (hw : F.IsSmooth w)
    (h0 : Tendsto w (cocompact M) (𝓝 0)) {ε : ℝ≥0∞} (hε : 0 < ε)
    (h : ∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm w p T.volume ≤ ε) (A : M → V) :
    ∃ K, IsCompact K ∧ T.IsClose K (A + w) A ε := by
  have h1 (x : M) : (A + w) x - A x = w x := add_sub_cancel_left _ _
  obtain ⟨K, hK, hKw⟩ := mem_cocompact.1 (h0.enorm.eventually (ge_mem_nhds (by simpa using hε)))
  obtain ⟨L, hL, hLw⟩ := mem_cocompact.1
    (h0.norm.eventually (ge_mem_nhds (by simp : ‖(0 : V)‖ < 1)))
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn hw.continuous_norm.continuousOn
  refine ⟨K, hK, ⟨max C 1, fun x => ?_⟩, fun p hp => ?_, fun x hx => ?_⟩
  · rw [h1]
    by_cases hx : x ∈ L
    · exact (by simpa using hC x hx : ‖w x‖ ≤ C).trans (le_max_left _ _)
    · exact (hLw hx).trans (le_max_right _ _)
  · simp only [h1]
    exact h p hp
  · rw [h1]
    exact hKw hx

end Close

namespace QuaternionBundle

section WeakGauge

variable {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T} [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] {A B B' : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u u' : M → ℍ[ℝ]}

/-- **Smooth transforms of a form** which need not be smooth are equivalent. -/
theorem IsWeakGauge.isGaugeEquivalent (h : F.IsWeakGauge A B u) (h' : F.IsWeakGauge A B' u')
    (hA : ∀ x i, (A x i).re = 0) (hB : F.IsConnection B) (hB' : F.IsConnection B') :
    F.IsGaugeEquivalent B B' := by
  have h1 : F.IsWeakGauge B B' fun x => star (u x) * u' x := by
    refine ⟨fun x => by rw [norm_mul, norm_star, h.norm_eq_one, h'.norm_eq_one, one_mul],
      (h.isLocalJet.pairing (F.isParallelPairing_mul.comp F.isParallel_star) h'.isLocalJet (C := 1)
        (fun x => (h.norm_eq_one x).le) fun x => (h'.norm_eq_one x).le).congr (ae_eq_refl _)
          (ae_of_all _ fun x => PiLp.ext fun i => ?_)⟩
    show star (u x * B x i - A x i * u x) * u' x + star (u x) * (u' x * B' x i - A x i * u' x) = _
    rw [star_sub, star_mul, star_mul, Quaternion.star_eq_neg.2 (hA x i),
      Quaternion.star_eq_neg.2 (hB.2 x i)]
    noncomm_ring
  obtain ⟨v, hv, -, hvA⟩ := h1.exists_mem_gaugeGroup hB.1 hB'.1
  exact ⟨v, hv, hvA⟩

end WeakGauge

end QuaternionBundle

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F}
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- The limit of a Cauchy sequence of approximate solutions, which need not be smooth. -/
theorem Perturbation.exists_isLimitSolution {B : ℕ → M → FormSpace} (hB : ∀ i, F.IsConnection (B i))
    (h : ∀ i j, i ≤ j → T.IsClose univ (B j) (B i) (2⁻¹ ^ i))
    (hF : ∀ i, eLpNorm (P.equation (B i)) 2 T.volume ≤ 2⁻¹ ^ i) :
    ∃ A₀, P.IsLimitSolution A₀ ∧ (∀ x k, (A₀ x k).re = 0) ∧
      (∃ b, MemLp b 4 T.volume ∧
        Tendsto (fun i => eLpNorm (B i - B 0 - b) 4 T.volume) atTop (𝓝 0)) ∧
      ∀ i, ∃ b, F.IsWeakTransform A₀ (B i) b 1 ∧
        ∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm b p T.volume ≤ 2⁻¹ ^ i := by
  have h2i : Tendsto (fun i : ℕ => (2⁻¹ : ℝ≥0∞) ^ i) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)
  have hsq : ∀ {f : ℕ → ℝ≥0∞}, (∀ i, f i ≤ 2⁻¹ ^ i) → Tendsto f atTop (𝓝 0) := fun hf =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2i (fun _ => zero_le) hf
  have hBm (i : ℕ) : StronglyMeasurable (B i) := (hB i).1.stronglyMeasurable
  obtain ⟨b', hb'm, hb'⟩ := T.exists_limit_of_isClose hBm h
  -- the imaginary part of the limit
  set b : M → FormSpace := fun x => toForm (imaginaryPart (b' x))
  have hb0 (x : M) (k : Fin 4) : (b x k).re = 0 := re_toForm _ k
  have hbm : StronglyMeasurable b := (toForm.continuous.comp
    imaginaryPart.continuous).comp_stronglyMeasurable hb'm
  have hbB (i : ℕ) (p : ℝ≥0∞) (hp : p ∈ ({2, 4} : Set ℝ≥0∞)) :
      eLpNorm (fun x => b x - (B i x - B 0 x)) p T.volume ≤ 2⁻¹ ^ i := by
    refine (eLpNorm_mono fun x => ?_).trans (hb' i p hp)
    have h1 : toForm (imaginaryPart (B i x - B 0 x)) = B i x - B 0 x :=
      toForm_imaginaryPart (((hB i).sub (hB 0)).2 x)
    have h2 : b x - (B i x - B 0 x) = toForm (imaginaryPart (b' x - (B i x - B 0 x))) := by
      rw [map_sub, map_sub, h1]
    rw [h2, LinearIsometry.norm_map]
    exact norm_imaginaryPart_le _
  set A₀ : M → FormSpace := B 0 + b with hA₀
  set β := fun i x => b x - (B i x - B 0 x) with hβ
  have hβA (i : ℕ) : A₀ = fun x => B i x + β i x := by
    funext x
    simp only [hA₀, hβ, Pi.add_apply]
    abel
  have hβm (i : ℕ) : AEStronglyMeasurable (β i) T.volume :=
    (hbm.sub ((hBm i).sub (hBm 0))).aestronglyMeasurable
  have hw (i : ℕ) : F.IsWeakTransform A₀ (B i) (β i) 1 := by
    rw [hβA i]
    exact QuaternionBundle.isWeakTransform_one ⟨hβm i, (hbB i 2 (by simp)).trans_lt (by simp)⟩
      fun x k => by simp [hβ, hb0, (hB i).2 x k, (hB 0).2 x k]
  have hb4 (p : ℝ≥0∞) (hp : p ∈ ({2, 4} : Set ℝ≥0∞)) : MemLp b p T.volume := by
    have h1 := hbB 0 p hp
    simp only [sub_self, sub_zero] at h1
    exact ⟨hbm.aestronglyMeasurable, h1.trans_lt (by simp)⟩
  have hBb (i : ℕ) (p : ℝ≥0∞) (hp : p ∈ ({2, 4} : Set ℝ≥0∞)) :
      eLpNorm (B i - B 0 - b) p T.volume ≤ 2⁻¹ ^ i := by
    rw [← eLpNorm_neg, neg_sub]
    exact hbB i p hp
  have hF2 (i : ℕ) : MemLp (P.equation (B i)) 2 T.volume :=
    ⟨((QuaternionBundle.isSmooth_selfDualCurvature (hB i).1).add
      (P.isSmooth (hB i))).stronglyMeasurable.aestronglyMeasurable, (hF i).trans_lt (by simp)⟩
  have hF0 : ConvergesInMean 2 T.volume (fun i => P.equation (B i)) 0 :=
    ⟨hF2, .zero, by simpa only [sub_zero] using hsq hF⟩
  refine ⟨A₀, Perturbation.isLimitSolution_of_convergesLocally hB (fun K hK => ?_)
    (PropertyP.ConvergesLocally.of_two hF0.convergesLocally), fun x k => ?_,
    ⟨b, hb4 4 (by simp), hsq fun i => hBb i 4 (by simp)⟩, fun i => ⟨β i, hw i, hbB i⟩⟩
  · refine ⟨fun i => (hB i).1.memLp_restrict 2 hK,
      ((hB 0).1.memLp_restrict 2 hK).add ((hb4 2 (by simp)).restrict K), hsq fun i => ?_⟩
    rw [hA₀, ← sub_sub]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hBb i 2 (by simp))
  · simp [hA₀, (hB 0).2 x k, hb0]

/-- **The limit of approximate solutions** which are Cauchy modulo gauge transformations. -/
theorem Perturbation.exists_isClose_of_cauchy (P : Perturbation F) (hE : finrank ℝ E = 4)
    {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ) {τ : M → ℝ} (hτ : IsExhaustion T.frame τ) {N S C₀ : ℝ≥0}
    (hN : F.imaginaryForms.IsCurvatureBound N) (hS : IsSobolevPiece I T.frame univ S)
    {κ : Type*} {l : Filter κ} [l.NeBot] {A : κ → M → FormSpace} (hA : ∀ n, F.IsConnection (A n))
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∃ s ∈ l, ∀ m ∈ s, ∀ n ∈ s, ∃ g ∈ F.gaugeGroup,
      T.IsClose K (F.gaugeTransform g (A m)) (A n) ε)
    (hb : ∀ᶠ n in l, ∃ B, F.IsGaugeEquivalent (A n) B ∧ ∃ K : ℝ, ∀ x, ‖B x‖ ≤ K)
    (hL : ∀ᶠ n in l, ∃ L : ℝ, ∀ i x, ‖F.selfDualCurvature (A n) i x‖ ≤ L)
    (hgap : ∀ᶠ n in l, F.HasGap (A n) C₀)
    (herr : ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞),
      Tendsto (fun n => eLpNorm (P.equation (A n)) p T.volume) l (𝓝 0))
    (hzero : ∀ᶠ n in l, ∀ B w : M → FormSpace, F.IsGaugeEquivalent (A n) B →
      (∃ K : ℝ, ∀ x, ‖B x‖ ≤ K) → F.IsConnection w → MemLp w 2 T.volume → MemLp w 4 T.volume →
      P.equation (B + w) = 0 → F.IsCoclosed B w → Tendsto w (cocompact M) (𝓝 0)) :
    ∃ B, F.IsConnection B ∧ P.equation B = 0 ∧ (∃ K : ℝ, ∀ x, ‖B x‖ ≤ K) ∧ F.HasGap B (2 * C₀) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∀ᶠ n in l,
        ∃ g ∈ F.gaugeGroup, T.IsClose K (F.gaugeTransform g (A n)) B ε := by
  have hpos : ∀ i : ℕ, (0 : ℝ≥0∞) < 2⁻¹ ^ i := fun i => ENNReal.pow_pos (by simp) i
  have hθ : ∀ i : ℕ, ((2⁻¹ ^ i : ℝ≥0) : ℝ≥0∞) = 2⁻¹ ^ i := fun i => by simp [ENNReal.inv_pow]
  have hθ0 : Tendsto (fun i : ℕ => (2⁻¹ : ℝ≥0) ^ i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) (by norm_num)
  obtain ⟨s, hs, hsn⟩ := (hgap.and (hL.and hzero)).exists_mem
  -- a Cauchy sequence of transforms
  obtain ⟨B, hBA, hBK, hBc, hBn⟩ := QuaternionBundle.exists_seq_isClose
    (fun n => (hA n).1.stronglyMeasurable) h hb
    (t := fun i => {n | ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞),
      eLpNorm (P.equation (A n)) p T.volume ≤ 2⁻¹ ^ i} ∩ s)
      fun i => inter_mem (by
        filter_upwards [(herr 2 (by simp)).eventually (ge_mem_nhds (hpos i)),
          (herr (12 / 5) (by simp)).eventually (ge_mem_nhds (hpos i))] with n h1 h2
        rintro p (rfl | rfl)
        exacts [h1, h2]) hs
  have hB (i : ℕ) : F.IsConnection (B i) := by
    obtain ⟨n, -, u, hu, h1⟩ := hBA i
    exact h1 ▸ (hA n).gaugeTransform hu
  have hBF (i : ℕ) (p : ℝ≥0∞) (hp : p ∈ ({2, 12 / 5} : Set ℝ≥0∞)) :
      eLpNorm (P.equation (B i)) p T.volume ≤ (2⁻¹ ^ i : ℝ≥0) := by
    obtain ⟨n, hn, u, hu, h1⟩ := hBA i
    refine (eLpNorm_congr_norm_ae (ae_of_all _ fun x => ?_)).trans_le
      ((hn.1 p hp).trans_eq (hθ i).symm)
    rw [← h1]
    exact P.norm_equation_gaugeTransform (hA n) hu x
  obtain ⟨A₀, hA₀, hAre, ⟨b, hb4, hbB⟩, hw⟩ :=
    P.exists_isLimitSolution hB hBc fun i => (hBF i 2 (by simp)).trans_eq (hθ i)
  obtain ⟨K, hK⟩ := QuaternionBundle.exists_eLpNorm_four_le_of_tendsto hτ hN
    (F.imaginaryForms.isEmbedded hS) (fun i => ⟨hB i, hBK i⟩) hb4 hbB
  have key (δ : ℝ≥0) (hδ : 0 < δ) (hKδ : K * (2 * δ ^ 2) < δ) : ∀ᶠ i in atTop,
      ∃ B' u, F.IsSolution P.toFun B' ∧ F.IsWeakGauge A₀ B' u ∧
        ∃ K, IsCompact K ∧ T.IsClose K B' (B i) δ := by
    have hf : Continuous fun θ : ℝ≥0 => K * (θ + (P.majorant.bound + 2 * (P.bound * C₀ +
        (S + 1) ^ 2 * (C₀ + 3) * θ) + 1) * θ + 2 * δ ^ 2 +
          2 * (2 * ((S + 1) ^ 2 * (C₀ + 3) * θ)) * δ) := by fun_prop
    have h1 := (hf.tendsto 0).comp hθ0
    filter_upwards [hK, h1.eventually (gt_mem_nhds (by simpa using hKδ)),
      hθ0.eventually (ge_mem_nhds hδ)] with i hKi hi hi'
    obtain ⟨b, hb, hbp⟩ := hw i
    obtain ⟨n, hn, v, hv, hni⟩ := hBA i
    obtain ⟨hgap, ⟨L, hL⟩, hzero⟩ := hsn n hn.2
    obtain ⟨R, hR⟩ := hBK i
    obtain ⟨w, u, hwI, hu, hwc, hsol, hw2, hw4⟩ := hA₀.exists_isSolution_add hE hχ hτ hN (hB i)
      (fun x => (hR x).trans (Real.le_coe_toNNReal R)) (hni ▸ hgap.gaugeTransform hv) (L := L)
      (fun k x => by
        rw [← hni, QuaternionBundle.selfDualCurvature_gaugeTransform ((hA n).1.isDiffAt x)
          (hv.1.isSmoothAt x) (QuaternionBundle.ne_zero_of_mem_gaugeGroup hv x)]
        simpa [hv.2 x] using hL k x) hKi
      (fun η ζ hη hηζ => hη.eLpNorm_curvatureBracket_le hS (hB i).2 hηζ
        ((F.isSmooth_selfDualCurvature (hB i).1).add
          (P.isSmooth (hB i))).stronglyMeasurable.aestronglyMeasurable (L := P.bound)
        (fun x => by
          rw [sub_add_cancel_left, norm_neg]
          exact NNReal.coe_le_coe.2 (enorm_le_coe.1 (P.enorm_le x (hB i)))) (hBF i _ (by simp)))
      (hBF i 2 (by simp)) hi hb ((hbp 2 (by simp)).trans_eq (hθ i).symm)
      ((hbp 4 (by simp)).trans ((hθ i).symm.trans_le (ENNReal.coe_le_coe.2 hi')))
    have hwm := hwI.1.stronglyMeasurable.aestronglyMeasurable (μ := T.volume)
    have hw2' : eLpNorm w 2 T.volume ≤ δ := hw2.trans ((hbp 2 (by simp)).trans
      ((hθ i).symm.trans_le (ENNReal.coe_le_coe.2 hi')))
    refine ⟨B i + w, u, hsol, hu.isWeakGauge, hwI.1.exists_isClose
      (hzero (B i) w ⟨v, hv, hni⟩ (hBK i) hwI ⟨hwm, hw2'.trans_lt ENNReal.coe_lt_top⟩
        ⟨hwm, hw4.trans_lt ENNReal.coe_lt_top⟩ (Perturbation.isSolution_iff.1 hsol).2 hwc)
      (ENNReal.coe_pos.2 hδ) ?_ _⟩
    rintro p (rfl | rfl)
    exacts [hw2', hw4]
  have hδ₁ (δ : ℝ≥0) (hδ : 0 < δ) (h1 : δ ≤ 1 / (4 * (K + 1))) : K * (2 * δ ^ 2) < δ := by
    rw [le_div_iff₀ (by positivity), ← NNReal.coe_le_coe] at h1
    rw [← NNReal.coe_pos] at hδ
    rw [← NNReal.coe_lt_coe]
    push_cast at h1 ⊢
    nlinarith [mul_le_mul_of_nonneg_left h1 hδ.le, mul_pos hδ hδ]
  have hδ₀ : 0 < 1 / (4 * (K + 1)) := by positivity
  have hδ₂ : 0 < 1 / (4 * ((S + 1) * (C₀ ^ 2 + 1))) := by positivity
  obtain ⟨i, B', u, hB', hu, L, -, hLc⟩ :=
    (key _ (lt_min hδ₀ hδ₂) (hδ₁ _ (lt_min hδ₀ hδ₂) (min_le_left _ _))).exists
  have hBs (i : ℕ) {B' : M → FormSpace} (hB' : F.IsConnection B') :
      AEStronglyMeasurable (fun x => B i x - B' x) T.volume :=
    ((hB i).sub hB').1.stronglyMeasurable.aestronglyMeasurable
  refine ⟨B', hB'.isConnection, (Perturbation.isSolution_iff.1 hB').2, ?_, ?_, fun ε hε => ?_⟩
  · obtain ⟨b, hb⟩ := hLc.exists_norm_le
    obtain ⟨c, hc⟩ := hBK i
    exact ⟨b + c, fun x => by simpa using norm_add_le_of_le (hb x) (hc x)⟩
  · obtain ⟨n, hn, v, hv, hni⟩ := hBA i
    have h1 : F.HasGap (B i) C₀ := hni ▸ (hsn n hn.2).1.gaugeTransform hv
    refine h1.of_near hS (fun K hK => (hB i).1.memLp_restrict ∞ hK)
      (fun K hK => hB'.isConnection.1.memLp_restrict ∞ hK)
      (hB'.isConnection.sub (hB i)).1.stronglyMeasurable.aestronglyMeasurable (hB i).2
      (hLc.eLpNorm_le 4 (by simp)) ?_
    have h2 : 0 < (S + 1) * (C₀ ^ 2 + 1) := by positivity
    refine (mul_le_mul' le_rfl (mul_le_mul' (min_le_right _ _) le_rfl)).trans_eq ?_
    field_simp
  obtain ⟨δ', hδ', hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.half_pos hε.ne')
  have hδ : 0 < min δ' (1 / (4 * (K + 1))) := lt_min (ENNReal.coe_pos.1 hδ') hδ₀
  obtain ⟨j, ⟨B'', u', hB'', hu', L, hL, hLc⟩, hj⟩ :=
    ((key _ hδ (hδ₁ _ hδ (min_le_right _ _))).and (hθ0.eventually (ge_mem_nhds hδ))).exists
  obtain ⟨v, hv, hvB⟩ := hu'.isGaugeEquivalent hu hAre hB''.isConnection hB'.isConnection
  obtain ⟨L', hL', hL'c⟩ := hBn j
  refine ⟨L' ∪ L, hL'.union hL, ?_⟩
  filter_upwards [hL'c] with n ⟨g, hg, hgc⟩
  refine ⟨g * v, F.gaugeGroup.mul_mem hg hv, ?_⟩
  rw [QuaternionBundle.gaugeTransform_mul hg hv, ← hvB]
  have h1 := hgc.trans hLc.symm (((hA n).gaugeTransform hg).sub
    (hB j)).1.stronglyMeasurable.aestronglyMeasurable (hBs j hB''.isConnection)
  refine (h1.of_norm_eq fun x => QuaternionBundle.norm_gaugeTransform_sub_gaugeTransform (hv.2 x)
    _ _).mono subset_rfl (le_trans (add_le_add ?_ ?_) (ENNReal.add_halves ε).le)
  · rw [← hθ]
    exact (ENNReal.coe_le_coe.2 (hj.trans (min_le_left _ _))).trans hδε.le
  · exact (ENNReal.coe_le_coe.2 (min_le_left _ _)).trans hδε.le

end FurtherProofs.InstantonKnot
