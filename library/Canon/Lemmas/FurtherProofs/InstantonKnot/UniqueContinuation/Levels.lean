/-
Unique continuation from one side of the levels of a function to the other side.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.BoundedJet
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.LevelWeight
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.WeightedMeasure

/-!
# Unique continuation across levels

Let `t` be a function without critical points on an open set of a Riemannian manifold.  The
equations of Dirac type which occur on ends, on necks and in tubes about circles have a part of
order zero which need not be local, but it commutes with functions of `t`.  A solution of class
`L²_1` which vanishes between some levels vanishes, if its support between any two levels is
compact.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.IsLocalJet.ae_eq_zero_of_levels`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (IsDiracSymbol contDiff_neckWeight neckWeight)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {t : M → ℝ}
  {N : Set M} {f : M → V} {g : M → PiLp 2 fun _ : Fin n => V} {ψ : M → ℝ} {χ : ℝ → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Products of cut-offs and functions of `t` are smooth. -/
theorem contMDiff_mul_comp (hN : IsOpen N) (ht : ContMDiffOn I 𝓘(ℝ) ∞ t N)
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψN : tsupport ψ ⊆ N) (hχ : ContDiff ℝ ∞ χ) :
    ContMDiff I 𝓘(ℝ) ∞ fun x => ψ x * χ (t x) := fun x => by
  by_cases hx : x ∈ tsupport ψ
  · exact hψ.contMDiffAt.mul (hχ.contMDiff.contMDiffAt.comp x
      (ht.contMDiffAt (hN.mem_nhds (hψN hx))))
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    rw [hy, Pi.zero_apply, zero_mul]

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M]

omit [FiniteDimensional ℝ W] [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Estimates for smooth sections hold for sections of local class `L²_1`. -/
private theorem IsLocalJet.integral_weight_le (hfg : F.IsLocalJet f g) {κ : M → ℝ}
    (hκ : ContMDiff I 𝓘(ℝ) ∞ κ) (hc : HasCompactSupport κ) (ht : ContinuousOn t (tsupport κ))
    {l b r C : ℝ} (h : ∀ v, F.IsSmooth v → tsupport v ⊆ tsupport κ →
      r * ∫ x, ‖neckWeight l b (t x) • v x‖ ^ 2 ∂T.volume ≤
        C * ∫ x, ‖neckWeight l b (t x) • ∑ i, γ i (F.deriv i v x)‖ ^ 2 ∂T.volume) :
    r * ∫ x, ‖neckWeight l b (t x) • κ x • f x‖ ^ 2 ∂T.volume ≤
      C * ∫ x, ‖neckWeight l b (t x) •
        ∑ i, γ i (frameDeriv T.frame i κ x • f x + κ x • g x i)‖ ^ 2 ∂T.volume := by
  obtain ⟨w, hw, h1, h2⟩ := hfg
  obtain ⟨h3, h4⟩ := convergesLocally_smul hw h1 h2 hκ
  set u : ℕ → M → V := fun k x => κ x • w k x
  have hu (k : ℕ) : F.IsSmooth (u k) := (hw k).smul hκ
  have hus (k : ℕ) : tsupport (u k) ⊆ tsupport κ := tsupport_smul_subset_left _ _
  set μ := T.volume.restrict (tsupport κ)
  have hm : MeasurableSet (tsupport κ) := (isClosed_tsupport κ).measurableSet
  have ht : MemLp (fun x => neckWeight l b (t x)) ⊤ μ := by
    have h5 := (contDiff_neckWeight l b).continuous.comp_continuousOn ht
    obtain ⟨C, hC⟩ := hc.isCompact.exists_bound_of_continuousOn h5
    exact memLp_top_of_bound (h5.aestronglyMeasurable hm) C ((ae_restrict_mem hm).mono hC)
  have h5 : ConvergesInMean 2 μ (fun k x => neckWeight l b (t x) • u k x)
      fun x => neckWeight l b (t x) • κ x • f x :=
    convergesInMean_top_bilin (ContinuousLinearMap.lsmul ℝ ℝ) ht (h3 _ hc)
  have h6 : ConvergesInMean 2 μ (fun k x => neckWeight l b (t x) • ∑ i, γ i (F.deriv i (u k) x))
      fun x => neckWeight l b (t x) •
        ∑ i, γ i (frameDeriv T.frame i κ x • f x + κ x • g x i) := by
    refine convergesInMean_top_bilin (ContinuousLinearMap.lsmul ℝ ℝ) ht ?_
    have h7 := (convergesInMean_piLp (a := fun k => F.gradient (u k)) (b := fun x => WithLp.toLp 2
      fun i => frameDeriv T.frame i κ x • f x + κ x • g x i) fun i => h4 i _ hc).clm (symbolMap γ)
    simpa [gradient_apply] using h7
  have h7 := (h5.tendsto_integral_inner h5).2.2.const_mul r
  have h8 := (h6.tendsto_integral_inner h6).2.2.const_mul C
  simp only [real_inner_self_eq_norm_sq] at h7 h8
  have hr {G : M → ℝ} (h0 : ∀ x ∉ tsupport κ, G x = 0) : ∫ x, G x ∂μ = ∫ x, G x ∂T.volume :=
    setIntegral_eq_integral_of_forall_compl_eq_zero h0
  rw [← hr fun x hx => ?_, ← hr fun x hx => ?_]
  · refine le_of_tendsto_of_tendsto' h7 h8 fun k => ?_
    rw [hr fun x hx => ?_, hr fun x hx => ?_]
    · exact h _ (hu k) (hus k)
    · simp [deriv_eq_zero_of_notMem_tsupport _ fun h' => hx (hus k h')]
    · simp [u, image_eq_zero_of_notMem_tsupport hx]
  · simp [image_eq_zero_of_notMem_tsupport hx, frameDeriv_eq_zero_of_notMem_tsupport T.frame _ hx]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- The norms of the restrictions of a section to the levels. -/
private def levelMeasure (T : MetricFrame I M n) (t : M → ℝ) (N : Set M) (f : M → V) : Measure ℝ :=
  ((T.volume.restrict N).withDensity fun x => ‖f x‖ₑ ^ 2).map t

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [T2Space M] in
private theorem aemeasurable_levels (hN : IsOpen N) (ht : ContinuousOn t N) (f : M → V) :
    AEMeasurable t ((T.volume.restrict N).withDensity fun x => ‖f x‖ₑ ^ 2) :=
  (ht.aemeasurable hN.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)

omit [FiniteDimensional ℝ V] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
private theorem integral_levelMeasure (hN : IsOpen N) (ht : ContinuousOn t N)
    (hf : AEStronglyMeasurable f T.volume) {G : ℝ → ℝ} (hG : Continuous G) :
    ∫ s, G s ^ 2 ∂levelMeasure T t N f = ∫ x in N, ‖G (t x) • f x‖ ^ 2 ∂T.volume := by
  rw [levelMeasure, integral_map (f := fun s => G s ^ 2) (aemeasurable_levels hN ht f)
      (hG.pow 2).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ (hf.restrict.enorm.pow_const 2)
      (ae_of_all _ fun x => by simp)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [norm_smul, mul_pow, mul_comm]

/-- **Unique continuation across levels.**  Between two levels the section has compact support, up
to sets where it vanishes, and there the principal part is bounded by the section after
multiplication by functions of `t`. -/
theorem IsLocalJet.ae_eq_zero_of_levels [NeZero n] (hfg : F.IsLocalJet f g)
    (hF : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ) (hN : IsOpen N)
    (ht : ContMDiffOn I 𝓘(ℝ) ∞ t N) (hdt : ∀ x ∈ N, ∃ i, frameDeriv T.frame i t x ≠ 0) {J : Set ℝ}
    (hJ : IsOpen J) (hJc : J.OrdConnected) (hNJ : MapsTo t N J)
    (h : ∀ K ⊆ J, IsCompact K → ∃ (ψ : M → ℝ) (C : ℝ), ContMDiff I 𝓘(ℝ) ∞ ψ ∧
      HasCompactSupport ψ ∧ tsupport ψ ⊆ N ∧
      (∀ᵐ x ∂T.volume, x ∈ N → t x ∈ K → f x ≠ 0 → ψ =ᶠ[𝓝 x] fun _ => 1) ∧
        ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ K →
          ∫ x, ‖(ψ x * χ (t x)) • ∑ i, γ i (g x i)‖ ^ 2 ∂T.volume ≤
            C * ∫ x, ‖(ψ x * χ (t x)) • f x‖ ^ 2 ∂T.volume) {O : Set ℝ} (hO : IsOpen O)
    (hne : (J ∩ O).Nonempty) (h0 : ∀ᵐ x ∂T.volume, x ∈ N → t x ∈ O → f x = 0) :
    ∀ᵐ x ∂T.volume, x ∈ N → f x = 0 := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have hNm : MeasurableSet N := hN.measurableSet
  have hfm : AEStronglyMeasurable f T.volume := by
    let K : CompactExhaustion M := default
    rw [← Measure.restrict_univ (μ := T.volume), ← K.iUnion_eq, aestronglyMeasurable_iUnion_iff]
    exact fun k => (hfg.memLp (K.isCompact k)).1
  have hmap {A : Set ℝ} (hA : MeasurableSet A) :
      levelMeasure T t N f A = ∫⁻ x in N ∩ t ⁻¹' A, ‖f x‖ₑ ^ 2 ∂T.volume := by
    rw [levelMeasure, Measure.map_apply_of_aemeasurable (aemeasurable_levels hN ht.continuousOn f)
      hA, withDensity_apply', Measure.restrict_restrict' hNm, inter_comm]
  have hmeas {A : Set M} : AEMeasurable (fun x => ‖f x‖ₑ ^ 2) (T.volume.restrict A) :=
    hfm.restrict.enorm.pow_const 2
  have hNK {K : Set ℝ} (hK : IsCompact K) : MeasurableSet (N ∩ t ⁻¹' K) := by
    have h1 := ht.continuousOn.isOpen_inter_preimage hN hK.isClosed.isOpen_compl
    rw [← sdiff_sdiff_right_self, sdiff_eq N (t ⁻¹' K), ← preimage_compl]
    exact hNm.diff h1.measurableSet
  have h1 := measure_eq_zero_of_weight_le hJ hJc (m := levelMeasure T t N f)
    (fun K hKJ hK => ?_) (fun K hKJ hK => ?_) hO hne ?_
  · rw [hmap hJ.measurableSet, inter_eq_left.2 (show N ⊆ t ⁻¹' J from hNJ),
      lintegral_eq_zero_iff' hmeas] at h1
    filter_upwards [(ae_restrict_iff' hNm).1 h1] with x hx hxN
    simpa using hx hxN
  · obtain ⟨ψ, -, -, hψc, -, hψ, -⟩ := h K hKJ hK
    have hm := (isClosed_tsupport ψ).measurableSet
    rw [hmap hK.measurableSet, ← lintegral_inter_add_sdiff _ _ hm,
      (setLIntegral_eq_zero_iff' ((hNK hK).diff hm) hmeas).2 ?_, add_zero]
    · refine (lintegral_mono_set inter_subset_right).trans_lt ?_
      simpa [HasFiniteIntegral] using ((hfg.memLp hψc).integrable_norm_pow two_ne_zero).2
    · filter_upwards [hψ] with x hx hx'
      by_contra h0
      have h1 := hx hx'.1.1 hx'.1.2 (by simpa using h0)
      exact hx'.2 (subset_tsupport ψ (by rw [Function.mem_support, h1.self_of_nhds]; simp))
  · obtain ⟨ψ, C₀, hψs, hψc, hψN, hψ, hC₀⟩ := h K hKJ hK
    obtain ⟨η, hη, C, c, hC, hE⟩ := exists_integral_weight_le hF hγ hN ht hdt hψc hψN
    obtain ⟨G, hG⟩ := (isBoundedCutoff_of_hasCompactSupport T
      (contMDiff_mul_comp hN ht hψs hψN contDiff_id) hψc.mul_right).exists_bound
    refine ⟨η, hη, c + 2 * C * |C₀|, 2 * C * (n * G) ^ 2, fun θ hθ hθK l hl b hb => ?_⟩
    set κ : M → ℝ := fun x => ψ x * θ (t x)
    have hκψ : tsupport κ ⊆ tsupport ψ := tsupport_mul_subset_left
    have hκ0 (x : M) (hxN : x ∈ N) (hx : t x ∉ tsupport θ) : x ∉ tsupport κ :=
      notMem_tsupport_iff_eventuallyEq.2 (by
        filter_upwards [(ht.continuousOn.continuousAt (hN.mem_nhds hxN)).eventually
          (notMem_tsupport_iff_eventuallyEq.1 hx)] with y hy
        simp only [κ, hy, Pi.zero_apply, mul_zero])
    have hw := contDiff_neckWeight l b
    have hθ' : ContDiff ℝ ∞ (_root_.deriv θ) := (contDiff_infty_iff_deriv.1 hθ).2
    have hconv {χ : ℝ → ℝ} (hχK : tsupport χ ⊆ K) : ∫ x, ‖(ψ x * χ (t x)) • f x‖ ^ 2 ∂T.volume =
        ∫ x in N, ‖χ (t x) • f x‖ ^ 2 ∂T.volume := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := N) fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (hψN h)]; simp]
      refine setIntegral_congr_ae hNm ?_
      filter_upwards [hψ] with x hx hxN
      by_cases h1 : t x ∈ K ∧ f x ≠ 0
      · rw [(hx hxN h1.1 h1.2).self_of_nhds, one_mul]
      · obtain h2 | h2 := not_and_or.1 h1
        · rw [image_eq_zero_of_notMem_tsupport fun h => h2 (hχK h), mul_zero]
        · rw [not_not.1 h2, smul_zero, smul_zero]
    have hwθ : tsupport (fun s => neckWeight l b s * θ s) ⊆ K := tsupport_mul_subset_right.trans hθK
    have hwθ' : tsupport (fun s => neckWeight l b s * _root_.deriv θ s) ⊆ K :=
      tsupport_mul_subset_right.trans (tsupport_deriv_subset.trans hθK)
    have e1 := hfg.integral_weight_le (γ := γ) (contMDiff_mul_comp hN ht hψs hψN hθ)
      hψc.mul_right (ht.continuousOn.mono (hκψ.trans hψN)) (r := l - c) (C := C) (l := l) (b := b)
      fun v hv hvκ => hE v hv (hvκ.trans hκψ) l (le_trans (by
        have := mul_nonneg hC (abs_nonneg C₀); linarith) hl) b fun x hx =>
          hb _ (by_contra fun h => hκ0 x (hψN (hκψ (hvκ hx))) h (hvκ hx))
    have e2 := hC₀ _ (hw.mul hθ) hwθ
    rw [integral_levelMeasure (G := fun s => neckWeight l b s * θ s) hN ht.continuousOn hfm
        (hw.continuous.mul hθ.continuous), ← hconv hwθ,
      integral_levelMeasure (G := fun s => neckWeight l b s * _root_.deriv θ s) hN ht.continuousOn
        hfm (hw.continuous.mul hθ'.continuous), ← hconv hwθ']
    have e3 : ∫ x, ‖neckWeight l b (t x) • κ x • f x‖ ^ 2 ∂T.volume =
        ∫ x, ‖(ψ x * (neckWeight l b (t x) * θ (t x))) • f x‖ ^ 2 ∂T.volume := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [κ, smul_smul, mul_left_comm]
    have e4 : ∫ x, ‖neckWeight l b (t x) •
        ∑ i, γ i (frameDeriv T.frame i κ x • f x + κ x • g x i)‖ ^ 2 ∂T.volume ≤
          2 * ∫ x, ‖(ψ x * (neckWeight l b (t x) * θ (t x))) • ∑ i, γ i (g x i)‖ ^ 2 ∂T.volume +
            2 * (n * G) ^ 2 * ∫ x, ‖(ψ x * (neckWeight l b (t x) * _root_.deriv θ (t x))) • f x‖ ^ 2
              ∂T.volume := by
      have i1 := (PropertyP.memLp_smul_of_restrict (fun K hK => by
        simpa [Function.comp_def] using (symbolMap γ).comp_memLp' (hfg.memLp_deriv hK))
        (contMDiff_mul_comp hN ht hψs hψN (hw.mul hθ)).continuous
          hψc.mul_right).integrable_norm_pow two_ne_zero
      have i2 := (PropertyP.memLp_smul_of_restrict (fun K hK => hfg.memLp hK)
        (contMDiff_mul_comp hN ht hψs hψN (hw.mul hθ')).continuous
          hψc.mul_right).integrable_norm_pow two_ne_zero
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (i1.const_mul 2) (i2.const_mul _)]
      refine integral_mono_of_nonneg (.of_forall fun x => by positivity)
        ((i1.const_mul 2).add (i2.const_mul _)) ?_
      filter_upwards [hψ] with x hx
      have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG x).1
      have h1 : ‖∑ i, γ i (frameDeriv T.frame i κ x • f x)‖ ≤
          n * G * ‖(ψ x * _root_.deriv θ (t x)) • f x‖ := by
        by_cases hf0 : f x = 0
        · simp [hf0]
        by_cases hxκ : x ∈ tsupport κ
        · have hxN := hψN (hκψ hxκ)
          have h2 := hx hxN (hθK (by_contra fun h => hκ0 x hxN h hxκ)) hf0
          have h3 : κ =ᶠ[𝓝 x] fun y => θ (t y) := by
            filter_upwards [h2] with y hy
            simp only [κ, hy, one_mul]
          have h4 : (fun y => ψ y * id (t y)) =ᶠ[𝓝 x] t := by
            filter_upwards [h2] with y hy
            simp only [hy, one_mul, id_eq]
          refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
            (G * ‖(ψ x * _root_.deriv θ (t x)) • f x‖) fun i _ => ?_).trans_eq (by simp; ring))
          have h5 : |frameDeriv T.frame i t x| ≤ G := by
            have := (hG x).2 i
            rwa [frameDeriv, h4.mfderiv_eq] at this
          have h6 : frameDeriv T.frame i κ x = _root_.deriv θ (t x) * frameDeriv T.frame i t x := by
            rw [← PropertyP.frameDeriv_comp_real (hθ.differentiable (by simp) _)
              ((ht.contMDiffAt (hN.mem_nhds hxN)).mdifferentiableAt (by simp)) i, frameDeriv,
              frameDeriv, h3.mfderiv_eq]
            rfl
          rw [hγ.norm_map, h6, h2.self_of_nhds, one_mul, mul_comm, mul_smul, norm_smul,
            Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
        · simp only [frameDeriv_eq_zero_of_notMem_tsupport T.frame _ hxκ, zero_smul, map_zero,
            Finset.sum_const_zero, norm_zero]
          positivity
      have h2 : ‖∑ i, γ i (frameDeriv T.frame i κ x • f x + κ x • g x i)‖ ≤
          ‖(ψ x * θ (t x)) • ∑ i, γ i (g x i)‖ +
            n * G * ‖(ψ x * _root_.deriv θ (t x)) • f x‖ := by
        simp only [map_add, Finset.sum_add_distrib]
        rw [add_comm]
        refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) h1)
        simp only [map_smul, ← Finset.smul_sum, κ]
      have h3 := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h2 2).trans
        add_sq_le) (sq_nonneg (neckWeight l b (t x)))
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, abs_mul] at h3 ⊢
      linarith
    rw [e3] at e1
    have e5 : 0 ≤ ∫ x, ‖(ψ x * (neckWeight l b (t x) * θ (t x))) • f x‖ ^ 2 ∂T.volume :=
      integral_nonneg fun x => by positivity
    have e6 := mul_le_mul_of_nonneg_left e4 hC
    have e7 := mul_le_mul_of_nonneg_left e2 hC
    have e8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C₀) e5) hC
    linarith
  · rw [hmap (hJ.inter hO).measurableSet, lintegral_eq_zero_iff' hmeas]
    refine (ae_restrict_iff' (ht.continuousOn.isOpen_inter_preimage hN
      (hJ.inter hO)).measurableSet).2 ?_
    filter_upwards [h0] with x hx hxN
    simp [hx hxN.1 hxN.2.2]

end FurtherProofs.InstantonKnot.MetricBundle
