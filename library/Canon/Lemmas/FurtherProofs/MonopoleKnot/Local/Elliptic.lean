/-
Elliptic estimates on framed four-manifolds with a coefficient in the critical norm.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SobolevProduct
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.DiracOperator

/-!
# Elliptic estimates in dimension four

Let `D v = ∑ i, γ i (e i v) + Z v` be an operator of Dirac type on a framed manifold of dimension
four.  For coefficients `f` which are small in `L⁴` near each point, all at once, the equation
`D v + B f v = s` gains one derivative over compact sets, with one constant for all `f`.  So does
the quadratic equation `D f + q f f = s`.

## Main definition

* `FurtherProofs.MonopoleKnot.IsEquiSmall e K S`: the functions of `S` are small in `L⁴` near each
  point of `K`.

## Main results

* `FurtherProofs.MonopoleKnot.exists_sobolevSize_succ_le`: the linear equation.
* `FurtherProofs.MonopoleKnot.exists_sobolevSize_succ_le_of_quadratic`: the quadratic equation.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Module Filter
open FurtherProofs.PropertyP (IsDiracSymbol doubleSymbol)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {ι : Type*} [Fintype ι]
  {e : ι → (x : M) → TangentSpace I x} {K K' : Set M}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

omit [T2Space M] [FiniteDimensional ℝ V] in
/-- A function which agrees near each point of `K` with one of finitely many functions. -/
theorem sobolevSize_le_sum (he : IsLocalFrameOn I E ∞ e univ) (hK : MeasurableSet K)
    {κ : Type*} (t : Finset κ) {v : M → V} {w : κ → M → V}
    (hw : ∀ j ∈ t, ContMDiff I 𝓘(ℝ, V) ∞ (w j)) (h : ∀ y ∈ K, ∃ j ∈ t, v =ᶠ[𝓝 y] w j) (k : ℕ) :
    sobolevSize e K k v ≤ ∑ j ∈ t, sobolevSize e univ k (w j) := by
  induction k generalizing v w with
  | zero =>
    calc eLpNorm v 2 ((frameVolume e).restrict K)
        ≤ eLpNorm (∑ j ∈ t, fun y ↦ ‖w j y‖) 2 ((frameVolume e).restrict K) := by
          refine eLpNorm_mono_ae ((ae_restrict_iff' hK).2 (ae_of_all _ fun y hy ↦ ?_))
          obtain ⟨j, hj, hvj⟩ := h y hy
          rw [Finset.sum_apply, hvj.self_of_nhds]
          exact (Finset.single_le_sum (f := fun j ↦ ‖w j y‖) (fun _ _ ↦ norm_nonneg _) hj).trans
            (le_abs_self _)
      _ ≤ eLpNorm (∑ j ∈ t, fun y ↦ ‖w j y‖) 2 (frameVolume e) := eLpNorm_restrict_le _ _ _ _
      _ ≤ ∑ j ∈ t, eLpNorm (fun y ↦ ‖w j y‖) 2 (frameVolume e) :=
          eLpNorm_sum_le (fun j hj ↦ (hw j hj).continuous.norm.aestronglyMeasurable) one_le_two
      _ = _ := by simp [sobolevSize_zero]
  | succ k ih =>
    simp only [sobolevSize_succ]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    refine add_le_add (ih hw h) (Finset.sum_le_sum fun i _ ↦ ih
      (fun j hj ↦ contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (hw j hj))
      fun y hy ↦ ?_)
    obtain ⟨j, hj, hvj⟩ := h y hy
    exact ⟨j, hj, hvj.eventuallyEq_nhds.mono fun z hz ↦
      congrArg (fun L : TangentSpace I z →L[ℝ] V ↦ L (e i z)) hz.mfderiv_eq⟩

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [DecidableEq ι] {γ : ι → V →L[ℝ] W}

/-- The square of the norm in `L²`. -/
private theorem integral_norm_sq_eq {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : X → F} (hf : MemLp f 2 μ) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  rw [← PropertyP.norm_sq_eq_integral hf.coeFn_toLp, Lp.norm_toLp]

/-- **Gårding's inequality** for functions with support in a compact set. -/
theorem exists_sobolevSize_one_le (he : IsLocalFrameOn I E ∞ e univ) (hγ : IsDiracSymbol γ)
    (hK : IsCompact K) : ∃ C : ℝ≥0, ∀ w : M → V, ContMDiff I 𝓘(ℝ, V) ∞ w → tsupport w ⊆ K →
      sobolevSize e univ 1 w ≤ C * (eLpNorm (fun x ↦ ∑ i, γ i (frameDeriv e i w x)) 2
        (frameVolume e) + eLpNorm w 2 (frameVolume e)) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hc : Continuous fun x ↦ ∑ i, ∑ j, ∑ k, |structureFunction he i j k x| :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      continuous_finsetSum _ fun k _ ↦
        (contMDiff_structureFunction he i j k).continuous.abs
  obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have hN' : ∀ x ∈ K, ∀ i j k, |structureFunction he i j k x| ≤ N := fun x hx i j k ↦ by
    refine le_trans ?_ ((le_abs_self _).trans (hN x hx))
    refine le_trans ?_ (Finset.single_le_sum (fun i _ ↦ by positivity) (Finset.mem_univ i))
    refine le_trans ?_ (Finset.single_le_sum (fun j _ ↦ by positivity) (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun k ↦ |structureFunction he i j k x|)
      (fun k _ ↦ by positivity) (Finset.mem_univ k)
  set G := FrameDiracType.gardingConstant (doubleSymbol γ) N
  have hG0 : 0 ≤ G := FrameDiracType.gardingConstant_nonneg _ N
  set c : ℝ≥0 := ⟨2 + √G, by positivity⟩
  refine ⟨1 + ∑ _i : ι, c, fun w hw hs ↦ ?_⟩
  have hwc : HasCompactSupport w := hK.of_isClosed_subset (isClosed_tsupport w) hs
  set L : V →L[ℝ] WithLp 2 (V × W) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl ℝ V W
  have hL : ∀ v, ‖L v‖ = ‖v‖ := fun v ↦ by
    rw [WithLp.prod_norm_eq_of_L2]
    simp [L]
  have hd : ∀ i x, frameDeriv e i (fun y ↦ L (w y)) x = L (frameDeriv e i w x) := fun i x ↦
    frameDeriv_clm_apply e i L (hw.mdifferentiableAt (by simp))
  have h := FrameDiracType.integral_sq_frameDeriv_le_of_bound he (σ := doubleSymbol γ)
    (fun i p q ↦ PropertyP.doubleSymbol_skew γ i p q)
    (fun i j p ↦ PropertyP.doubleSymbol_anticomm hγ i j p)
    (u := fun x ↦ L (w x)) (L.contMDiff.comp hw) (hwc.comp_left (map_zero L))
    fun x hx ↦ hN' x (hs (tsupport_comp_subset (map_zero L) w hx))
  have hσ : ∀ x, ‖∑ i, doubleSymbol γ i (L (frameDeriv e i w x))‖ =
      ‖∑ i, γ i (frameDeriv e i w x)‖ := fun x ↦ by
    have h1 : ∑ i, doubleSymbol γ i (L (frameDeriv e i w x)) =
        WithLp.toLp 2 ((0 : V), ∑ i, γ i (frameDeriv e i w x)) := by
      refine (WithLp.equiv 2 (V × W)).injective (Prod.ext ?_ ?_)
      · simp [WithLp.ofLp_sum, Prod.fst_sum, L, doubleSymbol]
      · simp [WithLp.ofLp_sum, Prod.snd_sum, L, doubleSymbol]
    rw [h1, WithLp.prod_norm_eq_of_L2]
    simp
  simp only [hd, hL, hσ] at h
  have hdw (i : ι) := contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hw
  have hdc (i : ι) : HasCompactSupport (frameDeriv e i w) := hasCompactSupport_frameDeriv e i hwc
  have h0 := hw.continuous.memLp_of_hasCompactSupport (μ := frameVolume e) (p := 2) hwc
  have h1 (i : ι) := (hdw i).continuous.memLp_of_hasCompactSupport (μ := frameVolume e) (p := 2)
    (hdc i)
  have h2 : MemLp (fun x ↦ ∑ i, γ i (frameDeriv e i w x)) 2 (frameVolume e) :=
    memLp_finsetSum _ fun i _ ↦ (γ i).comp_memLp' (h1 i)
  rw [integral_finsetSum _ fun i _ ↦ (h1 i).integrable_norm_pow two_ne_zero,
    integral_norm_sq_eq h0, integral_norm_sq_eq h2] at h
  simp only [fun i ↦ integral_norm_sq_eq (h1 i)] at h
  have h3 (i : ι) : eLpNorm (frameDeriv e i w) 2 (frameVolume e) ≤
      c * (eLpNorm (fun x ↦ ∑ i, γ i (frameDeriv e i w x)) 2 (frameVolume e) +
        eLpNorm w 2 (frameVolume e)) := by
    refine (ENNReal.toReal_le_toReal (h1 i).2.ne (by finiteness [h2.2, h0.2])).1 ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_add h2.2.ne h0.2.ne, ENNReal.coe_toReal]
    set a := (eLpNorm (fun x ↦ ∑ i, γ i (frameDeriv e i w x)) 2 (frameVolume e)).toReal
    set b := (eLpNorm w 2 (frameVolume e)).toReal
    have ha : 0 ≤ a := ENNReal.toReal_nonneg
    have hb : 0 ≤ b := ENNReal.toReal_nonneg
    have hc : (c : ℝ) = 2 + √G := rfl
    rw [hc]
    refine (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg (by positivity) two_ne_zero).1 ?_
    refine (Finset.single_le_sum (f := fun i ↦ (eLpNorm (frameDeriv e i w) 2
      (frameVolume e)).toReal ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (h.trans ?_)
    have h4 (r : ℝ) (hr : 0 ≤ r) : 2 * a ^ 2 + r ^ 2 * b ^ 2 ≤ ((2 + r) * (a + b)) ^ 2 :=
      sub_nonneg.1 (by ring_nf; positivity)
    exact (congrArg (2 * a ^ 2 + · * b ^ 2) (Real.sq_sqrt hG0)).symm.trans_le
      (h4 _ (Real.sqrt_nonneg G))
  simp only [sobolevSize_succ, sobolevSize_zero, Measure.restrict_univ]
  push_cast
  rw [add_mul, one_mul, Finset.sum_mul]
  exact add_le_add le_add_self (Finset.sum_le_sum fun i _ ↦ h3 i)

/-- The functions of `S` are small in `L⁴` near each point of `K`, all at once. -/
def IsEquiSmall (e : ι → (x : M) → TangentSpace I x) (K : Set M) (S : Set (M → V')) : Prop :=
  ∀ x ∈ K, ∀ ε : ℝ≥0, 0 < ε → ∃ U ∈ 𝓝 x, ∀ f ∈ S, eLpNorm f 4 ((frameVolume e).restrict U) ≤ ε

/-- Half of the left side is absorbed. -/
private theorem le_two_mul_of_le_add_half {X Y : ℝ≥0∞} (hX : X ≠ ⊤) (h : X ≤ Y + X / 2) :
    X ≤ 2 * Y := by
  have h1 := (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hX two_ne_zero)).1
    ((ENNReal.add_halves X).trans_le h)
  rw [mul_comm]
  exact (ENNReal.div_le_iff two_ne_zero ENNReal.ofNat_ne_top).1 h1

/-- The estimate near a point. -/
private theorem exists_cutoff_le (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ)
    (hγ : IsDiracSymbol γ) {Z : M → V →L[ℝ] W} (hZ : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ Z)
    (B : V' →L[ℝ] V →L[ℝ] W) (hK : IsCompact K) {S : Set (M → V')}
    (hS : ∀ f ∈ S, ContMDiff I 𝓘(ℝ, V') ∞ f) (hsmall : IsEquiSmall e K S) {x : M}
    (hx : x ∈ interior K) : ∃ (χ : M → ℝ) (C : ℝ≥0), ContMDiff I 𝓘(ℝ) ∞ χ ∧ χ =ᶠ[𝓝 x] 1 ∧
      ∀ f ∈ S, ∀ v, ContMDiff I 𝓘(ℝ, V) ∞ v → sobolevSize e univ 1 (fun y ↦ χ y • v y) ≤
        C * (sobolevSize e K 0 v + sobolevSize e K 0 fun y ↦
          ∑ i, γ i (frameDeriv e i v y) + Z y (v y) + B (f y) (v y)) := by
  have hei (i : ι) := contMDiff_totalSpace_of_isLocalFrameOn he i
  obtain ⟨A, hA⟩ := exists_sobolevSize_one_le he hγ hK
  obtain ⟨T, hT⟩ := PropertyP.exists_isSobolevPiece_of_isCompact hE he hK
  set ε : ℝ≥0 := (2 * (A * ‖B‖.toNNReal * (T + 1) + 1))⁻¹
  obtain ⟨U, hU, hfU⟩ := hsmall x (interior_subset hx) ε (by positivity)
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    (Filter.inter_mem hU (mem_interior_iff_mem_nhds.1 hx))
  have hχU := hχ.trans inter_subset_left
  have hχK := hχ.trans inter_subset_right
  have hχs : ContMDiff I 𝓘(ℝ) ∞ χ := χ.contMDiff
  set R : M → V →L[ℝ] W := fun y ↦ (∑ i, frameDeriv e i χ y • γ i) - χ y • Z y
  have hR : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ R :=
    (contMDiff_finsetSum fun i _ ↦ (contMDiff_frameDeriv (hei i) hχs).smul contMDiff_const).sub
      (hχs.smul hZ)
  obtain ⟨C₁, hC₁⟩ := exists_sobolevSize_smul_le he hK hχs hχK 0 W
  obtain ⟨C₂, hC₂⟩ := exists_sobolevSize_apply_le he hK hR 0
  obtain ⟨C₃, hC₃⟩ := exists_sobolevSize_smul_le he hK hχs hχK 0 V
  refine ⟨χ, 2 * A * (C₁ + C₂ + C₃), hχs, χ.eventuallyEq_one, fun f hf v hv ↦ ?_⟩
  set s : M → W := fun y ↦ ∑ i, γ i (frameDeriv e i v y) + Z y (v y) + B (f y) (v y)
  have hs : ContMDiff I 𝓘(ℝ, W) ∞ s :=
    ((contMDiff_finsetSum fun i _ ↦ (γ i).contMDiff.comp (contMDiff_frameDeriv (hei i) hv)).add
      (contMDiff_bilin (.id ℝ (V →L[ℝ] W)) hZ hv)).add (contMDiff_bilin B (hS f hf) hv)
  set w : M → V := fun y ↦ χ y • v y
  have hw : ContMDiff I 𝓘(ℝ, V) ∞ w := hχs.smul hv
  have hwχ : tsupport w ⊆ tsupport χ := closure_mono (Function.support_smul_subset_left χ v)
  have hwc : HasCompactSupport w := χ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport w) hwχ
  have hdw (y : M) : ∑ i, γ i (frameDeriv e i w y) =
      χ y • s y + R y (v y) - B (f y) (w y) := by
    have h1 (i : ι) : frameDeriv e i w y = χ y • frameDeriv e i v y + frameDeriv e i χ y • v y :=
      frameDeriv_fun_smul e i (hχs.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))
    simp only [h1, map_add, map_smul, Finset.sum_add_distrib, s, R, w, smul_add, Finset.smul_sum,
      _root_.sub_apply, _root_.sum_apply, _root_.smul_apply]
    abel
  -- the coefficient is absorbed
  have hB : eLpNorm (fun y ↦ B (f y) (w y)) 2 (frameVolume e) ≤
      ‖B‖.toNNReal * ε * ((T + 1) * sobolevSize e univ 1 w) := by
    rw [← eLpNorm_restrict_eq_of_support_subset (s := U) fun y hy ↦
      hχU (hwχ (subset_closure fun h ↦ hy (by simp [h])))]
    refine (SobolevEmbedding.eLpNorm_bilin_coeff_le (B := fun _ ↦ B) (fun _ ↦ le_rfl)
      (hS f hf).continuous.aestronglyMeasurable hw.continuous.aestronglyMeasurable).trans ?_
    gcongr
    · exact hfU f hf
    · refine (eLpNorm_restrict_le _ _ _ _).trans
        ((hT.eLpNorm_four_le_jetNorm he hw hwc (hwχ.trans hχK)).trans_eq ?_)
      simp [PropertyP.jetNorm, sobolevSize_succ, sobolevSize_zero]
  have hRv : eLpNorm (fun y ↦ R y (v y)) 2 (frameVolume e) ≤ C₂ * sobolevSize e K 0 v := by
    refine le_trans (le_of_eq ?_) (hC₂ v hv)
    rw [← sobolevSize_univ_of_tsupport_subset, sobolevSize_zero, Measure.restrict_univ]
    refine (closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport χ)).trans hχK
    by_contra h
    exact hy (by simp [R, image_eq_zero_of_notMem_tsupport h,
      fun i ↦ frameDeriv_eq_zero_of_notMem_tsupport e i h])
  have hχsm : eLpNorm (fun y ↦ χ y • s y) 2 (frameVolume e) ≤ C₁ * sobolevSize e K 0 s := by
    simpa [sobolevSize_succ, sobolevSize_zero] using hC₁ s hs
  have hwm : eLpNorm w 2 (frameVolume e) ≤ C₃ * sobolevSize e K 0 v := by
    simpa [sobolevSize_succ, sobolevSize_zero] using hC₃ v hv
  have hX : sobolevSize e univ 1 w ≠ ⊤ :=
    ((sobolevSize_univ_of_tsupport_subset (hwχ.trans hχK) 1).trans_lt
      (sobolevSize_lt_top he hK hw)).ne
  have hε : A * (‖B‖.toNNReal * ε * (T + 1)) ≤ 2⁻¹ := by
    have h1 (q : ℝ≥0) : q * (2 * (q + 1))⁻¹ ≤ 2⁻¹ := by
      rw [mul_inv, mul_left_comm, ← div_eq_mul_inv]
      exact mul_le_of_le_one_right' (div_le_one_of_le₀ le_self_add (by positivity))
    exact (h1 (A * ‖B‖.toNNReal * (T + 1))).trans_eq' (by ring)
  refine (le_two_mul_of_le_add_half hX ?_).trans_eq (by push_cast; rw [mul_assoc, mul_assoc])
  have h1 := hA w hw (hwχ.trans hχK)
  simp only [hdw] at h1
  have h2 := hχs.continuous.smul hs.continuous
  have h3 := (contMDiff_bilin (.id ℝ (V →L[ℝ] W)) hR hv).continuous
  have h4 := (contMDiff_bilin B (hS f hf) hw).continuous
  refine h1.trans ?_
  calc _ ≤ A * ((C₁ * sobolevSize e K 0 s + C₂ * sobolevSize e K 0 v +
        ‖B‖.toNNReal * ε * ((T + 1) * sobolevSize e univ 1 w)) + C₃ * sobolevSize e K 0 v) := by
        gcongr
        refine (eLpNorm_sub_le (h2.add h3).aestronglyMeasurable h4.aestronglyMeasurable
          one_le_two).trans (add_le_add ((eLpNorm_add_le h2.aestronglyMeasurable
            h3.aestronglyMeasurable one_le_two).trans (add_le_add hχsm hRv)) hB)
    _ = A * (C₁ * sobolevSize e K 0 s + C₂ * sobolevSize e K 0 v + C₃ * sobolevSize e K 0 v) +
        (A * (‖B‖.toNNReal * ε * (T + 1)) : ℝ≥0) * sobolevSize e univ 1 w := by
        push_cast
        ring
    _ ≤ _ := by
        refine add_le_add (mul_le_mul_right ?_ _) ?_
        · calc _ ≤ C₁ * (sobolevSize e K 0 v + sobolevSize e K 0 s) +
                C₂ * (sobolevSize e K 0 v + sobolevSize e K 0 s) +
                C₃ * (sobolevSize e K 0 v + sobolevSize e K 0 s) := by
                gcongr
                exacts [le_add_self, le_self_add, le_self_add]
            _ = _ := by ring
        · rw [div_eq_mul_inv, mul_comm]
          gcongr
          simpa using ENNReal.coe_le_coe.2 hε

/-- The linear equation of order one. -/
private theorem exists_sobolevSize_one_le_of_isEquiSmall (hE : finrank ℝ E = 4)
    (he : IsLocalFrameOn I E ∞ e univ) (hγ : IsDiracSymbol γ) {Z : M → V →L[ℝ] W}
    (hZ : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ Z) (B : V' →L[ℝ] V →L[ℝ] W) (hK : IsCompact K)
    (hK' : IsCompact K') (h : K ⊆ interior K') {S : Set (M → V')}
    (hS : ∀ f ∈ S, ContMDiff I 𝓘(ℝ, V') ∞ f) (hsmall : IsEquiSmall e K' S) :
    ∃ C : ℝ≥0, ∀ f ∈ S, ∀ v, ContMDiff I 𝓘(ℝ, V) ∞ v →
      sobolevSize e K 1 v ≤ C * (sobolevSize e K' 0 v +
        sobolevSize e K' 0 fun x ↦ ∑ i, γ i (frameDeriv e i v x) + Z x (v x) + B (f x) (v x)) := by
  choose! χ C hχ hχ1 hC using fun x (hx : x ∈ K) ↦
    exists_cutoff_le hE he hγ hZ B hK' hS hsmall (h hx)
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun x ↦ {y | χ x =ᶠ[𝓝 y] 1})
    fun x hx ↦ (hχ1 x hx).eventuallyEq_nhds
  refine ⟨∑ x ∈ t, C x, fun f hf v hv ↦ ?_⟩
  rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  refine (sobolevSize_le_sum he hK.measurableSet t (w := fun x y ↦ χ x y • v y)
    (fun x hx ↦ (hχ x (htK x hx)).smul hv) (fun y hy ↦ ?_) 1).trans
      (Finset.sum_le_sum fun x hx ↦ hC x (htK x hx) f hf v hv)
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht hy)
  exact ⟨x, hx, hxy.mono fun z hz ↦ by simp [hz]⟩

omit [FiniteDimensional ℝ V] [SigmaCompactSpace M] [DecidableEq ι] in
/-- The commutator of an operator of Dirac type with a derivative is of order one. -/
private theorem exists_sobolevSize_commutator_le (he : IsLocalFrameOn I E ∞ e univ)
    (γ : ι → V →L[ℝ] W) {Z : M → V →L[ℝ] W} (hZ : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ Z)
    (hK : IsCompact K) (i : ι) (k : ℕ) : ∃ C : ℝ≥0, ∀ v, ContMDiff I 𝓘(ℝ, V) ∞ v →
      ∃ r : M → W, ContMDiff I 𝓘(ℝ, W) ∞ r ∧ sobolevSize e K k r ≤ C * sobolevSize e K (k + 1) v ∧
        ∀ x, ∑ j, γ j (frameDeriv e j (frameDeriv e i v) x) + Z x (frameDeriv e i v x) =
          r x + frameDeriv e i (fun y ↦ ∑ j, γ j (frameDeriv e j v y) + Z y (v y)) x := by
  have hei (i : ι) := contMDiff_totalSpace_of_isLocalFrameOn he i
  set A : ι → M → V →L[ℝ] W := fun l x ↦ ∑ j, -structureFunction he i j l x • γ j
  have hA (l : ι) : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ (A l) :=
    contMDiff_finsetSum fun j _ ↦ (contMDiff_structureFunction he i j l).neg.smul contMDiff_const
  have hY := (contMDiff_frameDeriv (hei i) hZ).neg
  choose C hC using fun l ↦ exists_sobolevSize_apply_le he hK (hA l) k
  obtain ⟨D, hD⟩ := exists_sobolevSize_apply_le he hK hY k
  refine ⟨∑ l, C l + D, fun v hv ↦ ?_⟩
  have hv' (l : ι) := contMDiff_frameDeriv (hei l) hv
  have h1 (l : ι) := contMDiff_bilin (.id ℝ (V →L[ℝ] W)) (hA l) (hv' l)
  have h2 := contMDiff_bilin (.id ℝ (V →L[ℝ] W)) hY hv
  refine ⟨fun x ↦ ∑ l, A l x (frameDeriv e l v x) + (-frameDeriv e i Z x) (v x),
    (contMDiff_finsetSum fun l _ ↦ h1 l).add h2, ?_, fun x ↦ ?_⟩
  · refine (sobolevSize_add_le he (contMDiff_finsetSum fun l _ ↦ h1 l) h2).trans ?_
    push_cast
    rw [add_mul, Finset.sum_mul]
    refine add_le_add ((sobolevSize_sum_le he _ h1).trans (Finset.sum_le_sum fun l _ ↦ ?_)) ?_
    · exact (hC l _ (hv' l)).trans (mul_le_mul_right (sobolevSize_frameDeriv_le l) _)
    · exact (hD v hv).trans (mul_le_mul_right sobolevSize_le_succ _)
  · have h3 : frameDeriv e i (fun y ↦ ∑ j, γ j (frameDeriv e j v y) + Z y (v y)) x =
        ∑ j, γ j (frameDeriv e i (frameDeriv e j v) x) +
          (frameDeriv e i Z x (v x) + Z x (frameDeriv e i v x)) := by
      have h5 (j : ι) : ContMDiff I 𝓘(ℝ, W) ∞ fun y ↦ γ j (frameDeriv e j v y) :=
        (γ j).contMDiff.comp (hv' j)
      have h6 : ContMDiff I 𝓘(ℝ, W) ∞ fun y ↦ Z y (v y) := contMDiff_bilin (.id ℝ (V →L[ℝ] W)) hZ hv
      rw [frameDeriv_fun_add e i ((contMDiff_finsetSum fun j _ ↦ h5 j).mdifferentiableAt (by simp))
        (h6.mdifferentiableAt (by simp)),
        frameDeriv_finsetSum e i _ fun j _ ↦ (h5 j).mdifferentiableAt (by simp)]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦
        frameDeriv_clm_apply e i (γ j) ((hv' j).mdifferentiableAt (by simp))) ?_
      exact frameDeriv_fun_bilin e i (.id ℝ (V →L[ℝ] W)) (hZ.mdifferentiableAt (by simp))
        (hv.mdifferentiableAt (by simp))
    have h4 (j : ι) : frameDeriv e j (frameDeriv e i v) x = frameDeriv e i (frameDeriv e j v) x -
        ∑ l, structureFunction he i j l x • frameDeriv e l v x := by
      rw [← frameDeriv_frameDeriv_sub he i j hv x, sub_sub_cancel]
    have h5 : ∑ l, A l x (frameDeriv e l v x) =
        -∑ j, ∑ l, structureFunction he i j l x • γ j (frameDeriv e l v x) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [A, _root_.sum_apply]
    simp only [h3, h4, h5, map_sub, map_sum, map_smul, Finset.sum_sub_distrib, _root_.neg_apply]
    abel

/-- **The linear equation gains one derivative**, with one constant for all coefficients of a set
which is bounded and small in `L⁴` near each point. -/
theorem exists_sobolevSize_succ_le (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ)
    (hγ : IsDiracSymbol γ) {Z : M → V →L[ℝ] W} (hZ : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ Z)
    (B : V' →L[ℝ] V →L[ℝ] W) (hK : IsCompact K) (hK' : IsCompact K') (h : K ⊆ interior K')
    {S : Set (M → V')} (hS : ∀ f ∈ S, ContMDiff I 𝓘(ℝ, V') ∞ f) (hsmall : IsEquiSmall e K' S)
    (k : ℕ) {D : ℝ≥0} (hD : ∀ f ∈ S, sobolevSize e K' (k + 1) f ≤ D) :
    ∃ C : ℝ≥0, ∀ f ∈ S, ∀ v, ContMDiff I 𝓘(ℝ, V) ∞ v →
      sobolevSize e K (k + 1) v ≤ C * (sobolevSize e K' k v +
        sobolevSize e K' k fun x ↦ ∑ i, γ i (frameDeriv e i v x) + Z x (v x) + B (f x) (v x)) := by
  induction k generalizing K K' with
  | zero => exact exists_sobolevSize_one_le_of_isEquiSmall hE he hγ hZ B hK hK' h hS hsmall
  | succ k ih =>
    have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
    obtain ⟨L, hL, hKL, hLK⟩ := exists_compact_between hK isOpen_interior h
    have hLK' := hLK.trans interior_subset
    have hei (i : ι) := contMDiff_totalSpace_of_isLocalFrameOn he i
    obtain ⟨C₀, hC₀⟩ := ih hK hL hKL (fun x hx ↦ hsmall x (hLK' hx))
      fun f hf ↦ (sobolevSize_mono hLK').trans (sobolevSize_le_succ.trans (hD f hf))
    choose C₁ hC₁ using fun i ↦ exists_sobolevSize_commutator_le he γ hZ hL i k
    obtain ⟨C₂, hC₂⟩ := exists_sobolevSize_bilin_le hE he (-B) hL hK' hLK k
    refine ⟨1 + ∑ i, C₀ * (2 + C₁ i + C₂ * D), fun f hf v hv ↦ ?_⟩
    have hv' (i : ι) := contMDiff_frameDeriv (hei i) hv
    have hf' (i : ι) := contMDiff_frameDeriv (hei i) (hS f hf)
    have hP : ContMDiff I 𝓘(ℝ, W) ∞ fun x ↦ ∑ i, γ i (frameDeriv e i v x) + Z x (v x) :=
      (contMDiff_finsetSum fun i _ ↦ (γ i).contMDiff.comp (hv' i)).add
        (contMDiff_bilin (.id ℝ (V →L[ℝ] W)) hZ hv)
    have hB := contMDiff_bilin B (hS f hf) hv
    set s : M → W := fun x ↦ ∑ i, γ i (frameDeriv e i v x) + Z x (v x) + B (f x) (v x)
    have hs : ContMDiff I 𝓘(ℝ, W) ∞ s := hP.add hB
    have h1 (i : ι) : sobolevSize e K (k + 1) (frameDeriv e i v) ≤
        (C₀ * (2 + C₁ i + C₂ * D) : ℝ≥0) *
          (sobolevSize e K' (k + 1) v + sobolevSize e K' (k + 1) s) := by
      obtain ⟨r, hr, hrn, hre⟩ := hC₁ i v hv
      have h2 : (fun x ↦ ∑ j, γ j (frameDeriv e j (frameDeriv e i v) x) +
          Z x (frameDeriv e i v x) + B (f x) (frameDeriv e i v x)) =
            fun x ↦ r x + frameDeriv e i s x + (-B) (frameDeriv e i f x) (v x) := funext fun x ↦ by
        rw [hre x, frameDeriv_fun_add e i (hP.mdifferentiableAt (by simp))
          (hB.mdifferentiableAt (by simp)), frameDeriv_fun_bilin e i B
            ((hS f hf).mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))]
        simp only [_root_.neg_apply]
        abel
      refine (hC₀ f hf _ (hv' i)).trans ?_
      rw [h2]
      have hr' := contMDiff_frameDeriv (hei i) hs
      set a := sobolevSize e K' (k + 1) v
      set b := sobolevSize e K' (k + 1) s
      have h3 : sobolevSize e L (k + 1) v ≤ a := sobolevSize_mono hLK'
      calc _ ≤ C₀ * (a + (C₁ i * a + b + C₂ * D * a)) := by
            gcongr
            · exact (sobolevSize_frameDeriv_le i).trans h3
            · refine (sobolevSize_add_le he (hr.add hr') (contMDiff_bilin (-B) (hf' i) hv)).trans
                (add_le_add ((sobolevSize_add_le he hr hr').trans (add_le_add ?_ ?_)) ?_)
              · exact hrn.trans (mul_le_mul_right h3 _)
              · exact (sobolevSize_frameDeriv_le i).trans (sobolevSize_mono hLK')
              · refine (hC₂ _ _ (hf' i) hv).trans ?_
                gcongr
                exact (sobolevSize_frameDeriv_le i).trans (hD f hf)
        _ ≤ C₀ * ((a + b) + (C₁ i * (a + b) + (a + b) + C₂ * D * (a + b))) := by
            gcongr <;> first | exact le_self_add | exact le_add_self
        _ = _ := by
            push_cast
            ring
    rw [sobolevSize_succ]
    push_cast
    rw [add_mul, one_mul, Finset.sum_mul]
    refine add_le_add ((sobolevSize_mono (h.trans interior_subset)).trans le_self_add)
      (Finset.sum_le_sum fun i _ ↦ (h1 i).trans_eq (by push_cast; rfl))

omit [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M] [DecidableEq ι]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] in
/-- Continuous coefficients preserve families which are small in `L⁴` near each point. -/
theorem IsEquiSmall.apply {S : Set (M → V)} (h : IsEquiSmall e K S) {A : M → V →L[ℝ] V'}
    (hA : Continuous A) : IsEquiSmall e K ((fun f x ↦ A x (f x)) '' S) := fun x hx ε hε ↦ by
  obtain ⟨U, hU, hf⟩ := h x hx (ε / (‖A x‖₊ + 1)) (by positivity)
  have hN : ∀ᶠ y in 𝓝 x, ‖A y‖₊ < ‖A x‖₊ + 1 :=
    hA.nnnorm.continuousAt.eventually_lt_const (lt_add_one _)
  obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1 (inter_mem hU hN)
  refine ⟨O, hOo.mem_nhds hxO, ?_⟩
  rintro _ ⟨f, hfS, rfl⟩
  calc _ ≤ (‖A x‖₊ + 1 : ℝ≥0) * eLpNorm f 4 ((frameVolume e).restrict O) :=
        eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul ((ae_restrict_iff' hOo.measurableSet).2
          (ae_of_all _ fun y hy ↦ ((A y).le_opNNNorm _).trans
            (mul_le_mul_left (hO hy).2.le _))) 4
    _ ≤ (‖A x‖₊ + 1 : ℝ≥0) * (ε / (‖A x‖₊ + 1) : ℝ≥0) := by
        gcongr
        exact (eLpNorm_mono_measure f (Measure.restrict_mono (hO.trans inter_subset_left)
          le_rfl)).trans (hf f hfS)
    _ = ε := by rw [← ENNReal.coe_mul, mul_div_cancel₀ _ (by positivity)]

omit [DecidableEq ι] in
set_option maxSynthPendingDepth 3 in
/-- A smooth field of quadratic maps loses one order. -/
private theorem exists_sobolevSize_quadratic_le (hE : finrank ℝ E = 4)
    (he : IsLocalFrameOn I E ∞ e univ) {Q : M → V →L[ℝ] V →L[ℝ] W}
    (hQ : ContMDiff I 𝓘(ℝ, V →L[ℝ] V →L[ℝ] W) ∞ Q) (hK : IsCompact K) (hK' : IsCompact K')
    (h : K ⊆ interior K') (k : ℕ) : ∃ C : ℝ≥0, ∀ f, ContMDiff I 𝓘(ℝ, V) ∞ f →
      ContMDiff I 𝓘(ℝ, W) ∞ (fun x ↦ Q x (f x) (f x)) ∧
      sobolevSize e K k (fun x ↦ Q x (f x) (f x)) ≤
        C * sobolevSize e K' (k + 1) f * sobolevSize e K' (k + 1) f := by
  obtain ⟨c, hc⟩ := exists_sobolevSize_apply_le he hK' hQ (k + 1)
  obtain ⟨C, hC⟩ := exists_sobolevSize_bilin_le hE he (.id ℝ (V →L[ℝ] W)) hK hK' h k
  refine ⟨C * c, fun f hf ↦ ?_⟩
  have h1 : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ fun x ↦ Q x (f x) :=
    contMDiff_bilin (.id ℝ (V →L[ℝ] V →L[ℝ] W)) hQ hf
  refine ⟨contMDiff_bilin (.id ℝ (V →L[ℝ] W)) h1 hf, (hC _ f h1 hf).trans ?_⟩
  push_cast
  rw [mul_assoc (C : ℝ≥0∞) c]
  gcongr
  exact hc f hf

set_option maxSynthPendingDepth 3 in
/-- **The quadratic equation gains one derivative**, with one bound for all functions of a set which
is bounded and small in `L⁴` near each point. -/
theorem exists_sobolevSize_succ_le_of_quadratic (hE : finrank ℝ E = 4)
    (he : IsLocalFrameOn I E ∞ e univ) (hγ : IsDiracSymbol γ) {Z : M → V →L[ℝ] W}
    (hZ : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ Z) {q : M → V →L[ℝ] V →L[ℝ] W}
    (hq : ContMDiff I 𝓘(ℝ, V →L[ℝ] V →L[ℝ] W) ∞ q) (hK : IsCompact K)
    (hK' : IsCompact K') (h : K ⊆ interior K') {S : Set (M → V)}
    (hS : ∀ f ∈ S, ContMDiff I 𝓘(ℝ, V) ∞ f) (hsmall : IsEquiSmall e K' S) (k : ℕ) {D : ℝ≥0}
    (hD : ∀ f ∈ S, sobolevSize e K' (k + 1) f ≤ D ∧ sobolevSize e K' (k + 1)
      (fun x ↦ ∑ i, γ i (frameDeriv e i f x) + Z x (f x) + q x (f x) (f x)) ≤ D) :
    ∃ C : ℝ≥0, ∀ f ∈ S, sobolevSize e K (k + 2) f ≤ C := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have hei (i : ι) := contMDiff_totalSpace_of_isLocalFrameOn he i
  obtain ⟨L, hL, hKL, hLK⟩ := exists_compact_between hK isOpen_interior h
  have hLK' := hLK.trans interior_subset
  -- the coefficients of the linear equation for the derivatives
  set A : M → V →L[ℝ] V →L[ℝ] W := fun x ↦ q x + (q x).flip
  have hfl := ((ContinuousLinearMap.flipₗᵢ ℝ V V W).toContinuousLinearEquiv.contDiff
    (n := ∞)).contMDiff
  have hA : ContMDiff I 𝓘(ℝ, V →L[ℝ] V →L[ℝ] W) ∞ A := hq.add (hfl.comp hq)
  obtain ⟨a, ha⟩ := exists_sobolevSize_apply_le he hL hA (k + 1)
  obtain ⟨C₀, hC₀⟩ := exists_sobolevSize_succ_le hE he hγ hZ (.id ℝ (V →L[ℝ] W)) hK hL hKL
    (S := (fun f x ↦ A x (f x)) '' S) (by
      rintro _ ⟨f, hf, rfl⟩
      exact contMDiff_bilin (.id ℝ (V →L[ℝ] V →L[ℝ] W)) hA (hS f hf))
    (fun x hx ↦ hsmall.apply hA.continuous x (hLK' hx)) k (D := a * D) (by
      rintro _ ⟨f, hf, rfl⟩
      refine (ha f (hS f hf)).trans ?_
      push_cast
      exact mul_le_mul' le_rfl ((sobolevSize_mono hLK').trans (hD f hf).1))
  choose C₁ hC₁ using fun i ↦ exists_sobolevSize_commutator_le he γ hZ hL i k
  -- the derivatives of the quadratic form
  choose C₂ hC₂ using fun i ↦ exists_sobolevSize_quadratic_le hE he
    (contMDiff_frameDeriv (hei i) hq).neg hL hK' hLK k
  obtain ⟨_, hC₃⟩ := exists_sobolevSize_quadratic_le hE he hq hL hK' hLK 0
  refine ⟨D + ∑ i, C₀ * (D + (C₁ i * D + D + C₂ i * D * D)), fun f hf ↦ ?_⟩
  have hf' (i : ι) := contMDiff_frameDeriv (hei i) (hS f hf)
  have hP : ContMDiff I 𝓘(ℝ, W) ∞ fun x ↦ ∑ i, γ i (frameDeriv e i f x) + Z x (f x) :=
    (contMDiff_finsetSum fun i _ ↦ (γ i).contMDiff.comp (hf' i)).add
      (contMDiff_bilin (.id ℝ (V →L[ℝ] W)) hZ (hS f hf))
  have hqf : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ fun x ↦ q x (f x) :=
    contMDiff_bilin (.id ℝ (V →L[ℝ] V →L[ℝ] W)) hq (hS f hf)
  have hqff := (hC₃ f (hS f hf)).1
  set s : M → W := fun x ↦ ∑ i, γ i (frameDeriv e i f x) + Z x (f x) + q x (f x) (f x)
  have hs : ContMDiff I 𝓘(ℝ, W) ∞ s := hP.add hqff
  rw [sobolevSize_succ]
  push_cast
  refine add_le_add ((sobolevSize_mono (h.trans interior_subset)).trans (hD f hf).1)
    (Finset.sum_le_sum fun i _ ↦ ?_)
  obtain ⟨r, hr, hrn, hre⟩ := hC₁ i f (hS f hf)
  obtain ⟨hu, hun⟩ := hC₂ i f (hS f hf)
  set u : M → W := fun x ↦ (-frameDeriv e i q x) (f x) (f x)
  have hs' := contMDiff_frameDeriv (hei i) hs
  have h2 : (fun x ↦ ∑ j, γ j (frameDeriv e j (frameDeriv e i f) x) +
      Z x (frameDeriv e i f x) + (.id ℝ (V →L[ℝ] W) : (V →L[ℝ] W) →L[ℝ] V →L[ℝ] W) (A x (f x))
        (frameDeriv e i f x)) = fun x ↦ r x + frameDeriv e i s x + u x := funext fun x ↦ by
    have h3 : frameDeriv e i (fun y ↦ q y (f y)) x =
        frameDeriv e i q x (f x) + q x (frameDeriv e i f x) :=
      frameDeriv_fun_bilin e i (.id ℝ (V →L[ℝ] V →L[ℝ] W)) (hq.mdifferentiableAt (by simp))
        ((hS f hf).mdifferentiableAt (by simp))
    have h4 : frameDeriv e i (fun y ↦ q y (f y) (f y)) x =
        frameDeriv e i (fun y ↦ q y (f y)) x (f x) + q x (f x) (frameDeriv e i f x) :=
      frameDeriv_fun_bilin e i (.id ℝ (V →L[ℝ] W)) (hqf.mdifferentiableAt (by simp))
        ((hS f hf).mdifferentiableAt (by simp))
    rw [hre x, frameDeriv_fun_add e i (hP.mdifferentiableAt (by simp))
      (hqff.mdifferentiableAt (by simp)), h4, h3]
    simp only [A, u, _root_.add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.id_apply, _root_.neg_apply]
    abel
  refine (hC₀ _ ⟨f, hf, rfl⟩ _ (hf' i)).trans ?_
  rw [h2]
  gcongr
  · exact (sobolevSize_frameDeriv_le i).trans ((sobolevSize_mono hLK').trans (hD f hf).1)
  · refine (sobolevSize_add_le he (hr.add hs') hu).trans (add_le_add
      ((sobolevSize_add_le he hr hs').trans (add_le_add ?_ ?_)) (hun.trans ?_))
    · exact hrn.trans (mul_le_mul_right ((sobolevSize_mono hLK').trans (hD f hf).1) _)
    · exact (sobolevSize_frameDeriv_le i).trans ((sobolevSize_mono hLK').trans (hD f hf).2)
    · gcongr <;> exact (hD f hf).1

end FurtherProofs.MonopoleKnot
