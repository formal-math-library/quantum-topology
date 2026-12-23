/-
Limits of smooth functions on framed manifolds, with all derivatives.
-/
import Canon.Lemmas.InstantonFloer.Closed.HolonomyFrameBounds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SupBound

/-!
# Limits with all derivatives

If all derivatives along the frame of a sequence of smooth functions are Cauchy sequences in square
mean on compact sets, the functions converge to a smooth function, uniformly on compact sets with
all derivatives.

## Main results

* `FurtherProofs.MonopoleKnot.exists_limit_of_uniformCauchySeqOn`: uniform Cauchy sequences.
* `FurtherProofs.MonopoleKnot.exists_limit_of_sobolevSize`: Cauchy sequences in square mean.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Module Filter

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The values of a linear map on the frame, read in a chart, determine it smoothly. -/
theorem exists_ofFrameValues (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) :
    ∃ A : E → (ι → V) →L[ℝ] E →L[ℝ] V, ContDiffOn ℝ ∞ A (extChartAt I x₀).target ∧
      ∀ y ∈ (extChartAt I x₀).target, ∀ L : E →L[ℝ] V,
        A y (fun i ↦ L (chartVectorField (e i) x₀ y)) = L := by
  set b := finBasis ℝ E
  choose c hc hcv using fun j ↦ SobolevEmbedding.exists_coordinates he x₀ (b j)
  refine ⟨fun y ↦ ∑ j, ∑ i, c j i y • ((ContinuousLinearMap.smulRightL ℝ E V
    (b.coord j).toContinuousLinearMap).comp (ContinuousLinearMap.proj i)),
    ContDiffOn.sum fun j _ ↦ ContDiffOn.sum fun i _ ↦ (hc j i).smul contDiffOn_const,
    fun y hy L ↦ ?_⟩
  have h (j : Fin (finrank ℝ E)) : ∑ i, c j i y • L (chartVectorField (e i) x₀ y) = L (b j) := by
    rw [← hcv j y hy, map_sum]
    simp only [map_smul]
  ext v
  conv_rhs => rw [← b.sum_repr v, map_sum]
  simp only [map_smul, ← h, Finset.smul_sum]
  simp [smul_comm (c _ _ y)]

/-- **Limits.**  If all derivatives along the frame are Cauchy sequences, uniformly on compact sets,
the functions converge to a smooth function with all derivatives. -/
theorem exists_limit_of_uniformCauchySeqOn [CompleteSpace V] (he : IsLocalFrameOn I E ∞ e univ)
    {f : ℕ → M → V} (hf : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (f n))
    (h : ∀ K : Set M, IsCompact K → ∀ l : List ι,
      UniformCauchySeqOn (fun n ↦ l.foldr (frameDeriv e) (f n)) atTop K) :
    ∃ g : M → V, ContMDiff I 𝓘(ℝ, V) ∞ g ∧ ∀ K : Set M, IsCompact K → ∀ l : List ι,
      TendstoUniformlyOn (fun n ↦ l.foldr (frameDeriv e) (f n)) (l.foldr (frameDeriv e) g)
        atTop K := by
  have hF (n : ℕ) (l : List ι) : ContMDiff I 𝓘(ℝ, V) ∞ (l.foldr (frameDeriv e) (f n)) :=
    contMDiff_foldr_frameDeriv he (hf n) l
  choose G hG using fun (l : List ι) (x : M) ↦ cauchySeq_tendsto_of_complete
    ((h {x} isCompact_singleton l).cauchySeq (mem_singleton x))
  have hU (K : Set M) (hK : IsCompact K) (l : List ι) :
      TendstoUniformlyOn (fun n ↦ l.foldr (frameDeriv e) (f n)) (G l) atTop K :=
    (h K hK l).tendstoUniformlyOn_of_tendsto fun x _ ↦ hG l x
  -- the derivative of the limits in a chart
  have hd (x₀ : M) (l : List ι) : ContDiffOn ℝ ∞ (G l ∘ (extChartAt I x₀).symm)
      (extChartAt I x₀).target ∧ ∀ i, ∀ y ∈ (extChartAt I x₀).target,
        fderiv ℝ (G l ∘ (extChartAt I x₀).symm) y (chartVectorField (e i) x₀ y) =
          G (i :: l) ((extChartAt I x₀).symm y) := by
    set φ := extChartAt I x₀
    have hT : IsOpen φ.target := isOpen_extChartAt_target_of_boundaryless x₀
    obtain ⟨A, hA, hAL⟩ := exists_ofFrameValues (V := V) he x₀
    have h0 (l : List ι) (n : ℕ) (y : E) (hy : y ∈ φ.target) (i : ι) :
        fderiv ℝ (l.foldr (frameDeriv e) (f n) ∘ φ.symm) y (chartVectorField (e i) x₀ y) =
          (i :: l).foldr (frameDeriv e) (f n) (φ.symm y) :=
      fderiv_comp_extChartAt_symm_chartVectorField (e i) x₀ hy
        ((hF n l).mdifferentiableAt (by simp))
    have h1 (l : List ι) (n : ℕ) (y : E) (hy : y ∈ φ.target) :
        HasFDerivAt (l.foldr (frameDeriv e) (f n) ∘ φ.symm)
          (A y fun i ↦ (i :: l).foldr (frameDeriv e) (f n) (φ.symm y)) y := by
      have hsm : ContDiffOn ℝ ∞ (l.foldr (frameDeriv e) (f n) ∘ φ.symm) φ.target :=
        contMDiffOn_iff_contDiffOn.1 ((hF n l).comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
      have h := ((hsm.contDiffAt (hT.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
      rwa [← hAL y hy (fderiv ℝ _ y), funext (h0 l n y hy)] at h
    have h2 (l : List ι) : TendstoLocallyUniformlyOn
        (fun n y ↦ A y fun i ↦ (i :: l).foldr (frameDeriv e) (f n) (φ.symm y))
        (fun y ↦ A y fun i ↦ G (i :: l) (φ.symm y)) atTop φ.target := by
      refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hT).2 fun K hKT hK ↦ ?_
      obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (hA.continuousOn.mono hKT)
      have hK' : IsCompact (φ.symm '' K) :=
        hK.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hKT)
      refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
      filter_upwards [eventually_all.2 fun i ↦ Metric.tendstoUniformlyOn_iff.1
        (hU _ hK' (i :: l)) (ε / (|R| + 1)) (by positivity)] with n hn y hy
      rw [dist_eq_norm, ← map_sub]
      have hR' : ‖A y‖ ≤ |R| := (hR y hy).trans (le_abs_self R)
      calc _ ≤ |R| * (ε / (|R| + 1)) := (A y).le_of_opNorm_le_of_le hR'
            ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by
              simpa [dist_eq_norm] using (hn i (φ.symm y) (mem_image_of_mem _ hy)).le)
        _ < ε := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith [abs_nonneg R]
    have h3 (l : List ι) (y : E) (hy : y ∈ φ.target) : HasFDerivAt (G l ∘ φ.symm)
        (A y fun i ↦ G (i :: l) (φ.symm y)) y :=
      hasFDerivAt_of_tendstoLocallyUniformlyOn hT (h2 l) (h1 l) (fun z _ ↦ hG l _) hy
    have h4 (m : ℕ) (l : List ι) : ContDiffOn ℝ m (G l ∘ φ.symm) φ.target := by
      induction m generalizing l with
      | zero => exact contDiffOn_zero.2 fun y hy ↦ (h3 l y hy).continuousAt.continuousWithinAt
      | succ m ih =>
        rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hT]
        refine ⟨fun y hy ↦ (h3 l y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
        exact ((hA.of_le (by exact_mod_cast le_top)).clm_apply
          (contDiffOn_pi.2 fun i ↦ ih (i :: l))).congr fun y hy ↦ (h3 l y hy).fderiv
    refine ⟨contDiffOn_infty.2 fun m ↦ h4 m l, fun i y hy ↦ ?_⟩
    rw [(h3 l y hy).fderiv]
    have h5 : Tendsto (fun n ↦ A y fun i ↦ (i :: l).foldr (frameDeriv e) (f n) (φ.symm y)) atTop
        (𝓝 (A y fun i ↦ G (i :: l) (φ.symm y))) := (h2 l).tendsto_at hy
    refine tendsto_nhds_unique ((((ContinuousLinearMap.apply ℝ V
      (chartVectorField (e i) x₀ y)).continuous.tendsto _).comp h5).congr fun n ↦ ?_)
        (hG (i :: l) (φ.symm y))
    rw [← h0 l n y hy i, (h1 l n y hy).fderiv]
    rfl
  have hs (l : List ι) : ContMDiff I 𝓘(ℝ, V) ∞ (G l) := fun x ↦ by
    have h1 := (contMDiffAt_iff_contDiffAt.2 ((hd x l).1.contDiffAt
      ((isOpen_extChartAt_target_of_boundaryless x).mem_nhds (mem_extChartAt_target x)))).comp x
        (contMDiffAt_extChartAt (I := I) (x := x) (n := ∞))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := I) x] with z hz
    rw [Function.comp_apply, Function.comp_apply, (extChartAt I x).left_inv hz]
  have hl (l : List ι) : l.foldr (frameDeriv e) (G []) = G l := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldr_cons, ih]
      funext x
      have h1 := fderiv_comp_extChartAt_symm_chartVectorField (e i) x (mem_extChartAt_target x)
        ((hs l).mdifferentiableAt (by simp))
      rw [(hd x l).2 i _ (mem_extChartAt_target x), extChartAt_to_inv] at h1
      exact h1.symm
  exact ⟨G [], hs [], fun K hK l ↦ (hl l).symm ▸ hU K hK l⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

omit [BoundarylessManifold I M] in
/-- Iterated derivatives cost their order. -/
theorem sobolevSize_foldr_le (K : Set M) (k : ℕ) (l : List ι) (f : M → V) :
    sobolevSize e K k (l.foldr (frameDeriv e) f) ≤ sobolevSize e K (k + l.length) f := by
  induction l generalizing k with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [List.foldr_cons, List.length_cons, add_comm l.length, ← add_assoc]
    exact (sobolevSize_frameDeriv_le i).trans (ih (k + 1))

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [Fintype ι] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Iterated derivatives of differences. -/
theorem foldr_frameDeriv_sub (he : IsLocalFrameOn I E ∞ e univ) {f g : M → V}
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (hg : ContMDiff I 𝓘(ℝ, V) ∞ g) (l : List ι) :
    l.foldr (frameDeriv e) (f - g) = l.foldr (frameDeriv e) f - l.foldr (frameDeriv e) g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, ih]
    exact funext fun x ↦ congrArg (fun L : TangentSpace I x →L[ℝ] V ↦ L (e i x)) (mfderiv_sub
      ((contMDiff_foldr_frameDeriv he hf l).mdifferentiableAt (by simp))
      ((contMDiff_foldr_frameDeriv he hg l).mdifferentiableAt (by simp)))

/-- **Cauchy sequences.**  If all derivatives along the frame are Cauchy sequences in square mean on
compact sets, the functions converge to a smooth function, uniformly on compact sets with all
derivatives. -/
theorem exists_limit_of_sobolevSize [T2Space M] [FiniteDimensional ℝ V]
    (he : IsLocalFrameOn I E ∞ e univ) {f : ℕ → M → V} (hf : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (f n))
    (h : ∀ K : Set M, IsCompact K → ∀ k,
      Tendsto (fun p : ℕ × ℕ ↦ sobolevSize e K k (f p.1 - f p.2)) atTop (𝓝 0)) :
    ∃ g : M → V, ContMDiff I 𝓘(ℝ, V) ∞ g ∧ ∀ K : Set M, IsCompact K → ∀ l : List ι,
      TendstoUniformlyOn (fun n ↦ l.foldr (frameDeriv e) (f n)) (l.foldr (frameDeriv e) g)
        atTop K := by
  have := FiniteDimensional.complete ℝ V
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  refine exists_limit_of_uniformCauchySeqOn he hf fun K hK l ↦ ?_
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  obtain ⟨C, hC⟩ := exists_enorm_le_sobolevSize (V := V) he hK hKL
  refine Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ ?_
  have h1 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) (h L hL (finrank ℝ E + l.length))
    (Or.inr ENNReal.coe_ne_top)
  rw [mul_zero] at h1
  obtain ⟨N, hN⟩ := eventually_atTop_prod_self.1
    (h1.eventually_lt_const (ENNReal.ofReal_pos.2 hε))
  refine ⟨N, fun m hm n hn x hx ↦ ?_⟩
  rw [← edist_lt_ofReal, edist_eq_enorm_sub]
  refine lt_of_le_of_lt ?_ (hN m n hm hn)
  rw [← Pi.sub_apply, ← foldr_frameDeriv_sub he (hf m) (hf n)]
  exact (hC _ (contMDiff_foldr_frameDeriv he ((hf m).sub (hf n)) l) x hx).trans
    (mul_le_mul' le_rfl (sobolevSize_foldr_le L _ l _))

end FurtherProofs.MonopoleKnot
