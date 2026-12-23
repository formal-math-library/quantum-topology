/-
Sup bounds for functions on framed manifolds by their norms with derivatives in square mean.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.ChartDeriv
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SobolevSize
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-!
# Sup bounds

A smooth function of compact support on a vector space is bounded by the integral of its mixed
derivative along a basis.  Hence on a compact subset of the interior of `K` a smooth function on a
framed manifold is bounded by its Sobolev norm over `K` of order the dimension.

## Main results

* `FurtherProofs.MonopoleKnot.enorm_le_lintegral_mixedDeriv`: functions on a vector space.
* `FurtherProofs.MonopoleKnot.exists_enorm_le_sobolevSize`: functions on a framed manifold.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Module Filter Function

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Mixed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Type*}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The mixed derivative of a function along the vectors `b i` with `i` in the list `l`. -/
def mixedDeriv (b : κ → E) (l : List κ) (w : E → V) : E → V :=
  l.foldr (fun i g y ↦ fderiv ℝ g y (b i)) w

variable {b : κ → E} {w : E → V}

/-- The mixed derivatives of a smooth function are smooth. -/
theorem contDiff_mixedDeriv (l : List κ) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (mixedDeriv b l w) := by
  induction l with
  | nil => exact hw
  | cons i l ih => exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The mixed derivatives of a function with compact support have compact support. -/
theorem hasCompactSupport_mixedDeriv (l : List κ) (hw : HasCompactSupport w) :
    HasCompactSupport (mixedDeriv b l w) := by
  induction l with
  | nil => exact hw
  | cons i l ih => exact ih.fderiv_apply ℝ (b i)

/-- A smooth function of compact support on a space of coordinates is bounded by integrals of its
mixed derivatives. -/
theorem enorm_le_lmarginal_mixedDeriv [Fintype κ] [DecidableEq κ] {u : (κ → ℝ) → V}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) {l : List κ} (hl : l.Nodup) (x : κ → ℝ) :
    ‖u x‖ₑ ≤ (∫⋯∫⁻_l.toFinset, fun y ↦ ‖mixedDeriv (fun i ↦ Pi.single i (1 : ℝ)) l u y‖ₑ) x := by
  induction l with
  | nil => simp [mixedDeriv]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    have hg := contDiff_mixedDeriv (b := fun i ↦ Pi.single i (1 : ℝ)) l hu
    refine (ih hl).trans ?_
    rw [List.toFinset_cons, lmarginal_insert' _
      (contDiff_mixedDeriv _ hu).continuous.enorm.measurable (by simpa using hi)]
    refine lmarginal_mono (fun y ↦ ?_) x
    set g := mixedDeriv (fun i ↦ Pi.single i (1 : ℝ)) l u
    calc ‖g y‖ₑ ≤ ∫⁻ t in Iic (y i), ‖deriv (g ∘ update y i) t‖ₑ := by
          refine le_trans (by simp) (HasCompactSupport.enorm_le_lintegral_Ici_deriv
            ((hg.of_le (by simp)).comp (contDiff_update 1 y i)) ?_ _)
          exact (hasCompactSupport_mixedDeriv l hc).comp_isClosedEmbedding
            (isClosedEmbedding_update y i)
      _ ≤ ∫⁻ t, ‖deriv (g ∘ update y i) t‖ₑ := setLIntegral_le_lintegral _ _
      _ = _ := by
          refine lintegral_congr fun t ↦ ?_
          rw [fderiv_comp_deriv _ (hg.differentiable (by simp)).differentiableAt
            (hasDerivAt_update y i t).differentiableAt, deriv_update]
          rfl

/-- Mixed derivatives in other coordinates. -/
theorem mixedDeriv_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : F ≃L[ℝ] E)
    (l : List κ) : mixedDeriv (fun i ↦ L.symm (b i)) l (w ∘ L) = mixedDeriv b l w ∘ L := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext y
    show fderiv ℝ (mixedDeriv (fun i ↦ L.symm (b i)) l (w ∘ L)) y (L.symm (b i)) =
      fderiv ℝ (mixedDeriv b l w) (L y) (b i)
    rw [ih, L.comp_right_fderiv, ContinuousLinearMap.comp_apply]
    exact congrArg _ (L.apply_symm_apply (b i))

/-- **A smooth function of compact support on a vector space** is bounded by the integral of its
mixed derivative along a basis. -/
theorem enorm_le_lintegral_mixedDeriv [Fintype κ] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (b : Basis κ ℝ E) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (x : E) : ‖w x‖ₑ ≤ ∫⁻ y, ‖mixedDeriv b Finset.univ.toList w y‖ₑ ∂b.addHaar := by
  classical
  set L := b.equivFunL.symm
  have h := enorm_le_lmarginal_mixedDeriv (u := w ∘ L) (hw.comp L.contDiff)
    (hc.comp_homeomorph L.toHomeomorph) (Finset.nodup_toList Finset.univ) (L.symm x)
  have hL (i : κ) : L (Pi.single i 1) = b i :=
    (b.equivFun_symm_apply _).trans (by simp [Pi.single_apply])
  have hb : (fun i ↦ Pi.single i (1 : ℝ)) = fun i ↦ L.symm (b i) :=
    funext fun i ↦ (L.symm_apply_eq.2 (hL i).symm).symm
  rw [hb, mixedDeriv_comp, Finset.toList_toFinset, lmarginal_univ, comp_apply,
    L.apply_symm_apply] at h
  refine h.trans_eq ?_
  have hμ : b.addHaar = (volume : Measure (κ → ℝ)).map L := by
    rw [← addHaarMeasure_eq_volume_pi, ← Basis.parallelepiped_basisFun, ← Basis.addHaar_def,
      Basis.map_addHaar]
    congr 1
    exact Basis.eq_of_apply_eq fun i ↦ by simpa using (hL i).symm
  rw [hμ, lintegral_map' _ L.continuous.aemeasurable]
  · rfl
  · exact (contDiff_mixedDeriv _ hw).continuous.enorm.measurable.aemeasurable

/-- Mixed derivatives of sums. -/
theorem mixedDeriv_sum {ι : Type*} (l : List κ) {u : ι → E → V} (s : Finset ι)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) :
    mixedDeriv b l (fun y ↦ ∑ i ∈ s, u i y) = fun y ↦ ∑ i ∈ s, mixedDeriv b l (u i) y := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    funext y
    show fderiv ℝ (mixedDeriv b l _) y (b j) = ∑ i ∈ s, fderiv ℝ (mixedDeriv b l (u i)) y (b j)
    rw [ih, fderiv_fun_sum fun i _ ↦
      (contDiff_mixedDeriv l (hu i)).differentiable (by simp) y, _root_.sum_apply]

end Mixed

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] {S : Set M} {x₀ : M}

open SobolevEmbedding

/-- The reading of a function with compact support in a chart. -/
theorem hasCompactSupport_chartExtend (hS : IsCompact S) (hs : S ⊆ (chartAt H x₀).source)
    {q : M → V} (h0 : ∀ x ∉ S, q x = 0) : HasCompactSupport (chartExtend I x₀ q) :=
  HasCompactSupport.intro (hS.image_of_continuousOn
    ((continuousOn_extChartAt x₀).mono (by rwa [extChartAt_source]))) fun _ ↦
      chartExtend_eq_zero x₀ h0

/-- It vanishes near the points which are not in the image of the chart. -/
theorem chartExtend_eventuallyEq_zero (hS : IsCompact S) (hs : S ⊆ (chartAt H x₀).source)
    {q : M → V} (h0 : ∀ x ∉ S, q x = 0) {y : E} (hy : y ∉ (extChartAt I x₀).target) :
    chartExtend I x₀ q =ᶠ[𝓝 y] 0 := by
  have hS' : IsCompact (extChartAt I x₀ '' S) := hS.image_of_continuousOn
    ((continuousOn_extChartAt x₀).mono (by rwa [extChartAt_source]))
  filter_upwards [hS'.isClosed.isOpen_compl.mem_nhds fun h ↦ hy (by
    obtain ⟨x, hx, rfl⟩ := h
    exact (extChartAt I x₀).map_source (by rw [extChartAt_source]; exact hs hx))] with z hz
  exact chartExtend_eq_zero x₀ h0 hz

variable [NormedSpace ℝ V] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- A smooth function with support in a chart, read there. -/
theorem contDiff_chartExtend (hS : IsCompact S) (hs : S ⊆ (chartAt H x₀).source) {q : M → V}
    (h0 : ∀ x ∉ S, q x = 0) (hq : ContMDiff I 𝓘(ℝ, V) ∞ q) :
    ContDiff ℝ ∞ (chartExtend I x₀ q) := by
  have hT := isOpen_extChartAt_target_of_boundaryless (I := I) x₀
  refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
  by_cases hy : y ∈ (extChartAt I x₀).target
  · have hd : ContDiffOn ℝ ∞ (q ∘ (extChartAt I x₀).symm) (extChartAt I x₀).target :=
      contMDiffOn_iff_contDiffOn.1 (hq.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
    refine (hd.contDiffAt (hT.mem_nhds hy)).congr_of_eventuallyEq ?_
    filter_upwards [hT.mem_nhds hy] with z hz using chartExtend_apply x₀ q hz
  · exact (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
      (chartExtend_eventuallyEq_zero hS hs h0 hy)

/-- A function with support in a chart times a function of the coordinates. -/
theorem contMDiff_mul_chart {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a)
    (hs : tsupport a ⊆ (chartAt H x₀).source) {c : E → ℝ}
    (hc : ContDiffOn ℝ ∞ c (extChartAt I x₀).target) :
    ContMDiff I 𝓘(ℝ) ∞ fun x ↦ c (extChartAt I x₀ x) * a x := fun x ↦ by
  by_cases hx : x ∈ tsupport a
  · have hx' : x ∈ (extChartAt I x₀).source := by rw [extChartAt_source]; exact hs hx
    have h1 : ContMDiffAt I 𝓘(ℝ) ∞ (c ∘ extChartAt I x₀) x :=
      (contMDiffAt_iff_contDiffAt.2 (hc.contDiffAt
        ((isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds
          ((extChartAt I x₀).map_source hx')))).comp x (contMDiffAt_extChartAt' (hs hx))
    exact h1.mul (ha x)
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with z hz
    rw [hz, Pi.zero_apply, mul_zero]

variable [FiniteDimensional ℝ E] [T2Space M] {ι : Type*} [Fintype ι]
  {e : ι → (x : M) → TangentSpace I x}

/-- **The derivative in the chart** of a function which is cut off there. -/
theorem exists_fderiv_chartExtend (he : IsLocalFrameOn I E ∞ e univ) (hS : IsCompact S)
    (hs : S ⊆ (chartAt H x₀).source) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hχS : tsupport χ ⊆ S) (v : E) : ∃ (a : ι → M → ℝ) (a' : M → ℝ),
      (∀ i, ContMDiff I 𝓘(ℝ) ∞ (a i) ∧ tsupport (a i) ⊆ S) ∧
      ContMDiff I 𝓘(ℝ) ∞ a' ∧ tsupport a' ⊆ S ∧
      ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f → ∀ y,
        fderiv ℝ (chartExtend I x₀ fun x ↦ χ x • f x) y v =
          ∑ i, chartExtend I x₀ (fun x ↦ a i x • frameDeriv e i f x) y +
            chartExtend I x₀ (fun x ↦ a' x • f x) y := by
  obtain ⟨c, hc, hcv⟩ := exists_coordinates he x₀ v
  have hd (i : ι) : ContMDiff I 𝓘(ℝ) ∞ (frameDeriv e i χ) :=
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hχ
  have hd0 (i : ι) {x : M} (hx : x ∉ S) : frameDeriv e i χ x = 0 :=
    frameDeriv_eq_zero_of_notMem_tsupport e i fun h ↦ hx (hχS h)
  have hdS (i : ι) : tsupport (frameDeriv e i χ) ⊆ S :=
    closure_minimal (fun x hx ↦ by_contra fun hx' ↦ hx (hd0 i hx')) hS.isClosed
  refine ⟨fun i x ↦ c i (extChartAt I x₀ x) * χ x,
    fun x ↦ ∑ i, c i (extChartAt I x₀ x) * frameDeriv e i χ x, fun i ↦
      ⟨contMDiff_mul_chart hχ (hχS.trans hs) (hc i), (tsupport_mul_subset_right).trans hχS⟩,
    contMDiff_finsetSum fun i _ ↦ contMDiff_mul_chart (hd i) ((hdS i).trans hs) (hc i), ?_,
    fun f hf y ↦ ?_⟩
  · refine closure_minimal (fun x hx ↦ by_contra fun hx' ↦ hx ?_) hS.isClosed
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hd0 i hx', mul_zero]
  · have h0 {x : M} (hx : x ∉ S) : χ x • f x = 0 := by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχS h), zero_smul]
    by_cases hy : y ∈ (extChartAt I x₀).target
    · have hev : chartExtend I x₀ (fun x ↦ χ x • f x) =ᶠ[𝓝 y]
          (fun x ↦ χ x • f x) ∘ (extChartAt I x₀).symm := by
        filter_upwards [(isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds hy] with z hz
          using chartExtend_apply x₀ _ hz
      have hq (i : ι) : fderiv ℝ ((fun x ↦ χ x • f x) ∘ (extChartAt I x₀).symm) y
          (chartVectorField (e i) x₀ y) = _ :=
        (fderiv_comp_extChartAt_symm_chartVectorField (e i) x₀ hy
          ((hχ.smul hf).mdifferentiableAt (by simp))).trans
            (frameDeriv_fun_smul e i (hχ.mdifferentiableAt (by simp))
              (hf.mdifferentiableAt (by simp)))
      rw [hev.fderiv_eq, ← hcv y hy, map_sum, chartExtend_apply x₀ _ hy]
      simp only [map_smul, hq, chartExtend_apply x₀ _ hy, (extChartAt I x₀).right_inv hy,
        smul_add, smul_smul, Finset.sum_add_distrib, Finset.sum_smul]
    · rw [(chartExtend_eventuallyEq_zero hS hs (fun x hx ↦ h0 hx) hy).fderiv_eq]
      simp only [chartExtend, indicator_of_notMem hy, Finset.sum_const_zero, add_zero]
      simp

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ V]

/-- The mixed derivatives in a chart of a function which is cut off there are bounded in the mean by
the norms of the function along the frame. -/
theorem exists_lintegral_mixedDeriv_le (he : IsLocalFrameOn I E ∞ e univ) (hS : IsCompact S)
    (hs : S ⊆ (chartAt H x₀).source) {κ : Type*} (b : κ → E) (l : List κ) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχS : tsupport χ ⊆ S) :
    ∃ C : ℝ≥0, ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f →
      ∫⁻ y, ‖mixedDeriv b l (chartExtend I x₀ fun x ↦ χ x • f x) y‖ₑ ∂(finBasis ℝ E).addHaar ≤
        C * sobolevSize e S l.length f := by
  have h0 {a : M → ℝ} (ha : tsupport a ⊆ S) (f : M → V) (x : M) (hx : x ∉ S) : a x • f x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (ha h), zero_smul]
  induction l using List.reverseRecOn generalizing χ with
  | nil =>
    have := isLocallyFiniteMeasure_frameVolume he
    have : IsFiniteMeasure ((frameVolume e).restrict S) :=
      isFiniteMeasure_restrict.2 hS.measure_lt_top.ne
    obtain ⟨C, hC⟩ := exists_eLpNorm_chartExtend (V := V) he x₀ hS hs (p := 1) ENNReal.one_ne_top
    obtain ⟨R, hR⟩ := hS.exists_bound_of_continuousOn hχ.continuous.continuousOn
    refine ⟨C * (R.toNNReal * ((frameVolume e).restrict S univ ^ (1 / 2 : ℝ)).toNNReal),
      fun f hf ↦ ?_⟩
    have hm : AEStronglyMeasurable (fun x ↦ χ x • f x) (frameVolume e) :=
      (hχ.continuous.smul hf.continuous).aestronglyMeasurable
    have h1 : eLpNorm (fun x ↦ χ x • f x) 2 ((frameVolume e).restrict S) ≤
        R.toNNReal * eLpNorm f 2 ((frameVolume e).restrict S) :=
      eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
        ((ae_restrict_iff' hS.measurableSet).2 (ae_of_all _ fun x hx ↦ by
          rw [nnnorm_smul]
          exact mul_le_mul_left (NNReal.le_toNNReal_of_coe_le (hR x hx)) _)) 2
    have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two
      (hm.mono_measure (Measure.restrict_le_self (s := S)))
    have h3 : ((frameVolume e).restrict S univ) ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
    have h4 := (hC _ hm (h0 hχS f)).2.1
    rw [eLpNorm_one_eq_lintegral_enorm] at h4
    refine h4.trans ?_
    rw [← eLpNorm_restrict_eq_of_support_subset (s := S) fun x hx ↦ by_contra fun hx' ↦
      hx (h0 hχS f x hx'), ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_toNNReal h3, mul_assoc]
    refine mul_le_mul' le_rfl (h2.trans ?_)
    rw [mul_right_comm]
    norm_num at h1 ⊢
    exact mul_le_mul' h1 le_rfl
  | append_singleton l i ih =>
    obtain ⟨a, a', ha, ha', haS', h⟩ := exists_fderiv_chartExtend (V := V) he hS hs hχ hχS (b i)
    choose C hC using fun j ↦ ih (ha j).1 (ha j).2
    obtain ⟨C', hC'⟩ := ih ha' haS'
    refine ⟨C' + ∑ j, C j, fun f hf ↦ ?_⟩
    set u : Option ι → E → V := fun o ↦ o.elim (chartExtend I x₀ fun x ↦ a' x • f x)
      fun j ↦ chartExtend I x₀ fun x ↦ a j x • frameDeriv e j f x
    have hf' (j : ι) : ContMDiff I 𝓘(ℝ, V) ∞ (frameDeriv e j f) :=
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) hf
    have hu (o : Option ι) : ContDiff ℝ ∞ (u o) := match o with
      | none => contDiff_chartExtend hS hs (h0 haS' f) (ha'.smul hf)
      | some j => contDiff_chartExtend hS hs (h0 (ha j).2 _) ((ha j).1.smul (hf' j))
    have h1 : mixedDeriv b (l ++ [i]) (chartExtend I x₀ fun x ↦ χ x • f x) =
        fun y ↦ ∑ o, mixedDeriv b l (u o) y := by
      rw [← mixedDeriv_sum l _ hu, mixedDeriv, List.foldr_append]
      refine congrArg (mixedDeriv b l) (funext fun y ↦ (h f hf y).trans ?_)
      rw [Fintype.sum_option, add_comm]
      rfl
    rw [h1]
    calc _ ≤ ∫⁻ y, ∑ o, ‖mixedDeriv b l (u o) y‖ₑ ∂(finBasis ℝ E).addHaar :=
          lintegral_mono fun y ↦ enorm_sum_le _ _
      _ = ∑ o, ∫⁻ y, ‖mixedDeriv b l (u o) y‖ₑ ∂(finBasis ℝ E).addHaar :=
          lintegral_finsetSum _ fun o _ ↦
            (contDiff_mixedDeriv l (hu o)).continuous.enorm.measurable
      _ ≤ C' * sobolevSize e S l.length f +
            ∑ j, C j * sobolevSize e S l.length (frameDeriv e j f) := by
          rw [Fintype.sum_option]
          exact add_le_add (hC' f hf) (Finset.sum_le_sum fun j _ ↦ hC j _ (hf' j))
      _ ≤ _ := by
          rw [List.length_append, List.length_singleton, ENNReal.coe_add, add_mul,
            ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
          exact add_le_add (mul_le_mul' le_rfl sobolevSize_le_succ)
            (Finset.sum_le_sum fun j _ ↦ mul_le_mul' le_rfl (sobolevSize_frameDeriv_le j))

/-- **Sup bounds.**  On a compact set in the interior of `L` a smooth function is bounded by its
norm over `L` of order the dimension. -/
theorem exists_enorm_le_sobolevSize (he : IsLocalFrameOn I E ∞ e univ) {K L : Set M}
    (hK : IsCompact K) (h : K ⊆ interior L) :
    ∃ C : ℝ≥0, ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f → ∀ x ∈ K,
      ‖f x‖ₑ ≤ C * sobolevSize e L (finrank ℝ E) f := by
  refine hK.induction_on (p := fun S ↦ ∃ C : ℝ≥0, ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f →
    ∀ x ∈ S, ‖f x‖ₑ ≤ C * sobolevSize e L (finrank ℝ E) f) ⟨0, by simp⟩
    (fun S T hST ⟨C, hC⟩ ↦ ⟨C, fun f hf x hx ↦ hC f hf x (hST hx)⟩)
    (fun S T ⟨C, hC⟩ ⟨D, hD⟩ ↦ ⟨C + D, fun f hf x hx ↦ ?_⟩) fun x₀ hx₀ ↦ ?_
  · rw [ENNReal.coe_add, add_mul]
    exact hx.elim (fun hx ↦ (hC f hf x hx).trans le_self_add)
      fun hx ↦ (hD f hf x hx).trans le_add_self
  · obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.1
      (isOpen_interior.mem_nhds (h hx₀))
    have hs := χ.tsupport_subset_chartAt_source
    obtain ⟨C, hC⟩ := exists_lintegral_mixedDeriv_le (V := V) he χ.hasCompactSupport.isCompact hs
      (finBasis ℝ E) Finset.univ.toList χ.contMDiff subset_rfl
    refine ⟨{x | χ x = 1 ∧ x ∈ (chartAt H x₀).source}, mem_nhdsWithin_of_mem_nhds ?_, C,
      fun f hf x hx ↦ ?_⟩
    · filter_upwards [χ.eventuallyEq_one, chart_source_mem_nhds H x₀] with x h1 h2 using ⟨h1, h2⟩
    · have h0 (z : M) (hz : z ∉ tsupport χ) : χ z • f z = 0 := by
        rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
      have hx' : x ∈ (extChartAt I x₀).source := by rw [extChartAt_source]; exact hx.2
      have hfx : f x = chartExtend I x₀ (fun z ↦ χ z • f z) (extChartAt I x₀ x) := by
        rw [chartExtend_apply x₀ _ ((extChartAt I x₀).map_source hx'),
          (extChartAt I x₀).left_inv hx', hx.1, one_smul]
      have hc := χ.hasCompactSupport.isCompact
      rw [hfx]
      refine (enorm_le_lintegral_mixedDeriv (finBasis ℝ E)
        (contDiff_chartExtend hc hs h0 (χ.contMDiff.smul hf))
        (hasCompactSupport_chartExtend hc hs h0) _).trans ((hC f hf).trans ?_)
      rw [Finset.length_toList, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul' le_rfl (sobolevSize_mono (hχ.trans interior_subset))

end Chart

end FurtherProofs.MonopoleKnot
