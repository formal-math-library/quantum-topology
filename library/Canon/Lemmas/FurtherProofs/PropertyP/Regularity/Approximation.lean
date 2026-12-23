/-
Smooth approximations of any order of functions of class `L²_k` with compact support.
-/
import Canon.Lemmas.InstantonFloer.Closed.HolonomyFrameBounds
import Canon.Lemmas.Manifold.SobolevEmbedding.Local
import Mathlib.Data.Set.Finite.List

/-!
# Smooth approximations in `L²_k`

On a manifold with a smooth frame a function of class `L²_k` which vanishes outside a compact set is
the limit in square mean of smooth functions with supports in one compact set, whose derivatives
along the frame up to the order `k` converge in square mean as well: cut the function off in
charts, mollify the readings and carry them back.

## Main definitions

* `FurtherProofs.PropertyP.IsApproximation he k f w`: the smooth functions `w n` approximate `f`.

## Main results

* `FurtherProofs.PropertyP.exists_isApproximation`: the approximation.
* `FurtherProofs.PropertyP.exists_seq_contMDiff_tendsto_of_memFrameL2Sobolev`: the same with
  bounded derivatives.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open MeasureTheory Set Filter Manifold Module DiracSystem Manifold.SobolevEmbedding

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Smooth functions `w n` with supports in one compact set approximate `f` in square mean, and
their derivatives along the frame up to the order `k` converge in square mean. -/
structure IsApproximation (e : ι → (x : M) → TangentSpace I x) (k : ℕ) (f : M → V)
    (w : ℕ → M → V) : Prop where
  contMDiff (n : ℕ) : ContMDiff I 𝓘(ℝ, V) ∞ (w n)
  exists_isCompact : ∃ L : Set M, IsCompact L ∧ ∀ n, tsupport (w n) ⊆ L
  tendsto : Tendsto (fun n => eLpNorm (w n - f) 2 (frameVolume e)) atTop (𝓝 0)
  exists_tendsto (l : List ι) : l.length ≤ k → ∃ g : M → V, MemLp g 2 (frameVolume e) ∧
    Tendsto (fun n => eLpNorm (l.foldr (frameDeriv e) (w n) - g) 2 (frameVolume e)) atTop (𝓝 0)

omit [NormedSpace ℝ V] in
/-- A sequence of square integrable functions with small differences converges in square mean. -/
theorem exists_tendsto_of_cauchy {X : Type*} [MeasurableSpace X] {μ : Measure X} [CompleteSpace V]
    {w : ℕ → X → V} (hw : ∀ n, MemLp (w n) 2 μ)
    (h : Tendsto (fun p : ℕ × ℕ => eLpNorm (w p.1 - w p.2) 2 μ) atTop (𝓝 0)) :
    ∃ g : X → V, MemLp g 2 μ ∧ Tendsto (fun n => eLpNorm (w n - g) 2 μ) atTop (𝓝 0) := by
  have hc : CauchySeq fun n => (hw n).toLp := by
    rw [Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
    refine h.congr fun p => eLpNorm_congr_ae ?_
    exact ((hw p.1).coeFn_toLp.sub (hw p.2).coeFn_toLp).symm
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨G, Lp.memLp G, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hG
  refine hG.congr fun n => eLpNorm_congr_ae ?_
  exact (hw n).coeFn_toLp.sub EventuallyEq.rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [Fintype ι] in
/-- The derivatives along a word of the frame are additive. -/
theorem foldr_frameDeriv_add (he : IsLocalFrameOn I E ∞ e univ) (l : List ι) {f g : M → V}
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (hg : ContMDiff I 𝓘(ℝ, V) ∞ g) :
    l.foldr (frameDeriv e) (fun x => f x + g x) =
      fun x => l.foldr (frameDeriv e) f x + l.foldr (frameDeriv e) g x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, ih]
    exact funext fun x => frameDeriv_fun_add e i
      ((contMDiff_foldr_frameDeriv he hf l).mdifferentiableAt (by simp))
      ((contMDiff_foldr_frameDeriv he hg l).mdifferentiableAt (by simp))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [Fintype ι] in
/-- The derivatives along a word of the frame commute with continuous linear maps. -/
theorem foldr_frameDeriv_clm_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (he : IsLocalFrameOn I E ∞ e univ) (l : List ι) (L : V →L[ℝ] W) {f : M → V}
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) :
    l.foldr (frameDeriv e) (fun x => L (f x)) = fun x => L (l.foldr (frameDeriv e) f x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, ih]
    exact funext fun x => frameDeriv_clm_apply e i L
      ((contMDiff_foldr_frameDeriv he hf l).mdifferentiableAt (by simp))

section Chart

variable [BoundarylessManifold I M]

/-- The product of a function with support in a chart and a function read in the chart, in square
mean. -/
theorem exists_eLpNorm_mul_comp_le (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {S : Set M}
    (hS : IsCompact S) (hsub : S ⊆ (chartAt H x₀).source) {σ : M → E}
    (hσ : ∀ x ∈ S, σ x = extChartAt I x₀ x) {c : M → ℝ} (hc : Continuous c)
    (hcS : tsupport c ⊆ S) :
    ∃ C : ℝ≥0, ∀ (q : M → ℝ) (φ : E → ℝ), AEStronglyMeasurable q (frameVolume e) →
      (∀ x, q x = c x * φ (σ x)) →
        eLpNorm q 2 (frameVolume e) ≤ C * eLpNorm φ 2 (finBasis ℝ E).addHaar := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_chartExtend (V := ℝ) he x₀ hS hsub (p := 2) ENNReal.ofNat_ne_top
  obtain ⟨R, hR⟩ := hS.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C * R.toNNReal, fun q φ hq h => ?_⟩
  have hq0 : ∀ x ∉ S, q x = 0 := fun x hx => by
    rw [h, image_eq_zero_of_notMem_tsupport fun h' => hx (hcS h'), zero_mul]
  refine ((hC q hq hq0).2.2).trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := R.toNNReal) (ae_of_all _ fun y => ?_) 2).trans
    (le_of_eq (by rw [ENNReal.ofReal_coe_nnreal]))
  by_cases hy : y ∈ extChartAt I x₀ '' S
  · obtain ⟨x, hx, rfl⟩ := hy
    have hxs : x ∈ (extChartAt I x₀).source := by rw [extChartAt_source]; exact hsub hx
    rw [chartExtend_apply x₀ q ((extChartAt I x₀).map_source hxs), (extChartAt I x₀).left_inv hxs,
      h, hσ x hx, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hR x hx).trans (Real.le_coe_toNNReal R)) (norm_nonneg _)
  · rw [chartExtend_eq_zero x₀ hq0 hy, norm_zero]
    positivity

/-- The derivatives along a word of the frame of a product as above are bounded in square mean by
the derivatives of the function in the chart. -/
theorem exists_eLpNorm_foldr_frameDeriv_le (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {S : Set M}
    (hS : IsCompact S) (hsub : S ⊆ (chartAt H x₀).source) {σ : M → E}
    (hσs : ContMDiff I 𝓘(ℝ, E) ∞ σ) (hσ : ∀ x ∈ S, σ x = extChartAt I x₀ x) (l : List ι) :
    ∀ c : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ c → tsupport c ⊆ S →
      ∃ C : ℝ≥0, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → ∀ R : ℝ≥0∞,
        (∀ L : List (Fin (finrank ℝ E)), L.length ≤ l.length →
          eLpNorm (derivList (finBasis ℝ E) L φ) 2 (finBasis ℝ E).addHaar ≤ R) →
        eLpNorm (l.foldr (frameDeriv e) fun x => c x * φ (σ x)) 2 (frameVolume e) ≤ C * R := by
  classical
  set b := finBasis ℝ E
  induction l using List.reverseRecOn with
  | nil =>
    intro c hc hcS
    obtain ⟨C, hC⟩ := exists_eLpNorm_mul_comp_le he x₀ hS hsub hσ hc.continuous hcS
    refine ⟨C, fun φ hφ R hR => (hC _ φ ?_ fun x => rfl).trans (mul_le_mul' le_rfl (hR [] le_rfl))⟩
    exact (hc.continuous.mul (hφ.continuous.comp hσs.continuous)).aestronglyMeasurable
  | append_singleton l i ih =>
    intro c hc hcS
    have hei := contMDiff_totalSpace_of_isLocalFrameOn he i
    have hσi : ContMDiff I 𝓘(ℝ, E) ∞ (frameDeriv e i σ) := contMDiff_frameDeriv hei hσs
    have hci : ContMDiff I 𝓘(ℝ) ∞ (frameDeriv e i c) := contMDiff_frameDeriv hei hc
    have hcl : ∀ j, ContMDiff I 𝓘(ℝ) ∞ fun x => c x * b.coord j (frameDeriv e i σ x) := fun j =>
      hc.mul ((LinearMap.toContinuousLinearMap (b.coord j)).contMDiff.comp hσi)
    have hts : tsupport (frameDeriv e i c) ⊆ tsupport c := closure_minimal (fun x hx =>
      by_contra fun hx' => hx (frameDeriv_eq_zero_of_notMem_tsupport e i hx')) (isClosed_tsupport c)
    obtain ⟨C₀, hC₀⟩ := ih _ hci (hts.trans hcS)
    choose C hC using fun j => ih _ (hcl j) (tsupport_mul_subset_left.trans hcS)
    refine ⟨C₀ + ∑ j, C j, fun φ hφ R hR => ?_⟩
    have hφj : ∀ j, ContDiff ℝ ∞ fun t => fderiv ℝ φ t (b j) := fun j => contDiff_fderiv_apply hφ _
    let f : Option (Fin (finrank ℝ E)) → M → ℝ := fun o => o.elim
      (fun y => frameDeriv e i c y * φ (σ y))
      fun j y => (c y * b.coord j (frameDeriv e i σ y)) * fderiv ℝ φ (σ y) (b j)
    have hf : ∀ o, ContMDiff I 𝓘(ℝ) ∞ (f o) := by
      intro o
      cases o with
      | none => exact hci.mul (hφ.contMDiff.comp hσs)
      | some j => exact (hcl j).mul ((hφj j).contMDiff.comp hσs)
    have hderiv : frameDeriv e i (fun y => c y * φ (σ y)) = fun y => ∑ o, f o y := by
      funext y
      rw [show (fun y => c y * φ (σ y)) = fun y => c y • φ (σ y) from rfl,
        frameDeriv_fun_smul e i (f := fun y => φ (σ y)) ((hc y).mdifferentiableAt (by simp))
        (((hφ.contMDiff.comp hσs) y).mdifferentiableAt (by simp)), Fintype.sum_option, add_comm]
      congr 1
      have hd : frameDeriv e i (fun y => φ (σ y)) y = fderiv ℝ φ (σ y) (frameDeriv e i σ y) := by
        show mfderiv I 𝓘(ℝ) (φ ∘ σ) y (e i y) = _
        rw [mfderiv_comp y ((hφ.differentiable (by simp) (σ y)).mdifferentiableAt)
          ((hσs y).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
        rfl
      rw [hd]
      conv_lhs => rw [← b.sum_repr (frameDeriv e i σ y)]
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_smul]
      rfl
    have hm : ∀ o, AEStronglyMeasurable (l.foldr (frameDeriv e) (f o)) (frameVolume e) := fun o =>
      (contMDiff_foldr_frameDeriv he (hf o) l).continuous.aestronglyMeasurable
    rw [List.foldr_append]
    show eLpNorm (l.foldr (frameDeriv e) (frameDeriv e i fun y => c y * φ (σ y))) 2 _ ≤ _
    rw [hderiv, show l.foldr (frameDeriv e) (fun y => ∑ o, f o y) =
      ∑ o, l.foldr (frameDeriv e) (f o) from funext fun x => by
        rw [foldr_frameDeriv_sum he _ (fun o _ => hf o), Finset.sum_apply]]
    refine (eLpNorm_sum_le (fun o _ => hm o) one_le_two).trans ?_
    rw [Fintype.sum_option, ENNReal.coe_add, ENNReal.ofNNReal_finsetSum, add_mul, Finset.sum_mul]
    refine add_le_add (hC₀ φ hφ R fun L hL => hR L (by simp; omega))
      (Finset.sum_le_sum fun j _ => hC j _ (hφj j) R fun L hL => hR (j :: L) (by simp; omega))

end Chart

variable [T2Space M]

/-- The derivatives along a word of the frame of smooth functions with compact support are square
integrable. -/
theorem memLp_foldr_frameDeriv (he : IsLocalFrameOn I E ∞ e univ) (l : List ι) {f : M → V}
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (hc : HasCompactSupport f) :
    MemLp (l.foldr (frameDeriv e) f) 2 (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  exact (contMDiff_foldr_frameDeriv he hf l).continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.intro hc.isCompact fun x hx =>
      foldr_frameDeriv_eq_zero_of_notMem_tsupport hx l)

namespace IsApproximation

variable {k : ℕ} {f : M → V} {w : ℕ → M → V}

omit [T2Space M] in
/-- The functions of an approximation have compact support. -/
theorem hasCompactSupport (h : IsApproximation e k f w) (n : ℕ) : HasCompactSupport (w n) := by
  obtain ⟨L, hL, hwL⟩ := h.exists_isCompact
  exact hL.of_isClosed_subset (isClosed_tsupport _) (hwL n)

/-- The derivatives of an approximation are bounded in square mean. -/
theorem exists_eLpNorm_le (he : IsLocalFrameOn I E ∞ e univ) (h : IsApproximation e k f w)
    {l : List ι} (hl : l.length ≤ k) :
    ∃ C : ℝ≥0, ∀ n, eLpNorm (l.foldr (frameDeriv e) (w n)) 2 (frameVolume e) ≤ C := by
  obtain ⟨g, hg, hlim⟩ := h.exists_tendsto l hl
  have hm : ∀ n, MemLp (l.foldr (frameDeriv e) (w n)) 2 (frameVolume e) := fun n =>
    memLp_foldr_frameDeriv he l (h.contMDiff n) (h.hasCompactSupport n)
  obtain ⟨C, hC⟩ := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).bddAbove_range
  refine ⟨C.toNNReal + (eLpNorm g 2 (frameVolume e)).toNNReal, fun n => ?_⟩
  rw [ENNReal.coe_add, ENNReal.coe_toNNReal hg.eLpNorm_ne_top]
  calc _ = eLpNorm (l.foldr (frameDeriv e) (w n) - g + g) 2 (frameVolume e) := by
        rw [sub_add_cancel]
    _ ≤ _ := eLpNorm_add_le ((hm n).sub hg).1 hg.1 one_le_two
    _ ≤ _ := add_le_add_left ?_ _
  exact (ENNReal.le_ofReal_iff_toReal_le ((hm n).sub hg).eLpNorm_ne_top
    (ENNReal.toReal_nonneg.trans (hC (mem_range_self n)))).2 (hC (mem_range_self n))

omit [T2Space M] in
/-- Continuous linear maps carry approximations to approximations. -/
theorem clm_comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (he : IsLocalFrameOn I E ∞ e univ) (h : IsApproximation e k f w) (L : V →L[ℝ] W) :
    IsApproximation e k (fun x => L (f x)) fun n x => L (w n x) := by
  have key : ∀ {a : ℕ → M → V} {b : M → V},
      Tendsto (fun n => eLpNorm (a n - b) 2 (frameVolume e)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm ((fun x => L (a n x)) - fun x => L (b x)) 2 (frameVolume e)) atTop
        (𝓝 0) := fun {a b} h => by
    refine tendsto_zero_of_le_mul (C := ‖L‖₊) (fun n => ?_) h
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2
    simp only [Pi.sub_apply, ← map_sub]
    exact L.le_opNNNorm _
  obtain ⟨K, hK, hwK⟩ := h.exists_isCompact
  refine ⟨fun n => L.contMDiff.comp (h.contMDiff n),
    ⟨K, hK, fun n => (tsupport_comp_subset (map_zero L) (w n)).trans (hwK n)⟩, key h.tendsto,
    fun l hl => ?_⟩
  obtain ⟨g, hg, hlim⟩ := h.exists_tendsto l hl
  refine ⟨fun x => L (g x), L.comp_memLp' hg, ?_⟩
  simp only [foldr_frameDeriv_clm_apply he l L (h.contMDiff _)]
  exact key hlim

/-- Finite sums of approximations. -/
theorem sum [FiniteDimensional ℝ V] (he : IsLocalFrameOn I E ∞ e univ) {κ : Type*}
    (s : Finset κ) {f : κ → M → V} {w : κ → ℕ → M → V}
    (h : ∀ c ∈ s, IsApproximation e k (f c) (w c))
    (hf : ∀ c ∈ s, AEStronglyMeasurable (f c) (frameVolume e)) :
    IsApproximation e k (fun x => ∑ c ∈ s, f c x) fun n x => ∑ c ∈ s, w c n x := by
  classical
  have key : ∀ {a : κ → ℕ → M → V} {b : κ → M → V},
      (∀ c ∈ s, ∀ n, AEStronglyMeasurable (a c n) (frameVolume e)) →
      (∀ c ∈ s, AEStronglyMeasurable (b c) (frameVolume e)) →
      (∀ c ∈ s, Tendsto (fun n => eLpNorm (a c n - b c) 2 (frameVolume e)) atTop (𝓝 0)) →
      Tendsto (fun n => eLpNorm ((fun x => ∑ c ∈ s, a c n x) - fun x => ∑ c ∈ s, b c x) 2
        (frameVolume e)) atTop (𝓝 0) := fun {a b} ha hb h => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n => ∑ c ∈ s, eLpNorm (a c n - b c) 2 (frameVolume e))
      (by simpa using tendsto_finsetSum s h) (fun n => zero_le) fun n => ?_
    refine le_of_eq_of_le (congrArg (fun q => eLpNorm q 2 (frameVolume e)) (funext fun x => ?_))
      (eLpNorm_sum_le (fun c hc => (ha c hc n).sub (hb c hc)) one_le_two)
    simp only [Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib]
  have hm : ∀ (l : List ι), ∀ c ∈ s, ∀ n,
      AEStronglyMeasurable (l.foldr (frameDeriv e) (w c n)) (frameVolume e) := fun l c hc n =>
    (contMDiff_foldr_frameDeriv he ((h c hc).contMDiff n) l).continuous.aestronglyMeasurable
  choose! K hK hwK using fun c (hc : c ∈ s) => (h c hc).exists_isCompact
  refine ⟨fun n => ContMDiff.sum fun c hc => (h c hc).contMDiff n,
    ⟨⋃ c ∈ s, K c, s.isCompact_biUnion hK, fun n => closure_minimal (fun x hx => ?_)
      (s.isCompact_biUnion hK).isClosed⟩, key (hm []) hf fun c hc => (h c hc).tendsto,
    fun l hl => ?_⟩
  · by_contra hx'
    simp only [mem_iUnion, not_exists] at hx'
    exact hx (Finset.sum_eq_zero fun c hc =>
      image_eq_zero_of_notMem_tsupport fun h' => hx' c hc (hwK c hc n h'))
  · choose! g hg hlim using fun c (hc : c ∈ s) => (h c hc).exists_tendsto l hl
    refine ⟨fun x => ∑ c ∈ s, g c x, memLp_finsetSum s hg, ?_⟩
    have e1 : ∀ n, l.foldr (frameDeriv e) (fun x => ∑ c ∈ s, w c n x) =
        fun x => ∑ c ∈ s, l.foldr (frameDeriv e) (w c n) x := fun n => funext fun x =>
      foldr_frameDeriv_sum he s (fun c hc => (h c hc).contMDiff n) l x
    simp only [e1]
    exact key (hm l) (fun c hc => (hg c hc).1) hlim

end IsApproximation

variable [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- The approximation of a real function cut off in a chart. -/
theorem exists_isApproximation_cutoff (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ (chartAt H x₀).source) {k : ℕ} {f : M → ℝ} (hf : MemFrameL2Sobolev he k f) :
    ∃ w, IsApproximation e k (fun x => χ x * f x) w := by
  classical
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  set μ := (finBasis ℝ E).addHaar
  set b := finBasis ℝ E
  -- a cut-off in the chart and the chart near its support
  obtain ⟨S, hS, hχS, hSs⟩ := exists_compact_between hχc.isCompact (chartAt H x₀).open_source hχs
  obtain ⟨η, hη1, hη0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
    (isClosed_tsupport χ) hχS
  obtain ⟨T, hT, hST, hTs⟩ := exists_compact_between hS (chartAt H x₀).open_source hSs
  obtain ⟨θ, hθ1, hθ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
    hS.isClosed hST
  have hηS : tsupport η ⊆ S := closure_minimal (fun x hx => by_contra fun hx' => hx (hη0 x hx'))
    hS.isClosed
  have hθT : tsupport θ ⊆ T := closure_minimal (fun x hx => by_contra fun hx' => hx (hθ0 x hx'))
    hT.isClosed
  set σ : M → E := fun x => θ x • extChartAt I x₀ x
  have hσs : ContMDiff I 𝓘(ℝ, E) ∞ σ := contMDiff_of_tsupport fun x hx =>
    (θ.contMDiff x).smul (contMDiffAt_extChartAt' (hTs (hθT (tsupport_smul_subset_left _ _ hx))))
  have hσ : ∀ x ∈ S, σ x = extChartAt I x₀ x := fun x hx => by
    simp only [σ, (hθ1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds, one_smul]
  -- the mollified readings
  set u := chartExtend I x₀ fun x => χ x * f x
  have hu : MemSobolevOn μ b (extChartAt I x₀ '' tsupport χ) k u :=
    memSobolevOn_chartExtend he x₀ k hχ hχs subset_rfl
      (hχc.isCompact.image_of_continuousOn ((continuousOn_extChartAt x₀).mono
        (by rwa [extChartAt_source]))) hχc hf
  have hu2 : MemLp u 2 μ := hu.memLp_and_eq_zero.1
  set φ : ℕ → E → ℝ := fun n => mollify μ (1 / (n + 1)) u
  have hφ : ∀ n, ContDiff ℝ ∞ (φ n) := fun n =>
    contDiff_mollify (by positivity) (hu2.locallyIntegrable one_le_two)
  have hw : ∀ {ψ : E → ℝ}, ContDiff ℝ ∞ ψ → ContMDiff I 𝓘(ℝ) ∞ fun x => η x * ψ (σ x) :=
    fun hψ => η.contMDiff.mul (hψ.contMDiff.comp hσs)
  refine ⟨fun n x => η x * φ n (σ x), fun n => hw (hφ n),
    ⟨S, hS, fun n => tsupport_mul_subset_left.trans hηS⟩, ?_, fun l hl => ?_⟩
  · obtain ⟨C, hC⟩ := exists_eLpNorm_mul_comp_le he x₀ hS hSs hσ η.contMDiff.continuous hηS
    refine tendsto_zero_of_le_mul (fun n => hC _ (φ n - u) ?_ fun x => ?_)
      (tendsto_eLpNorm_mollify_sub hu2)
    · exact (hw (hφ n)).continuous.aestronglyMeasurable.sub
        (hχ.continuous.aestronglyMeasurable.mul hf.memLp.1)
    · have hu' : ∀ x ∈ S, u (σ x) = χ x * f x := fun x hx => by
        have hxs : x ∈ (extChartAt I x₀).source := by rw [extChartAt_source]; exact hSs hx
        rw [hσ x hx, show u _ = _ from chartExtend_apply x₀ _ ((extChartAt I x₀).map_source hxs),
          (extChartAt I x₀).left_inv hxs]
      have hx : η x * u (σ x) = χ x * f x := by
        by_cases hx : x ∈ tsupport χ
        · rw [(hη1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds, one_mul,
            hu' x (interior_subset (hχS hx))]
        · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
          by_cases hxS : x ∈ S
          · rw [hu' x hxS, image_eq_zero_of_notMem_tsupport hx, zero_mul, mul_zero]
          · rw [hη0 x hxS, zero_mul]
      simp only [Pi.sub_apply, mul_sub, hx]
  · obtain ⟨C, hC⟩ := exists_eLpNorm_foldr_frameDeriv_le he x₀ hS hSs hσs hσ l η η.contMDiff hηS
    have hfin := List.finite_length_le (Fin (finrank ℝ E)) k
    choose! g hg hgL using fun (L : List (Fin (finrank ℝ E))) (hL : L.length ≤ k) =>
      hu.exists_derivList_mollify hL
    set δ : List (Fin (finrank ℝ E)) → ℕ → ℝ≥0∞ := fun L n =>
      eLpNorm (mollify μ (1 / (n + 1)) (g L) - g L) 2 μ
    have hδ : Tendsto (fun p : ℕ × ℕ => ∑ L ∈ hfin.toFinset, (δ L p.1 + δ L p.2)) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      have h1 : ∀ L ∈ hfin.toFinset, Tendsto (fun p : ℕ × ℕ => δ L p.1 + δ L p.2)
          (atTop ×ˢ atTop) (𝓝 0) := fun L hL => by
        have h2 : Tendsto (δ L) atTop (𝓝 0) :=
          tendsto_eLpNorm_mollify_sub (hg L (hfin.mem_toFinset.1 hL))
        simpa using (h2.comp tendsto_fst).add (h2.comp tendsto_snd)
      simpa using tendsto_finsetSum hfin.toFinset h1
    refine exists_tendsto_of_cauchy (fun n => memLp_foldr_frameDeriv he l (hw (hφ n))
      (hS.of_isClosed_subset (isClosed_tsupport _) (tsupport_mul_subset_left.trans hηS))) ?_
    have hlim : Tendsto (fun p : ℕ × ℕ => (C : ℝ≥0∞) *
        ∑ L ∈ hfin.toFinset, (δ L p.1 + δ L p.2)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hδ (Or.inr ENNReal.coe_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le)
      fun p => ?_
    have hsub : ContDiff ℝ ∞ fun y => φ p.1 y - φ p.2 y := (hφ p.1).sub (hφ p.2)
    have h1 := foldr_frameDeriv_add he l (hw hsub) (hw (hφ p.2))
    have h2 : l.foldr (frameDeriv e) (fun x => η x * φ p.1 (σ x)) -
        l.foldr (frameDeriv e) (fun x => η x * φ p.2 (σ x)) =
          l.foldr (frameDeriv e) fun x => η x * (φ p.1 (σ x) - φ p.2 (σ x)) := by
      rw [sub_eq_iff_eq_add]
      refine Eq.trans (congrArg (fun q => l.foldr (frameDeriv e) q) (funext fun x => ?_)) h1
      ring
    rw [h2]
    refine hC _ hsub _ fun L hL => ?_
    have hLk := hL.trans hl
    rw [derivList_sub _ _ (hφ p.1) (hφ p.2), hgL L hLk _ (by positivity),
      hgL L hLk _ (by positivity)]
    refine le_trans ?_ (Finset.single_le_sum (f := fun L => δ L p.1 + δ L p.2)
      (fun _ _ => zero_le) (hfin.mem_toFinset.2 hLk))
    have hm : ∀ n : ℕ, AEStronglyMeasurable (mollify μ (1 / (n + 1)) (g L) - g L) μ := fun n =>
      ((memLp_mollify (by positivity) (hg L hLk)).1.sub (hg L hLk)).1
    refine le_of_eq_of_le (congrArg (fun q => eLpNorm q 2 μ) (funext fun x => ?_))
      (eLpNorm_sub_le (hm p.1) (hm p.2) one_le_two)
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right]

/-- **Smooth approximations in `L²_k`.**  On a manifold with a frame a function of class `L²_k` with
values in a finite-dimensional space which vanishes outside a compact set is approximated in square
mean, with its derivatives up to the order `k`, by smooth functions with supports in one compact
set. -/
theorem exists_isApproximation [FiniteDimensional ℝ V] {he : IsLocalFrameOn I E ∞ e univ}
    {K : Set M} (hK : IsCompact K) {k : ℕ} {f : M → V} (hf : MemFrameL2Sobolev he k f)
    (hf0 : ∀ x ∉ K, f x = 0) : ∃ w, IsApproximation e k f w := by
  classical
  obtain ⟨θ, hθ, hθc, hθ1⟩ := exists_testCutoff e hK
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source_of_isClosed
    (I := I) (M := M) isClosed_univ
  have hfin : {c | (Function.support (ρ c) ∩ tsupport θ).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hθc
  set b := finBasis ℝ V
  set L : Fin (finrank ℝ V) → V →L[ℝ] ℝ := fun j => (b.coord j).toContinuousLinearMap
  choose w hw using fun (c : (univ : Set M)) j => exists_isApproximation_cutoff he (c : M)
    ((ρ c).contMDiff.mul hθ) hθc.mul_left ((tsupport_mul_subset_left).trans (hρ c))
    (hf.clm_comp (L j))
  have hfx : (fun x => ∑ p ∈ hfin.toFinset ×ˢ Finset.univ,
      ContinuousLinearMap.toSpanSingleton ℝ (b p.2) (ρ p.1 x * θ x * L p.2 (f x))) = f := by
    funext x
    have h1 : ∑ j, L j (f x) • b j = f x := b.sum_repr (f x)
    simp only [ContinuousLinearMap.toSpanSingleton_apply, Finset.sum_product, mul_smul,
      ← Finset.smul_sum, h1]
    by_cases hx : x ∈ K
    · have hxθ : x ∈ tsupport θ := subset_tsupport θ (by simp [(hθ1 x hx).1])
      rw [← Finset.sum_smul, ← finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun c hc =>
        hfin.mem_toFinset.2 ⟨x, hc, hxθ⟩, ρ.sum_eq_one (mem_univ x), (hθ1 x hx).1, one_smul,
        one_smul]
    · simp [hf0 x hx]
  refine ⟨_, hfx ▸ IsApproximation.sum he (hfin.toFinset ×ˢ Finset.univ)
    (fun p _ => (hw p.1 p.2).clm_comp he (ContinuousLinearMap.toSpanSingleton ℝ (b p.2)))
    fun p _ => (ContinuousLinearMap.continuous _).comp_aestronglyMeasurable
      (((ρ p.1).contMDiff.mul hθ).continuous.aestronglyMeasurable.mul
        ((L p.2).continuous.comp_aestronglyMeasurable hf.memLp.1))⟩

/-- The approximation, with bounds of the derivatives instead of their convergence. -/
theorem exists_seq_contMDiff_tendsto_of_memFrameL2Sobolev [FiniteDimensional ℝ V]
    (he : IsLocalFrameOn I E ∞ e univ) (k : ℕ) {K : Set M} (hK : IsCompact K) {f : M → V}
    (hf : MemFrameL2Sobolev he k f) (hf0 : ∀ x ∉ K, f x = 0) :
    ∃ (L : Set M) (w : ℕ → M → V), IsCompact L ∧ (∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (w n)) ∧
      (∀ n, tsupport (w n) ⊆ L) ∧
      Tendsto (fun n => eLpNorm (w n - f) 2 (frameVolume e)) atTop (𝓝 0) ∧
      ∀ l : List ι, l.length ≤ k →
        ∃ C : ℝ≥0, ∀ n, eLpNorm (l.foldr (frameDeriv e) (w n)) 2 (frameVolume e) ≤ C := by
  obtain ⟨w, hw⟩ := exists_isApproximation hK hf hf0
  obtain ⟨L, hL, hwL⟩ := hw.exists_isCompact
  exact ⟨L, w, hL, hw.contMDiff, hwL, hw.tendsto, fun l hl => hw.exists_eLpNorm_le he hl⟩

end FurtherProofs.PropertyP
