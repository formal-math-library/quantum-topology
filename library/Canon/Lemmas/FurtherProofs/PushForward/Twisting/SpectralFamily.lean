/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Trivialisation.TranslationL2
import Canon.Lemmas.KTheory.TensorHilbert

/-!
# A continuous spectral family on every Hilbert space of infinite dimension

The square integrable functions on a compact metrisable probability space with values in a Hilbert
space of infinite dimension form a space isometric to it, separable or not.  So such a space has
a strongly continuous increasing family of orthogonal projections from zero to one: those of the
functions that vanish after a given time.

## Main results

* `FurtherProofs.PushForward.exists_equiv_Lp`: the isometry.
* `FurtherProofs.PushForward.exists_spectralFamily`: the projections.
-/

open Set MeasureTheory KTheory
open scoped unitInterval ENNReal Topology

noncomputable section

namespace FurtherProofs.PushForward

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace K] in
/-- The index of a Hilbert basis of a space of infinite dimension is infinite. -/
theorem infinite_of_hilbertBasis (hK : ¬ FiniteDimensional ℂ K) {s : Type*}
    (b : HilbertBasis s ℂ K) : Infinite s := by
  by_contra hs
  have : Finite s := not_infinite_iff_finite.1 hs
  have hd := b.dense_span
  have : FiniteDimensional ℂ (Submodule.span ℂ (range b)) :=
    FiniteDimensional.span_of_finite ℂ (finite_range b)
  rw [(Submodule.span ℂ (range b)).closed_of_finiteDimensional.submodule_topologicalClosure_eq]
    at hd
  exact hK (LinearEquiv.finiteDimensional ((LinearEquiv.ofEq _ _ hd).trans Submodule.topEquiv))

omit [CompleteSpace E] in
/-- An orthonormal family of a separable space is countable. -/
theorem countable_of_orthonormal [TopologicalSpace.SeparableSpace E] {s : Type*} {e : s → E}
    (he : Orthonormal ℂ e) : Countable s := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (e i) (1 / 2))
    (fun i j hij => Metric.ball_disjoint_ball ?_) (fun i => Metric.isOpen_ball)
    fun i => Metric.nonempty_ball.2 (by norm_num)
  have h : ‖e i - e j‖ ^ 2 = 2 := by
    rw [@norm_sub_sq ℂ, he.2 hij, he.1, he.1]
    norm_num
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (e i - e j)]

/-- A separable Hilbert space is isometric to a subspace of each one of infinite dimension. -/
theorem exists_linearIsometry_of_separable [TopologicalSpace.SeparableSpace E]
    (hK : ¬ FiniteDimensional ℂ K) : Nonempty (E →ₗᵢ[ℂ] K) := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ E
  obtain ⟨t, c, -⟩ := exists_hilbertBasis ℂ K
  have := infinite_of_hilbertBasis hK c
  have := countable_of_orthonormal b.orthonormal
  obtain ⟨f⟩ : Nonempty (s ↪ t) :=
    ⟨(nonempty_embedding_nat s).some.trans (Infinite.natEmbedding t)⟩
  obtain ⟨J, -⟩ := exists_linearIsometry_of_inner_eq b (c ∘ f) b.dense_span fun i j => by
    classical
    rw [orthonormal_iff_ite.1 b.orthonormal,
      orthonormal_iff_ite.1 (c.orthonormal.comp f f.injective)]
  exact ⟨J⟩

/-- **Square integrable functions with values in a space of infinite dimension** form a space that
is isometric to it. -/
theorem exists_equiv_Lp {Q : Type} [TopologicalSpace Q] [CompactSpace Q] [T2Space Q]
    [SecondCountableTopology Q] [MeasurableSpace Q] [BorelSpace Q] (μ : Measure Q)
    [IsProbabilityMeasure μ] (hK : ¬ FiniteDimensional ℂ K) : Nonempty (Lp K 2 μ ≃ₗᵢ[ℂ] K) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  obtain ⟨ι⟩ := exists_linearIsometry_of_separable (E := Lp ℂ 2 μ) hK
  obtain ⟨T, hT, -⟩ := exists_tensor_self hK
  have hid : (Submodule.span ℂ (range (id : K → K))).topologicalClosure = ⊤ := by
    rw [range_id, Submodule.span_univ]
    exact top_unique (Submodule.le_topologicalClosure _)
  obtain ⟨J₁, -⟩ := exists_linearIsometry_of_inner_eq (fun q : C(Q, ℂ) × K =>
      L2Group.ofContinuous μ (L2Group.smulConst q.1 q.2))
    (fun q => T (ι (L2Group.ofContinuous μ q.1)) q.2)
    (L2Group.span_ofContinuous_smul (κ := K) μ (v := id) hid) fun q r => by
      rw [L2Group.inner_ofContinuous_smulConst, hT, ι.inner_map_map]
  obtain ⟨J₂, -⟩ := exists_linearIsometry_of_inner_eq (id : K → K)
    (fun x => L2Group.ofContinuous μ (L2Group.smulConst 1 x)) hid fun x y => by
      rw [L2Group.inner_ofContinuous]
      simp
  obtain ⟨J, -⟩ := exists_linearIsometryEquiv_of_linearIsometry (G := PEmpty.{1}) (A := PEmpty.elim)
    (B := PEmpty.elim) J₁ J₂ (fun g => g.elim) (fun g => g.elim) fun g => g.elim
  exact ⟨J⟩

section cut

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The restriction of square integrable functions to a measurable set, extended by zero. -/
def cut (s : Set Ω) (hs : MeasurableSet s) : Lp K 2 μ →L[ℂ] Lp K 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun ξ => ((Lp.memLp ξ).indicator hs).toLp _
      map_add' := fun ξ η => Lp.ext (by
        filter_upwards [((Lp.memLp (ξ + η)).indicator hs).coeFn_toLp, Lp.coeFn_add ξ η,
          Lp.coeFn_add (((Lp.memLp ξ).indicator hs).toLp _) (((Lp.memLp η).indicator hs).toLp _),
          ((Lp.memLp ξ).indicator hs).coeFn_toLp, ((Lp.memLp η).indicator hs).coeFn_toLp]
          with ω h₁ h₂ h₃ h₄ h₅
        by_cases h : ω ∈ s <;> simp_all)
      map_smul' := fun c ξ => Lp.ext (by
        filter_upwards [((Lp.memLp (c • ξ)).indicator hs).coeFn_toLp, Lp.coeFn_smul c ξ,
          Lp.coeFn_smul c (((Lp.memLp ξ).indicator hs).toLp _),
          ((Lp.memLp ξ).indicator hs).coeFn_toLp] with ω h₁ h₂ h₃ h₄
        by_cases h : ω ∈ s <;> simp_all) }
    1 fun ξ => by
      rw [one_mul]
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [((Lp.memLp ξ).indicator hs).coeFn_toLp] with ω hω
      change ‖(((Lp.memLp ξ).indicator hs).toLp _ : Ω → K) ω‖ ≤ _
      rw [hω]
      exact norm_indicator_le_norm_self _ _

omit [CompleteSpace K] in
/-- The values of the restriction. -/
theorem coeFn_cut {s : Set Ω} (hs : MeasurableSet s) (ξ : Lp K 2 μ) :
    cut s hs ξ =ᵐ[μ] s.indicator ξ :=
  ((Lp.memLp ξ).indicator hs).coeFn_toLp

end cut

/-- **A continuous spectral family**: increasing orthogonal projections from zero to one. -/
theorem exists_spectralFamily (hK : ¬ FiniteDimensional ℂ K) :
    ∃ P : I → K →L[ℂ] K, P 0 = 0 ∧ P 1 = 1 ∧ (∀ s t, s ≤ t → P s * P t = P s ∧ P t * P s = P s) ∧
      (∀ s v w, inner ℂ (P s v) w = inner ℂ v (P s w)) ∧ ∀ v, Continuous fun s => P s v := by
  obtain ⟨J⟩ := exists_equiv_Lp (volume : Measure I) hK
  let C : I → Lp K 2 (volume : Measure I) →L[ℂ] Lp K 2 (volume : Measure I) :=
    fun s => cut (Iic s) measurableSet_Iic
  have hC : ∀ s ξ, C s ξ =ᵐ[volume] (Iic s).indicator ξ := fun s ξ => coeFn_cut _ ξ
  let P : I → K →L[ℂ] K := fun s =>
    (J.toContinuousLinearEquiv : Lp K 2 (volume : Measure I) →L[ℂ] K).comp
      ((C s).comp (J.symm.toContinuousLinearEquiv : K →L[ℂ] Lp K 2 (volume : Measure I)))
  have hP : ∀ s v, P s v = J (C s (J.symm v)) := fun s v => rfl
  have hmul : ∀ s t ξ, C s (C t ξ) = C (min s t) ξ := fun s t ξ => Lp.ext (by
    filter_upwards [hC s (C t ξ), hC t ξ, hC (min s t) ξ] with ω h₁ h₂ h₃
    rw [h₁, h₃]
    simp only [indicator_apply, mem_Iic, le_min_iff] at h₂ ⊢
    rw [h₂, ite_and])
  refine ⟨P, ?_, ?_, fun s t hst => ⟨?_, ?_⟩, fun s v w => ?_, fun v => ?_⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    rw [hP, show C 0 (J.symm v) = 0 from Lp.ext ?_, map_zero]
    · rfl
    have h0 : ∀ᵐ t : I, t ≠ 0 := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : I))
    filter_upwards [hC 0 (J.symm v), h0, Lp.coeFn_zero K 2 (volume : Measure I)] with t h₁ h₂ h₃
    rw [h₁, h₃, indicator_of_notMem (show t ∉ Iic (0 : I) from fun h => h₂ (le_antisymm h t.2.1))]
    rfl
  · refine ContinuousLinearMap.ext fun v => ?_
    rw [hP, show C 1 (J.symm v) = J.symm v from Lp.ext ?_, J.apply_symm_apply]
    · rfl
    filter_upwards [hC 1 (J.symm v)] with t h₁
    rw [h₁, indicator_of_mem (show t ∈ Iic (1 : I) from t.2.2)]
  · refine ContinuousLinearMap.ext fun v => ?_
    simp only [mul_apply_eq_comp, hP, J.symm_apply_apply, hmul, min_eq_left hst]
  · refine ContinuousLinearMap.ext fun v => ?_
    simp only [mul_apply_eq_comp, hP, J.symm_apply_apply, hmul, min_eq_right hst]
  · have h₁ := J.inner_map_map (C s (J.symm v)) (J.symm w)
    have h₂ := J.inner_map_map (J.symm v) (C s (J.symm w))
    rw [J.apply_symm_apply] at h₁ h₂
    rw [hP, hP, h₁, h₂, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hC s (J.symm v), hC s (J.symm w)] with t h₃ h₄
    rw [h₃, h₄]
    by_cases h : t ∈ Iic s <;> simp [h]
  · refine J.continuous.comp (Metric.continuous_iff.2 fun s ε hε => ?_)
    set ξ := J.symm v
    obtain ⟨δ, hδ, h⟩ := (Lp.memLp ξ).eLpNorm_indicator_le (by norm_num) (by norm_num) (half_pos hε)
    refine ⟨δ, hδ, fun t hts => ?_⟩
    have hle : ‖C t ξ - C s ξ‖ ≤ ‖cut (uIoc s t) measurableSet_uIoc ξ‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [Lp.coeFn_sub (C t ξ) (C s ξ), hC t ξ, hC s ξ,
        coeFn_cut (measurableSet_uIoc (a := s) (b := t)) ξ] with ω h₁ h₂ h₃ h₄
      rw [h₁, h₄, Pi.sub_apply, h₂, h₃]
      by_cases ht : ω ≤ t <;> by_cases hs : ω ≤ s
      · simp [ht, hs]
      · simp [ht, hs, indicator_of_mem (show ω ∈ uIoc s t from mem_uIoc.2 (.inl ⟨not_le.1 hs, ht⟩))]
      · simp [ht, hs, indicator_of_mem (show ω ∈ uIoc s t from mem_uIoc.2 (.inr ⟨not_le.1 ht, hs⟩))]
      · simp [ht, hs]
    rw [dist_eq_norm]
    refine hle.trans_lt (lt_of_le_of_lt ?_ (half_lt_self hε))
    rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_cut _ ξ)]
    refine ENNReal.toReal_le_of_le_ofReal (half_pos hε).le (h _ measurableSet_uIoc ?_)
    rw [unitInterval.volume_uIoc, edist_dist]
    exact ENNReal.ofReal_le_ofReal hts.le

end FurtherProofs.PushForward
