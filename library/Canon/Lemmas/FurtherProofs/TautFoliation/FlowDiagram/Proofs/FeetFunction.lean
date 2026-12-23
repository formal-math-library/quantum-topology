/-
Functions that cut out the feet of the saddles.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.CrossingChart
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.SmoothDiagram

/-!
# Functions that cut out the feet of the saddles

Far in the past the orbits out of a saddle of index one are in a chart in which the flow is linear.
The coordinate that shrinks in this chart, read on the surface between the graphs, vanishes exactly
at the feet of these orbits, to first order.

## Main results

* `FurtherProofs.TautFoliation.IsFlowCollar.exists_feetFunction`.
-/

noncomputable section

open Set Filter Function Topology
open Canon (LinearZeroFlow ClosedOrientedManifold linFlow coordBox morseSign)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {C : X × ℝ → M.carrier}

namespace IsFlowCollar

variable (hC : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H C)
include hC

variable [IsManifold (𝓡 2) ∞ X] [T2Space X]

/-- Near the feet of one saddle of index one there is a function that vanishes exactly there, to
first order. -/
theorem exists_local_feetFunction (hH : H.HasBranchesToExtrema) {q : M.carrier}
    (hq : q ∈ H.zeros 1) :
    ∃ (f : X → ℝ) (U : Set X), IsOpen U ∧ comingFrom C q ⊆ U ∧ ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ f U ∧
      (∀ z ∈ U, z ∈ comingFrom C q ↔ f z = 0) ∧
      ∀ z ∈ comingFrom C q, mfderiv (𝓡 2) 𝓘(ℝ) f z ≠ 0 := by
  obtain ⟨φ, hc, r, hr, hsub⟩ := H.exists_chart_box hq
  have hs0 : (morseSign 1 (0 : Fin 3) : ℝ) = -1 := Canon.morseSign_eq_neg_one_iff.2 (by norm_num)
  have hs : ∀ l : Fin 3, (morseSign 1 l : ℝ) = -1 → l = 0 := fun l hl => by
    have := Canon.morseSign_eq_neg_one_iff.1 hl
    omega
  -- a time before which all these orbits are in the chart
  obtain ⟨a, -, har, hlim⟩ := hC.exists_circle hH hq
  obtain ⟨T, hT⟩ := eventually_atBot.1 (hlim (φ.source ∩ φ ⁻¹' coordBox (r / 2))
    (inter_mem (φ.open_source.mem_nhds hc.mem_source)
      ((φ.continuousAt hc.mem_source).preimage_mem_nhds
        (hc.map_center ▸ Canon.coordBox_mem_nhds (half_pos hr)))))
  replace hT : ∀ z ∈ comingFrom C q, ∀ t ≤ T,
      C (z, t) ∈ φ.source ∧ φ (C (z, t)) ∈ coordBox (r / 2) := fun z hz t ht => by
    obtain ⟨u, rfl⟩ := har.symm.subset hz
    exact hT t ht u
  set V : Set M.carrier := φ.source ∩ φ ⁻¹' {y | ∀ l, |y l| < r}
  have hV : IsOpen V := by
    refine φ.continuousOn.isOpen_inter_preimage φ.open_source ?_
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun l =>
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) l).continuous.abs continuous_const
  have hCT : ContMDiff (𝓡 2) (𝓡 3) ∞ fun z => C (z, T) :=
    hC.isLocalDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  -- the coordinate vanishes at the feet, for otherwise it would grow in the past
  have hvan : ∀ z ∈ comingFrom C q, φ (C (z, T)) 0 = 0 := fun z h => by
    by_contra h0
    obtain ⟨h1, h2⟩ := hT z h T le_rfl
    set y := φ (C (z, T))
    have h3 : 0 < |y 0| := abs_pos.2 h0
    set s := -Real.log (3 * r / 4 / |y 0|)
    have h4 : 1 ≤ 3 * r / 4 / |y 0| := (one_le_div h3).2 (by linarith [h2 0])
    have hs1 : s ≤ 0 := neg_nonpos.2 (Real.log_nonneg h4)
    have h5 : |linFlow 1 s y 0| = 3 * r / 4 := by
      rw [Canon.linFlow_apply, hs0, abs_mul, abs_of_pos (Real.exp_pos _), neg_one_mul, neg_neg,
        Real.exp_log (by positivity), div_mul_cancel₀ _ h3.ne']
    have h6 : linFlow 1 s y ∈ coordBox r := fun l => by
      by_cases hl : l = 0
      · rw [hl, h5]
        linarith
      · have h7 : (morseSign 1 l : ℝ) = 1 :=
          (Canon.morseSign_eq_or 1 l).resolve_left fun h => hl (hs l h)
        rw [Canon.linFlow_apply, h7, one_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 hs1)).trans
          ((h2 l).trans (by linarith))
    have h7 := hc.flow_eq H.isFlow H.contMDiff_field hsub h1 (fun l => (h2 l).trans (by linarith))
      h6
    rw [hC.flow_collar] at h7
    have h8 := (hT z h (s + T) (by linarith)).2 0
    rw [h7, φ.right_inv (hsub h6), h5] at h8
    linarith
  refine ⟨fun z => φ (C (z, T)) 0, (fun z => C (z, T)) ⁻¹' V, hV.preimage hCT.continuous,
    fun z hz => ?_, ?_, fun z hz => ⟨hvan z, fun h => ?_⟩, fun z hz => ?_⟩
  · obtain ⟨h1, h2⟩ := hT z hz T le_rfl
    exact ⟨h1, fun l => (h2 l).trans_lt (half_lt_self hr)⟩
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hc.mem_atlas).comp hCT.contMDiffOn fun z hz => hz.1)
  · refine (hC.tendsto_atBot_iff (s := T)).1 ((hc.tendsto_atBot_iff H.isFlow H.contMDiff_field hr
      hsub).2 ⟨0, ?_⟩)
    rw [H.isFlow.map_zero]
    exact ⟨hz.1, fun l => (hz.2 l).le, fun l hl => hs l hl ▸ h⟩
  · intro h
    have hx := (hT z hz T le_rfl).1
    obtain ⟨w, hw⟩ := (hc.mdifferentiable.mfderiv hx).surjective (EuclideanSpace.single 0 (1 : ℝ))
    obtain ⟨⟨v, c⟩, rfl⟩ :=
      ((hC.isLocalDiffeomorph (z, T)).mfderivToContinuousLinearEquiv (by simp)).surjective w
    have h1 : HasMFDerivAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)) (fun y : X => (y, T)) z
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod 0) :=
      (hasMFDerivAt_id z).prodMk (hasMFDerivAt_const T z)
    have h2 := ((hC.isLocalDiffeomorph (z, T)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z h1
    have h3 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasMFDerivAt.comp z
      ((hc.mdifferentiable.mdifferentiableAt hx).hasMFDerivAt.comp z h2)
    have h4 := congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => A v) (h3.mfderiv.symm.trans h)
    let A : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (z, T)
    let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) φ (C (z, T))
    have h5 : B (A (v, c)) = B (A (v, 0)) + c • B (H.field (C (z, T))) := by
      rw [← map_smul, ← map_add, show c • H.field (C (z, T)) = A (0, c) from
        (hC.mfderiv_vertical z T c).symm, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have h6 : B (A (v, 0)) 0 = 0 := h4
    have h7 : B (H.field (C (z, T))) 0 = 0 :=
      (hc.differential_apply _ hx 0).trans (by rw [hvan z hz, mul_zero])
    have h8 : B (A (v, c)) 0 = 1 := by
      rw [show B (A (v, c)) = EuclideanSpace.single 0 (1 : ℝ) from hw]
      simp
    rw [h5, PiLp.add_apply, PiLp.smul_apply, h6, h7] at h8
    simp at h8

/-- The feet of the saddles of index one are a closed set. -/
theorem isClosed_lowerFeet (hH : H.HasBranchesToExtrema) : IsClosed (lowerFeet H C) := by
  have h : lowerFeet H C = ⋃ q ∈ H.zeros 1, comingFrom C q := by
    ext z
    simp [lowerFeet]
  exact h ▸ isClosed_biUnion_finset fun q hq => hC.isClosed_comingFrom hH hq

/-- **A function that cuts out the feet of the saddles of index one**, to first order. -/
theorem exists_feetFunction [CompactSpace X] (hH : H.HasBranchesToExtrema) :
    ∃ g : X → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ g ∧ ∀ z ∈ lowerFeet H C,
      (∀ᶠ y in 𝓝 z, y ∈ lowerFeet H C ↔ g y = 0) ∧ mfderiv (𝓡 2) 𝓘(ℝ) g z ≠ 0 := by
  classical
  have key : ∀ q ∈ H.zeros 1, ∃ g : X → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ g ∧
      (∀ z ∈ comingFrom C q, (∀ᶠ y in 𝓝 z, y ∈ comingFrom C q ↔ g y = 0) ∧
        mfderiv (𝓡 2) 𝓘(ℝ) g z ≠ 0) ∧
      ∀ q' ∈ H.zeros 1, q' ≠ q → ∀ z ∈ comingFrom C q', ∀ᶠ y in 𝓝 z, g y = 0 := fun q hq => by
    obtain ⟨f, U, hU, hqU, hf, hf0, hfd⟩ := hC.exists_local_feetFunction hH hq
    set B : Set X := Uᶜ ∪ ⋃ q' ∈ (H.zeros 1).erase q, comingFrom C q'
    have hB : IsClosed B := hU.isClosed_compl.union (isClosed_biUnion_finset fun q' hq' =>
      hC.isClosed_comingFrom hH (Finset.mem_of_mem_erase hq'))
    have hd : Disjoint B (comingFrom C q) := by
      refine disjoint_left.2 fun z hz hzq => hz.elim (fun h => h (hqU hzq)) fun h => ?_
      obtain ⟨q', hq', h'⟩ := mem_iUnion₂.1 h
      exact Finset.ne_of_mem_erase hq' (eq_of_mem_comingFrom h' hzq)
    obtain ⟨β, hβ0, hβ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 2) (n := ⊤) hB
      (hC.isClosed_comingFrom hH hq) hd
    have hβf : ∀ z ∈ comingFrom C q, (fun y => β y * f y) =ᶠ[𝓝 z] f := fun z hz =>
      (hβ1.filter_mono (nhds_le_nhdsSet hz)).mono fun y hy => by simp only [hy, one_mul]
    have hβ0' : ∀ z ∈ B, ∀ᶠ y in 𝓝 z, β y * f y = 0 := fun z hz =>
      (hβ0.filter_mono (nhds_le_nhdsSet hz)).mono fun y hy => by rw [hy, zero_mul]
    refine ⟨fun y => β y * f y, fun z => ?_, fun z hz => ⟨?_, ?_⟩, fun q' hq' hne z hz =>
      hβ0' z (.inr (mem_iUnion₂.2 ⟨q', Finset.mem_erase.2 ⟨hne, hq'⟩, hz⟩))⟩
    · by_cases hz : z ∈ U
      · exact β.contMDiff.contMDiffAt.mul (hf.contMDiffAt (hU.mem_nhds hz))
      · exact contMDiffAt_const.congr_of_eventuallyEq (hβ0' z (.inl hz))
    · filter_upwards [hβf z hz, hU.mem_nhds (hqU hz)] with y hy hyU
      rw [hy, hf0 y hyU]
    · rw [(hβf z hz).mfderiv_eq]
      exact hfd z hz
  choose! g hg hg1 hg2 using key
  refine ⟨fun y => ∑ q ∈ H.zeros 1, g q y, ?_, fun z ⟨q, hq, hz⟩ => ?_⟩
  · exact contMDiff_finsetSum fun q hq => hg q hq
  · have h1 : (fun y => ∑ q ∈ H.zeros 1, g q y) =ᶠ[𝓝 z] g q := by
      have h2 : ∀ᶠ y in 𝓝 z, ∀ q' ∈ H.zeros 1, q' ≠ q → g q' y = 0 :=
        (H.zeros 1).eventually_all.2 fun q' hq' => by
          by_cases h : q' = q
          · exact .of_forall fun _ h' => absurd h h'
          · exact (hg2 q' hq' q hq (Ne.symm h) z hz).mono fun y hy _ => hy
      filter_upwards [h2] with y hy
      exact Finset.sum_eq_single_of_mem q hq hy
    refine ⟨?_, ?_⟩
    · filter_upwards [h1, (hg1 q hq z hz).1, hC.eventually_mem_comingFrom_iff hH hq hz] with y a b c
      rw [a, ← b, c]
    · rw [h1.mfderiv_eq]
      exact (hg1 q hq z hz).2

end IsFlowCollar

end FurtherProofs.TautFoliation

end
