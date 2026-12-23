/-
Regular solutions with insertions, replaced by their limits far out on an infinite end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.NearOperator
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Truncate
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Isolated
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ModelTransfer
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.BorderPerturbation

/-!
# Solutions with insertions cut off on an infinite end

A regular solution with insertions on a manifold with an infinite end, replaced by its limit far
out, is an approximate solution with insertions.  Its constants do not depend on the time from which
on it is replaced.

## Main results

* `FurtherProofs.PropertyP.HasEndLimit.exists_isApproximateInsertion`: solutions cut off on their
  end.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {P : Perturbation (I := I) e q} {K₀ K : ℝ≥0}
  {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {C : Insertions e G ι κ Φ}

/-- **A regular solution with insertions, replaced by its limit far out**, is an approximate
solution with insertions. -/
theorem HasEndLimit.exists_isApproximateInsertion [FiniteDimensional ℂ Φ] {s : M → ℝ}
    {a x : Fin 4 → M → ℍ[ℝ]} (h : HasEndLimit he P s a x) (ht : IsTwist e q)
    (hs : IsNeckTimeFunction G e s) (hP : P.IsLocalOver fun y => max 0 (s y))
    (ha : IsConnection I q a) (ha0 : ∀ i y, selfDualCurvature he a i y + P.toFun a i y = 0)
    {S : ℝ≥0} (hS : IsSobolevPiece I e univ S) (hK : IsSliceBound he P a K)
    (hK₀ : IsEmbedded he q K₀) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (hC : C.IsAdmissible P)
    (hrun : ∀ a k, ∀ y ∈ (C.path a k).source, ∀ s, (C.path a k).point (s, y) ∈ C.region a)
    {r₀ : ℝ} (hr₀ : ∀ y ∈ ⋃ i, C.region i, s y < r₀) {p : ι → M} (hp : ∀ i, p i ∈ C.domain i)
    (hval : C.value q a p = 0) (hr : IsRegularInsertion he P C a p) :
    ∃ (K c δ : ℝ≥0) (l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ), 0 < δ ∧
      ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ r in atTop, IsApproximateInsertion he P C (truncate s r x a)
        (fun v i => frameShift e (p i) (v i)) l K c ε δ := by
  have := FiniteDimensional.complexToReal Φ
  obtain ⟨K', hK'⟩ := h.exists_isSliceBound hs ht hP ha ha0 hS hK
  obtain ⟨⟨D, l₀⟩, hl₀, hinv₀⟩ := hr
  have := finiteDimensional_ker_of_border hinv₀
  obtain ⟨l, hl, hker, hvan⟩ := hl₀.exists_local hC.isOpen_region
  obtain ⟨T, hT⟩ := isInvertible_border_congr hinv₀ hker
  have hm := hK.memLp_deformationPotential ha
  obtain ⟨δ₁, hδ₁, hmod⟩ := hl.exists_isConditionModel hC hrun ht ha hm hK₀ hd
    (z := T.symm.toContinuousLinearMap ∘L .inr ℝ _ _) (fun y => by
      rw [← hT]
      exact T.apply_symm_apply (0, y)) (ε := 1 / 4) (by norm_num)
  obtain ⟨δ₂, hδ₂, hdom⟩ := exists_frameShift_mem (e := e) hC.isOpen_domain hp
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ≥0, (δ : ℝ) = min δ₁ δ₂ := ⟨⟨min δ₁ δ₂, (lt_min hδ₁ hδ₂).le⟩, rfl⟩
  have hδ0 : 0 < δ := by
    rw [← NNReal.coe_pos, hδ]
    exact lt_min hδ₁ hδ₂
  set c : ℝ≥0 := ‖T.symm.toContinuousLinearMap‖₊ + 1
  have hc1 : 1 ≤ c := le_add_self
  have hTc : ∀ w, ‖T.symm w‖ ≤ c * ‖w‖ := fun w => by
    refine (T.symm.toContinuousLinearMap.le_opNorm w).trans ?_
    gcongr
    rw [NNReal.coe_add, coe_nnnorm]
    exact le_add_of_nonneg_right (by simp)
  set β := linearBound P K₀
  set κ := min 1 δ / (8 * c ^ 2 * β + 1)
  have hκ0 : 0 < κ := by positivity
  have hκ : 8 * c ^ 2 * (β * κ) ≤ min 1 δ := by
    calc 8 * c ^ 2 * (β * κ) = 8 * c ^ 2 * β * κ := by ring
      _ ≤ (8 * c ^ 2 * β + 1) * κ := by gcongr; exact le_self_add
      _ = min 1 δ := mul_div_cancel₀ _ (by positivity)
  have hκ1 : (8 * c ^ 2 * (β * κ) : ℝ) ≤ 1 := by exact_mod_cast hκ.trans (min_le_left _ _)
  have hκ2 : (8 * c ^ 2 * (β * κ) : ℝ) ≤ δ := by exact_mod_cast hκ.trans (min_le_right _ _)
  refine ⟨K', 2 * c, δ / 4, l, by positivity, fun ε hε => ?_⟩
  filter_upwards [hK', h.eventually_eLpNorm_le ht hs hP ha ha0 (ENNReal.coe_pos.2 hκ0),
    h.eventually_eLpNorm_le ht hs hP ha ha0 (ENNReal.coe_pos.2 hε), eventually_ge_atTop r₀]
    with r h1 h2 h3 h4
  have hb := isConnection_truncate (s := s) hs h.isConnection ha r
  have hab : ∀ y ∈ ⋃ i, C.region i, ∀ i, truncate s r x a i y = a i y := fun y hy i =>
    truncate_eq_left x a ((hr₀ y hy).le.trans h4) i
  have hm' := h1.memLp_deformationPotential hb
  have hnear := norm_sliceDeriv_sub_le_of_near (P := P) ht ha hb hm hm' hK₀ hd h2.2.1
  rw [(isLinearization_sliceDeriv ht ha hm hK₀ hd).eq hd hl.isLinearization] at hnear
  have hc1' : (1 : ℝ) ≤ c := by exact_mod_cast hc1
  have hβκ : (0 : ℝ) ≤ β * κ := by positivity
  obtain ⟨T', hT', hTc', hTz⟩ := exists_equiv_border_of_near (c := c) hT.symm (by positivity) hTc
    hnear (by nlinarith [mul_nonneg hβκ (sub_nonneg.2 hc1')])
  have hp' : ∀ i, p i ∈ C.region i := fun i => hC.domain_subset i (hp i)
  have hψ0 : (fun i => frameShift e (p i) ((0 : ι → ℍ[ℝ]) i)) = p := funext fun i => frameShift_zero
  have hδ4 : ((δ / 4 : ℝ≥0) : ℝ) = δ / 4 := by push_cast; rfl
  have hδ₁' : (δ : ℝ) ≤ δ₁ := hδ.trans_le (min_le_left _ _)
  have hδ₂' : (δ : ℝ) ≤ δ₂ := hδ.trans_le (min_le_right _ _)
  refine ⟨hb, h1, h3.2.2, fun {y} hy i => ?_, fun {v} hv => hdom v ?_, ?_, hvan _,
    sliceDeriv P ht hb hm' hK₀ hd 0, T', isLinearization_sliceDeriv ht hb hm' hK₀ hd, ?_, ?_, ?_⟩
  · rw [selfDualCurvature_truncate he hs.contMDiff.continuous x a ((hr₀ y hy).trans_le h4)]
    have h5 := ha0 i y
    rwa [P.eq_zero i (disjoint_left.1 (disjoint_iUnion_left.2 hC.disjoint_support) hy),
      add_zero] at h5
  · rw [hδ4] at hv
    linarith [norm_nonneg v, δ.coe_nonneg]
  · rw [hψ0, hC.value_congr hrun hab hp', hval]
  · rw [hψ0, hC.derivPoints_congr hrun hb hab hp', hT']
  · exact_mod_cast hTc'
  · rw [hδ4]
    refine IsConditionModel.of_eqOn ht hC hrun hb hab (hmod.mono hδ₁') (by norm_num)
      (fun v hv => hdom v (hv.trans hδ₂')) fun y => (hTz _).trans ?_
    show _ * ‖((0, y) : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) × _)‖ ≤ _
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg y)]
    gcongr
    linarith

end FurtherProofs.PropertyP
