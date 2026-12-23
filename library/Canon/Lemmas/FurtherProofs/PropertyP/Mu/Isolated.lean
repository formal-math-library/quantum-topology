/-
Regular solutions with insertions are isolated.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Approximate

/-!
# Isolated solutions with insertions

Modulo gauge transformations, a regular solution with insertions is the only one near it.  Nothing
is assumed about the ends of the manifold.

## Main results

* `FurtherProofs.PropertyP.IsRegularInsertion.exists_isApproximateInsertion`: the constants of a
  regular solution.
* `FurtherProofs.PropertyP.IsApproximateInsertion.exists_forall_isGaugeEquivalent`,
  `FurtherProofs.PropertyP.IsRegularInsertion.exists_forall_isGaugeEquivalent`: it is isolated.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Module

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
  [FiniteDimensional ℂ Φ] {C : Insertions e G ι κ Φ} {A : Fin 4 → M → ℍ[ℝ]} {p : ι → M}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] [T2Space M] in
/-- Points near given ones. -/
theorem exists_frameShift_mem {O : ι → Set M} (hO : ∀ i, IsOpen (O i)) (hp : ∀ i, p i ∈ O i) :
    ∃ δ > 0, ∀ v : ι → ℍ[ℝ], ‖v‖ ≤ δ → ∀ i, frameShift e (p i) (v i) ∈ O i := by
  have h1 : ∀ᶠ v in 𝓝 (0 : ι → ℍ[ℝ]), ∀ i, frameShift e (p i) (v i) ∈ O i := by
    refine eventually_all.2 fun i => ?_
    have h2 : ContinuousAt (frameShift e (p i)) 0 :=
      (eventually_contMDiffAt_frameShift (e := e) (x := p i)).self_of_nhds.continuousAt
    have h3 : frameShift e (p i) ((0 : ι → ℍ[ℝ]) i) ∈ O i := by
      rw [Pi.zero_apply, frameShift_zero]
      exact hp i
    have h4 : ContinuousAt (fun v : ι → ℍ[ℝ] => frameShift e (p i) (v i)) 0 :=
      ContinuousAt.comp (g := frameShift e (p i)) (f := fun v : ι → ℍ[ℝ] => v i) (x := 0) h2
        (continuous_apply i).continuousAt
    exact h4.eventually ((hO i).mem_nhds h3)
  obtain ⟨δ, hδ, h2⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h1
  exact ⟨δ, hδ, fun v hv => h2 (mem_closedBall_zero_iff.2 hv)⟩

omit [FiniteDimensional ℂ Φ] in
/-- An approximate solution without error is isolated: every solution with insertions near it is a
gauge transform of it, with the same points. -/
theorem IsApproximateInsertion.exists_forall_isGaugeEquivalent {c δ : ℝ≥0}
    {ψ : (ι → ℍ[ℝ]) → ι → M}
    {l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}
    (h : IsApproximateInsertion he P C A ψ l K c 0 δ) (hδ : 0 < δ) (hC : C.IsAdmissible P)
    (ht : IsTwist e q) (hK₀ : IsEmbedded he q K₀)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hE : finrank ℝ E = 4)
    {τ : M → ℝ} (hτ : IsExhaustion e τ) {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) {S : ℝ≥0}
    (hS : IsSobolevPiece I e univ S) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ (B : Fin 4 → M → ℍ[ℝ]) (v : ι → ℍ[ℝ]), IsSolution he P B →
      C.value q B (ψ v) = 0 → ‖v‖ ≤ r → eLpNorm (toForm (B - A)) 2 (frameVolume e) ≤ r →
      eLpNorm (toForm (B - A)) 4 (frameVolume e) ≤ r → IsGaugeEquivalent e q B A ∧ v = 0 := by
  have := isOpenPosMeasure_frameVolume he
  have hA := h.isConnection
  have hm := h.isSliceBound.memLp_deformationPotential hA
  obtain ⟨D, T, hD, hT, hTc, -⟩ := h.exists_equiv
  have hDS := (isLinearization_sliceDeriv ht hA hm hK₀ hd).eq hd hD
  set β := sliceBound P K₀
  set t : ℝ≥0 := 4 * ((c + 1) ^ 2 * β) + 1
  obtain ⟨η, hη0, hηδ, hη⟩ : ∃ η, 0 < η ∧ η ≤ δ ∧ t * η ≤ min 1 δ :=
    ⟨min δ (min 1 δ / t), lt_min hδ (by positivity), min_le_left _ _, by
      have h1 : min δ (min 1 δ / t) ≤ min 1 δ / t := min_le_right _ _
      rwa [le_div_iff₀ (by positivity), mul_comm] at h1⟩
  have h4 : 4 * ((c + 1) ^ 2 * (β * η)) ≤ min 1 δ := by
    refine le_trans ?_ hη
    calc 4 * ((c + 1) ^ 2 * (β * η)) = 4 * ((c + 1) ^ 2 * β) * η := by ring
      _ ≤ t * η := by gcongr; exact le_self_add
  have h5 : 4 * (c * (β * η)) ≤ 1 := by
    refine le_trans ?_ (h4.trans (min_le_left _ _))
    gcongr
    exact le_self_add.trans (le_self_pow₀ (by simp) two_ne_zero)
  have hψ := h.isConditionChart hC ht hK₀ hd hηδ h5
    ((mul_le_mul_right (mul_le_mul_left (pow_le_pow_left' le_self_add 2) _) 4).trans
      (h4.trans (min_le_right _ _)))
  have hF := hA.memLp_selfDualForm h.eLpNorm_le
  refine ⟨min η (sliceRadius (max K₀ K) η), lt_min hη0 (sliceRadius_pos _ hη0),
    fun B v hB hval hv h2 h4 => ?_⟩
  have hr : ((min η (sliceRadius (max K₀ K) η) : ℝ≥0) : ℝ≥0∞) ≤ sliceRadius (max K₀ K) η :=
    ENNReal.coe_le_coe.2 (min_le_right _ _)
  obtain ⟨J, b, u, hJ, hJb, hbu, -, hJS⟩ := (h.isSliceBound.mono
    (le_max_right K₀ K)).exists_sliceMap_eq ht hχ hτ hA hm hK₀ (le_max_left K₀ K) hd hη0
      (h.eLpNorm_le.trans zero_le) hB.isLimitSolution (isWeakTransform_toForm he hB.isConnection hA
        (h2.trans_lt ENNReal.coe_lt_top)) (h2.trans hr) (h4.trans hr)
  have hv' : ‖v‖ ≤ η := hv.trans (by exact_mod_cast min_le_left _ _)
  -- the connection solves the equation
  have hFs : ContMDiff I 𝓘(ℝ, FormSpace) ∞
      (-selfDualForm (selfDualCurvature he A + P.toFun A)) :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.comp_contMDiff
      (contMDiff_pi_space.2 (Fin.cases contMDiff_const fun i =>
        ((contMDiff_curvature he (fun i => (hA i).1) _ _).add
          (contMDiff_curvature he (fun i => (hA i).1) _ _)).add (P.contMDiff i hA)))).neg
  have hF0 : errorForm ht hA hF = 0 := norm_le_zero_iff.1 (norm_errorForm_le ht hA hF h.eLpNorm_le)
  have hS0 : sliceMap P ht hA hm hK₀ hd 0 = 0 := by simp [sliceMap, perturbationMap_zero]
  have hJ0 : sliceMap P ht hA hm hK₀ hd J = -errorForm ht hA hF := by
    refine Subtype.ext (Lp.ext (hJS.trans ?_))
    filter_upwards [Lp.coeFn_neg hF.toLp, hF.coeFn_toLp] with x h2 h3
    exact (h2.trans (congrArg Neg.neg h3)).symm
  obtain ⟨w, hw⟩ := exists_isSmoothJet_of_sliceMap ht hA hm hK₀ hd hE hτ
    h.isSliceBound.structureFunction_le (hτ.eLpNorm_four_le hS) hFs hJS
  have hw0 := hw.sliceEquation_eq_zero ht hA hm hK₀ hd hF hJ0
  have hBA : IsGaugeEquivalent e q B (A + components w) :=
    hbu.isGaugeEquivalent ht hB.isConnection hA hw.contMDiff (hJb.symm.trans (by
      filter_upwards [hw.ae_eq] with x hx
      rw [hx]))
  -- the conditions
  have h6 : l J + C.derivPoints q A (ψ 0) v = 0 := by
    have h7 : IsSmoothJet (0 : TwistedJets (twistForm q) imaginaryForms he)
        (0 : M → FormSpace) := by simpa using hw.smul 0
    have h8 : sliceEquation he P A 0 = 0 :=
      h7.sliceEquation_eq_zero ht hA hm hK₀ hd hF (by rw [hS0, hF0, neg_zero])
    have h9 := hψ.norm_value_sub_le hw h7 hw0 h8 hJ (by simp) hv' (v' := 0) (by simp)
    obtain ⟨g, hg, hgA⟩ := hBA
    have h10 : C.value q (A + components w) (ψ v) = 0 := by
      rw [← hgA, hC.value_gaugeTransform ht he hB.isConnection hg, hval, map_zero]
    have h11 : A + components (0 : M → FormSpace) = A := add_zero A
    rw [h10, h11, h.value_eq_zero, sub_zero, sub_zero, sub_zero, zero_sub, norm_neg] at h9
    exact norm_le_zero_iff.1 (by linarith)
  have h7 : ‖D J‖ ≤ β * η * ‖J‖ := by
    have h3 := norm_remainder_sub_le (NNReal.coe_nonneg β)
      (hasFDerivAt_sliceMap (P := P) ht hA hm hK₀ hd)
      (norm_sliceDeriv_sub_le ht hA hm hK₀ hd) J 0
    rw [hJ0, hF0, hS0, map_zero, neg_zero, sub_zero, sub_zero, zero_sub, norm_neg, norm_zero,
      add_zero, sub_zero, hDS] at h3
    exact h3.trans (by gcongr)
  have h8 := (norm_sub_symm_le_of_border hT c.coe_nonneg hTc (θ := β * η) (by positivity) (by
    have : (4 * (c * (β * η)) : ℝ) ≤ 1 := by exact_mod_cast h5
    have : (0 : ℝ) ≤ c * (β * η) := by positivity
    linarith) (w := v) h7).1
  rw [h6, norm_zero, mul_zero] at h8
  obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 (norm_le_zero_iff.1 h8)
  refine ⟨?_, rfl⟩
  have h9 : w = 0 := by
    refine (hw.contMDiff.continuous.ae_eq_iff_eq (frameVolume e) continuous_zero).1 ?_
    have h10 : (0 : TwistedJets (twistForm q) imaginaryForms he).1.1 =ᵐ[frameVolume e] 0 :=
      Lp.coeFn_zero _ _ _
    filter_upwards [hw.ae_eq, h10] with x h1 h2
    rw [h2] at h1
    exact (congrArg Prod.fst h1).symm
  have h10 : A + components (0 : M → FormSpace) = A := add_zero A
  rwa [h9, h10] at hBA

namespace IsRegularInsertion

variable (hr : IsRegularInsertion he P C A p) (ht : IsTwist e q) (hA : IsConnection I q A)
  (h0 : ∀ i y, selfDualCurvature he A i y + P.toFun A i y = 0) (hK : IsSliceBound he P A K)
  (hK₀ : IsEmbedded he q K₀) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
  (hC : C.IsAdmissible P)
  (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i)
  (hp : ∀ i, p i ∈ C.domain i) (hval : C.value q A p = 0)

include hr ht hA h0 hK hK₀ hd hC hrun hp hval

/-- **A regular solution with insertions** is an approximate one without error. -/
theorem exists_isApproximateInsertion :
    ∃ (c δ : ℝ≥0) (l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ), 0 < δ ∧
      IsApproximateInsertion he P C A (fun v i => frameShift e (p i) (v i)) l K c 0 δ := by
  have := FiniteDimensional.complexToReal Φ
  obtain ⟨⟨D, l₀⟩, hl₀, hinv₀⟩ := hr
  have := finiteDimensional_ker_of_border hinv₀
  obtain ⟨l, hl, hker, hvan⟩ := hl₀.exists_local hC.isOpen_region
  obtain ⟨T, hT⟩ := isInvertible_border_congr hinv₀ hker
  have hm := hK.memLp_deformationPotential hA
  obtain ⟨δ₁, hδ₁, hmod⟩ := hl.exists_isConditionModel hC hrun ht hA hm hK₀ hd
    (z := T.symm.toContinuousLinearMap ∘L .inr ℝ _ _) (fun y => by
      rw [← hT]
      exact T.apply_symm_apply (0, y)) (ε := 1 / 4) (by norm_num)
  obtain ⟨δ₂, hδ₂, hdom⟩ := exists_frameShift_mem (e := e) hC.isOpen_domain hp
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ≥0, (δ : ℝ) = min δ₁ δ₂ := ⟨⟨min δ₁ δ₂, (lt_min hδ₁ hδ₂).le⟩, rfl⟩
  have hψ0 : (fun i => frameShift e (p i) ((0 : ι → ℍ[ℝ]) i)) = p := funext fun i => frameShift_zero
  refine ⟨‖T.symm.toContinuousLinearMap‖₊, δ, l, by
    rw [← NNReal.coe_pos, hδ]
    exact lt_min hδ₁ hδ₂, hA, hK, ?_, fun {y} hy i => ?_, fun {v} hv => hdom v
      (hv.trans (hδ.trans_le (min_le_right _ _))), ?_, hvan _, D, T, hl.isLinearization, ?_,
      T.symm.toContinuousLinearMap.le_opNorm, hmod.mono (hδ.trans_le (min_le_left _ _))⟩
  · have h1 : selfDualForm (selfDualCurvature he A + P.toFun A) = 0 := by
      funext y
      ext i : 1
      exact Fin.cases rfl (fun i => h0 i y) i
    rw [h1, eLpNorm_zero]
    exact zero_le
  · have h1 := h0 i y
    rwa [P.eq_zero i (disjoint_left.1 (disjoint_iUnion_left.2 hC.disjoint_support) hy),
      add_zero] at h1
  · rw [hψ0, hval]
  · rw [hψ0, hT]

/-- **A regular solution with insertions is isolated**: every other one near it is a gauge transform
of it, with the same points. -/
theorem exists_forall_isGaugeEquivalent (hE : finrank ℝ E = 4) {τ : M → ℝ} (hτ : IsExhaustion e τ)
    {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) {S : ℝ≥0} (hS : IsSobolevPiece I e univ S) :
    ∃ r : ℝ≥0, 0 < r ∧ ∃ V ∈ 𝓝 p, ∀ (B : Fin 4 → M → ℍ[ℝ]), ∀ y ∈ V, IsSolution he P B →
      C.value q B y = 0 → eLpNorm (toForm (B - A)) 2 (frameVolume e) ≤ r →
      eLpNorm (toForm (B - A)) 4 (frameVolume e) ≤ r → IsGaugeEquivalent e q B A ∧ y = p := by
  obtain ⟨c, δ, l, hδ, h⟩ := hr.exists_isApproximateInsertion ht hA h0 hK hK₀ hd hC hrun hp hval
  obtain ⟨r, hr0, h1⟩ := h.exists_forall_isGaugeEquivalent hδ hC ht hK₀ hd hE hτ hχ hS
  have h2 : ∀ᶠ y in 𝓝 p, ∀ i, ∃ v ∈ Metric.ball (0 : ℍ[ℝ]) r, frameShift e (p i) v = y i :=
    eventually_all.2 fun i => (continuous_apply i).tendsto p |>.eventually
      (eventually_exists_frameShift_eq he (p i) (Metric.ball_mem_nhds 0 (NNReal.coe_pos.2 hr0)))
  refine ⟨r, hr0, _, h2, fun B y hy hB hval' h3 h4 => ?_⟩
  choose v hv hvy using hy
  have h5 : (fun i => frameShift e (p i) (v i)) = y := funext hvy
  obtain ⟨h6, rfl⟩ := h1 B v hB (h5 ▸ hval') ((pi_norm_le_iff_of_nonneg r.coe_nonneg).2
    fun i => (mem_ball_zero_iff.1 (hv i)).le) h3 h4
  exact ⟨h6, h5 ▸ funext fun i => frameShift_zero⟩

end IsRegularInsertion

end FurtherProofs.PropertyP
