/-
The deformation operator of the connection zero with an exponential weight on a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.AdjointKernel
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.DecayingForm
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.WeightTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndField
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.SliceEquation
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.FarGap
import Canon.Lemmas.FurtherProofs.PropertyP.SlowNeck.TwistedFarChange
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.LocalRegularity

/-!
# The deformation operator with an exponential weight

Conjugation of the deformation operator of the connection zero with the weight `exp (δ τ)` adds a
part of order zero, which on a product end is the number `δ` on each slice.  If `δ` is positive, the
cokernel consists of forms which decay exponentially on the end.  So it vanishes if closed two-forms
of compact support have no pairing with themselves.

## Main definitions

* `FurtherProofs.PropertyP.weightTerm`: the part of order zero.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.hasSliceLimit_weightTerm`: its limit on the slices.
* `FurtherProofs.PropertyP.IsProductEnd.ker_weightTerm_eq_bot`: the cokernel.
-/

open Set MeasureTheory Manifold Filter
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ENNReal
open ContinuousLinearMap (adjoint)
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The derivatives of the weight. -/
theorem IsExhaustion.frameDeriv_exp (hτ : IsExhaustion e τ) (δ : ℝ) (k : Fin 4) (x : M) :
    frameDeriv e k (fun x => Real.exp (-(δ * τ x))) x =
      -(Real.exp (-(δ * τ x)) * (δ * frameDeriv e k τ x)) := by
  have h1 : ∀ t, HasDerivAt (fun t => Real.exp (-(δ * t))) (Real.exp (-(δ * t)) * -(δ * 1)) t :=
    fun t => (((hasDerivAt_id t).const_mul δ).neg).exp
  rw [hτ.frameDeriv_comp (ψ := fun t => Real.exp (-(δ * t))) fun t => (h1 t).differentiableAt,
    (h1 _).deriv]
  ring

/-- Products with the weight have the same class. -/
theorem IsExhaustion.memLp_exp_smul (hτ : IsExhaustion e τ) (he : IsLocalFrameOn I E ∞ e univ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {w : M → V} (hw : ContMDiff I 𝓘(ℝ, V) ∞ w)
    (hw2 : MemLp w 2 (frameVolume e)) (hw1 : ∀ k, MemLp (frameDeriv e k w) 2 (frameVolume e))
    {δ : ℝ} (hδ : 0 < δ) :
    ContMDiff I 𝓘(ℝ, V) ∞ (fun x => Real.exp (-(δ * τ x)) • w x) ∧
      MemLp (fun x => Real.exp (-(δ * τ x)) • w x) 2 (frameVolume e) ∧
      ∀ k, MemLp (frameDeriv e k fun x => Real.exp (-(δ * τ x)) • w x) 2 (frameVolume e) := by
  obtain ⟨c, hτc⟩ : ∃ c, ∀ x, c ≤ τ x := by
    obtain ⟨c, hc⟩ := (hτ.isCompact_le 0).exists_bound_of_continuousOn
      hτ.contMDiff.continuous.continuousOn
    refine ⟨min 0 (-c), fun x => ?_⟩
    rcases le_or_gt (τ x) 0 with hx | hx
    · exact (min_le_right _ _).trans (neg_le_of_abs_le (hc x hx))
    · exact (min_le_left _ _).trans hx.le
  obtain ⟨B, hB⟩ := hτ.exists_bound
  set θ : M → ℝ := fun x => Real.exp (-(δ * τ x))
  have hexp : ContDiff ℝ ∞ fun t : ℝ => Real.exp (-(δ * t)) := by fun_prop
  have hθ : ContMDiff I 𝓘(ℝ) ∞ θ := hexp.comp_contMDiff hτ.contMDiff
  have hθc : ∀ x, ‖θ x‖ ≤ Real.exp (-(δ * c)) := fun x => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (hτc x) hδ.le
  have h2 : ∀ {v : M → V}, MemLp v 2 (frameVolume e) →
      MemLp (fun x => θ x • v x) 2 (frameVolume e) := fun hv =>
    hv.of_le_mul (hθ.continuous.aestronglyMeasurable.smul hv.1) (ae_of_all _ fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hθc x) (norm_nonneg _))
  refine ⟨hθ.smul hw, h2 hw2, fun k => ?_⟩
  have h1 : frameDeriv e k (fun x => θ x • w x) =
      (fun x => θ x • frameDeriv e k w x) + fun x => θ x • (-(δ * frameDeriv e k τ x)) • w x := by
    funext x
    rw [frameDeriv_fun_smul e k (hθ.mdifferentiableAt (by simp)) (hw.mdifferentiableAt (by simp)),
      hτ.frameDeriv_exp, ← mul_neg, mul_smul]
    rfl
  rw [h1]
  refine (h2 (hw1 k)).add (h2 (hw2.of_le_mul (c := δ * B) ?_ (ae_of_all _ fun x => ?_)))
  · exact (continuous_const.mul (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k))
      hτ.contMDiff).continuous).neg.aestronglyMeasurable.smul hw2.1
  · rw [norm_smul, norm_neg, norm_mul, Real.norm_of_nonneg hδ.le]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB x k) hδ.le) (norm_nonneg _)

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
  [MulAction G N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

namespace IsProductEnd

variable (h : IsProductEnd G f e τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
  (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f q)
  (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x)

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [T2Space N] in
include h hf he ht hτ hτG in
/-- **Square integrable functions which are locally constant** vanish. -/
theorem eq_zero_of_frameDeriv_eq_zero [PreconnectedSpace (MulAction.orbitRel.Quotient G M)]
    [Nonempty N] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {v : M → V}
    (hv : ContMDiff I 𝓘(ℝ, V) ∞ v) (hv2 : MemLp v 2 (frameVolume e))
    (hd : ∀ k x, frameDeriv e k v x = 0) : v = 0 := by
  have : ContinuousConstSMul G M := ⟨fun g => (ht.contMDiff_smul g).continuous⟩
  have := isOpenPosMeasure_frameVolume hf
  have hU := isClopen_of_frameDeriv_eq_zero he hv hd
  have h1 : ∀ y, ∀ t ∈ Ioi (0 : ℝ), v (j (t, y)) = v (j (2, y)) := fun y t ht => by
    have h1 : IsPreconnected ((fun t => j (t, y)) '' Ioi (0 : ℝ)) :=
      isPreconnected_Ioi.image _ (j.continuousOn.comp (by fun_prop) fun s hs => h.mem_source hs)
    exact h1.subset_isClopen (hU (v (j (2, y)))) ⟨_, ⟨2, two_pos (α := ℝ), rfl⟩, rfl⟩ ⟨t, ht, rfl⟩
  have hc : Continuous fun y => v (j (2, y)) := hv.continuous.comp
    (continuousOn_univ.1 (j.continuousOn.comp (by fun_prop) fun y _ => h.mem_source two_pos))
  have h2 : ∫⁻ y, ‖‖v (j (2, y))‖ ^ 2‖ₑ ∂frameVolume f = 0 := by
    have h3 := h.setLIntegral_eq hf he (S := Ioi 1) measurableSet_Ioi (Ioi_subset_Ioi zero_le_one)
      hτ.contMDiff.continuous.measurable (F := fun x => ‖‖v x‖ ^ 2‖ₑ)
      (hv.continuous.norm.pow 2).measurable.enorm
    have h4 := (setLIntegral_le_lintegral (τ ⁻¹' Ioi 1) _).trans_lt
      (hv2.integrable_norm_pow two_ne_zero).2
    rw [h3, setLIntegral_congr_fun (g := fun _ => ∫⁻ y, ‖‖v (j (2, y))‖ ^ 2‖ₑ ∂frameVolume f)
      measurableSet_Ioi fun t ht => lintegral_congr fun y => by
        rw [h1 y t (Ioi_subset_Ioi zero_le_one ht)]] at h4
    by_contra h5
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioi, ENNReal.mul_top h5] at h4
    exact lt_irrefl _ h4
  have h3 : ∀ y, v (j (2, y)) = 0 := fun y => by
    have h4 := (lintegral_eq_zero_iff (hc.norm.pow 2).measurable.enorm).1 h2
    have h5 := (((hc.norm.pow 2).enorm).ae_eq_iff_eq _ continuous_const).1 h4
    simpa using congrFun h5 y
  by_contra hne
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  obtain ⟨z, hz, hz0⟩ := exists_lt_of_isClopen hτG (c := 0) ⟨j (2, Classical.arbitrary N), by
    rw [h.height _ two_pos]
    exact two_pos⟩ (hU 0).compl ⟨x, hx⟩
  obtain ⟨y, hy⟩ := h.exists_eq hz0
  exact hz (show v z = 0 by rw [← hy, h1 y _ hz0, h3])

variable {h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ])}
  {hm : MemLp (deformationPotential he 0) ∞ (frameVolume e)} {C : ℝ}
  (hC : ∀ x i j k, |structureFunction he i j k x| ≤ C)

/-- The kernel of the formal adjoint with a weight consists of smooth forms. -/
theorem exists_contMDiff_of_mem_ker {δ : ℝ} {K : TwistedJets (twistForm q) imaginaryForms he}
    (hK : K ∈ (deformationAdjoint ht h0 hC hm + adjoint (weightTerm ht he hτ hτG δ) ∘L
      twistedValue (twistForm q) imaginaryForms he).ker) :
    ∃ w : M → FormSpace, ContMDiff I 𝓘(ℝ, FormSpace) ∞ w ∧
      (∀ᵐ x ∂frameVolume e, K.1.1 x = (w x, fun i => frameDeriv e i w x)) ∧
      ∀ x, deformationAdjointAt he 0 w x +
        δ • ∑ k, frameDeriv e k τ x • adjoint (deformationSymbol k) (w x) = 0 := by
  have hadj : ∀ x w, adjoint (δ • symbolAt e deformationSymbol τ x) w =
      δ • ∑ k, frameDeriv e k τ x • adjoint (deformationSymbol k) w := fun x w => by
    simp [symbolAt]
  have hs := ht.isTwistedSymbol_deformationSymbol
  have hmem : ∀ x, ∀ w ∈ imaginaryForms,
      adjoint (δ • symbolAt e deformationSymbol τ x) w ∈ imaginaryForms := fun x w hw => by
    rw [hadj]
    refine imaginaryForms.smul_mem _ (imaginaryForms.sum_mem fun k _ =>
      imaginaryForms.smul_mem _ ?_)
    exact neg_mem_iff.1 ((hs.adjoint.mem_iff k w).2 hw)
  set B : M → FormSpace →L[ℝ] FormSpace := fun x => adjoint (deformationPotential he 0 x) -
    ∑ k, frameDivergence he k x • adjoint (deformationSymbol k) +
      adjoint (δ • symbolAt e deformationSymbol τ x)
  have hB : ContMDiff I 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ B := by
    have ha := (adjoint (𝕜 := ℝ) (E := FormSpace) (F := FormSpace)).contDiff (n := ∞)
    have hd : ContMDiff I 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞
        fun x => δ • symbolAt e deformationSymbol τ x := by
      have hd : ContMDiff I 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ (symbolAt e deformationSymbol τ) :=
        ContMDiff.sum fun k _ => (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k))
          hτ.contMDiff).smul contMDiff_const
      exact (contMDiff_const : ContMDiff I 𝓘(ℝ) ∞ fun _ => δ).smul hd
    exact ((ha.comp_contMDiff (contMDiff_deformationPotential he fun i => contMDiff_const)).sub
      (ContMDiff.sum fun k _ => (contMDiff_frameDivergence he k).smul contMDiff_const)).add
        (ha.comp_contMDiff hd)
  have h1 : ∀ᵐ x ∂frameVolume e, ∑ k, -adjoint (deformationSymbol k) ((K.1.1 x).2 k) +
      B x (K.1.1 x).1 = 0 := by
    have h2 : deformationAdjoint ht h0 hC hm K + adjoint (weightTerm ht he hτ hτG δ)
      (twistedValue (twistForm q) imaginaryForms he K) = 0 := hK
    have h2' : (deformationAdjoint ht h0 hC hm K).1 + (adjoint (weightTerm ht he hτ hτG δ)
      (twistedValue (twistForm q) imaginaryForms he K)).1 = 0 := congrArg Subtype.val h2
    rw [weightTerm, adjoint_twistedField _ _ ((hτ.isTwistedField_weight ht hτG δ).adjoint
      hs.source hs.target hmem)] at h2'
    filter_upwards [coeFn_twistedAdjoint ht hs hC hm (ht.isTwistedField_deformationPotential h0)
      adjoint_deformationPotential_mem K, coeFn_twistedField (memLp_top_adjoint
        (hτ.memLp_top_weight he deformationSymbol δ)) ((hτ.isTwistedField_weight ht hτG δ).adjoint
      hs.source hs.target hmem) (twistedValue (twistForm q) imaginaryForms he K),
      coeFn_jetValue he K.1, Lp.coeFn_add (deformationAdjoint ht h0 hC hm K).1 _,
      (Lp.ext_iff.1 h2'), Lp.coeFn_zero FormSpace 2 (frameVolume e)] with x h3 h4 h5 h6 h7 h8
    rw [h6, h8, Pi.add_apply, h4] at h7
    exact ((add_assoc _ _ _).symm.trans (congrArg₂ (· + ·) h3.symm (congrArg _ h5.symm))).trans h7
  obtain ⟨w, hw, hKw⟩ := hs.isDiracSymbol.adjoint.exists_contMDiffOn_of_jet isOpen_univ
    hB.contMDiffOn (J := K.1) (h1.mono fun x hx _ => hx)
  rw [contMDiffOn_univ] at hw
  refine ⟨w, hw, hKw.mono fun x hx => hx (mem_univ x), fun x => ?_⟩
  have := isOpenPosMeasure_frameVolume he
  have hc : Continuous fun x => ∑ k, -adjoint (deformationSymbol k) (frameDeriv e k w x) +
      B x (w x) := (continuous_finsetSum _ fun k _ =>
    ((adjoint (deformationSymbol k)).continuous.comp (contMDiff_frameDeriv
      (contMDiffOn_univ.1 (he.contMDiffOn k)) hw).continuous).neg).add
        (hB.continuous.clm_apply hw.continuous)
  have h2 := congrFun ((hc.ae_eq_iff_eq _ (continuous_const (y := (0 : FormSpace)))).1 (by
    filter_upwards [h1, hKw] with x h2 h3
    rwa [h3 (mem_univ x)] at h2)) x
  rw [← hadj, ← h2]
  exact add_assoc _ _ _

include h hf in
/-- **The cokernel of the deformation operator with a weight** vanishes if closed two-forms of
compact support have no pairing with themselves. -/
theorem ker_weightTerm_eq_bot [PreconnectedSpace (MulAction.orbitRel.Quotient G M)] [Nonempty N]
    (hc : ∀ {F : Fin 4 → Fin 4 → M → ℍ[ℝ]}, IsClosedTwoForm he F →
      (∀ i l, HasCompactSupport (F i l)) →
      ∫ x, ∑ i : Fin 3, ⟪F 0 i.succ x, F (i + 1).succ (i + 2).succ x⟫ ∂frameVolume e = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    (deformationAdjoint ht h0 hC hm + adjoint (weightTerm ht he hτ hτG δ) ∘L
      twistedValue (twistForm q) imaginaryForms he).ker = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun K hK => ?_
  obtain ⟨w, hw, hKw, hw0⟩ := exists_contMDiff_of_mem_ker he ht hτ hτG hC hK
  have hw2 : MemLp w 2 (frameVolume e) :=
    ((ContinuousLinearMap.fst ℝ FormSpace (Fin 4 → FormSpace)).comp_memLp' (Lp.memLp K.1.1)).ae_eq
      (hKw.mono fun x hx => congrArg Prod.fst hx)
  have hw1 : ∀ k, MemLp (frameDeriv e k w) 2 (frameVolume e) := fun k =>
    ((ContinuousLinearMap.proj k ∘L ContinuousLinearMap.snd ℝ FormSpace
      (Fin 4 → FormSpace)).comp_memLp' (Lp.memLp K.1.1)).ae_eq
        (hKw.mono fun x hx => congrArg (fun p => p.2 k) hx)
  obtain ⟨hψ, hψ2, hψ1⟩ := hτ.memLp_exp_smul he hw hw2 hw1 hδ
  have hexp : ∀ c : ℝ, ContMDiff I 𝓘(ℝ) ∞ fun x => Real.exp (c * τ x) := fun c =>
    (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => Real.exp (c * t)).comp_contMDiff hτ.contMDiff
  have h1 : (fun x => Real.exp (-(δ * τ x)) • w x) = 0 := by
    refine eq_zero_of_deformationAdjointAt he hψ (fun x => ?_) hψ2 hψ1 hτ
      (fun f hf' hf2 hfd => h.eq_zero_of_frameDeriv_eq_zero hf he ht hτ hτG hf' hf2 hfd)
      fun F hF hFψ => ?_
    · have h1 := hexp (-δ)
      simp only [neg_mul] at h1
      rw [deformationAdjointAt_smul he 0 (h1.mdifferentiableAt (by simp))
        (hw.mdifferentiableAt (by simp)), eq_neg_of_add_eq_zero_left (hw0 x)]
      simp only [hτ.frameDeriv_exp, neg_smul, Finset.sum_neg_distrib, mul_smul, ← Finset.smul_sum,
        smul_neg]
      abel
    · obtain ⟨b, hb, hbF, hbF'⟩ := h.exists_extDeriv_eq hf hτ.contMDiff.continuous hF hδ
        fun i l => (hw2.restrict _).mono
          ((hexp δ).continuous.smul (hF.contMDiff i l).continuous).aestronglyMeasurable
          (ae_of_all _ fun x => by
            have h1 := hFψ i l x
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h1 ⊢
            rwa [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos _)] at h1)
      exact hF.integral_eq_zero_of_exact he hc (fun i l => hψ2.mono
        (hF.contMDiff i l).continuous.aestronglyMeasurable (ae_of_all _ (hFψ i l))) hb hbF hτ hbF'
  have h2 : w = fun _ => 0 := funext fun x =>
    (smul_eq_zero.1 (congrFun h1 x)).resolve_left (Real.exp_pos _).ne'
  refine Subtype.ext (Subtype.ext (Lp.ext ?_))
  filter_upwards [hKw, Lp.coeFn_zero (FormSpace × (Fin 4 → FormSpace)) 2 (frameVolume e)]
    with x h3 h4
  rw [h3]
  refine Eq.trans ?_ h4.symm
  simp only [h2, frameDeriv_fun_const]
  rfl

end IsProductEnd

end FurtherProofs.PropertyP
