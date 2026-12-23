/-
The deformation operator with the weight given by a function.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndParameter.Weight
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Decay
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# The deformation operator with a general weight

Let `ζ` be an invariant function with bounded derivatives.  Conjugation of the deformation operator
of a connection with the function `exp ζ` adds a part of order zero.  The forms which are orthogonal
to the range of this operator are smooth and tend to zero, and their products with `exp (-ζ)` are in
the kernel of the formal adjoint of the deformation operator.

## Main definitions

* `FurtherProofs.PropertyP.IsWeightFunction e G ζ`: the conditions on `ζ`.
* `FurtherProofs.PropertyP.gradientTerm`: the part of order zero.

## Main results

* `FurtherProofs.PropertyP.IsWeightFunction.exists_of_mem_orthogonal`: the orthogonal complement
  of the range.
-/

open Set MeasureTheory Manifold Filter
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology ENNReal NNReal
open ContinuousLinearMap (adjoint)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {τ ζ : M → ℝ} {A : Fin 4 → M → ℍ[ℝ]}

/-- The function `ζ` is smooth and invariant and has bounded derivatives, so that `exp ζ` is a
weight. -/
structure IsWeightFunction (e : Fin 4 → (x : M) → TangentSpace I x) (G : Type*) [Group G]
    [MulAction G M] (ζ : M → ℝ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ ζ
  exists_bound : ∃ B : ℝ, ∀ x i, |frameDeriv e i ζ x| ≤ B
  smul (g : G) (x : M) : ζ (g • x) = ζ x

namespace IsWeightFunction

variable (h : IsWeightFunction e G ζ)
include h

/-- The symbol at the differential is bounded. -/
theorem memLp_top (he : IsLocalFrameOn I E ∞ e univ) :
    MemLp (symbolAt e deformationSymbol ζ) ∞ (frameVolume e) := by
  obtain ⟨B, hB⟩ := h.exists_bound
  have hd : ∀ i, Continuous (frameDeriv e i ζ) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous h.contMDiff
      (by simp)
  refine memLp_top_of_bound (continuous_finsetSum _ fun i _ =>
    (hd i).smul continuous_const).aestronglyMeasurable
      (∑ i, B * ‖deformationSymbol i‖) (ae_of_all _ fun x => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB x i) (norm_nonneg _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The symbol at the differential is compatible with the actions. -/
theorem isTwistedField (ht : IsTwist e q) : IsTwistedField (symbolAt e deformationSymbol ζ)
    (twistForm q) imaginaryForms (twistForm q) imaginaryForms :=
  isTwistedField_symbolAt ht ht.isTwistedSymbol_deformationSymbol h.contMDiff h.smul

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The derivatives of the inverse of a weight. -/
theorem frameDeriv_exp (k : Fin 4) (x : M) :
    frameDeriv e k (fun x => Real.exp (-ζ x)) x = -(Real.exp (-ζ x) * frameDeriv e k ζ x) := by
  have h2 := frameDeriv_comp_real (e := e) (i := k) (p := fun t => Real.exp (-t)) (t := ζ)
    (x := x) (by fun_prop) (h.contMDiff.mdifferentiableAt (by simp))
  have h3 : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-ζ x) * -1) (ζ x) :=
    (hasDerivAt_id _).neg.exp
  rw [h2, h3.deriv]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The inverse of a weight which is at least one is a cut-off. -/
theorem isBoundedCutoff_exp (h0 : ∀ x, 0 ≤ ζ x) : IsBoundedCutoff e fun x => Real.exp (-ζ x) := by
  obtain ⟨B, hB⟩ := h.exists_bound
  have h1 : ∀ x, Real.exp (-ζ x) ≤ 1 := fun x => Real.exp_le_one_iff.2 (neg_nonpos.2 (h0 x))
  refine ⟨Real.contDiff_exp.comp_contMDiff h.contMDiff.neg, 1 + |B|, fun x => ⟨?_, fun i => ?_⟩⟩
  · rw [abs_of_pos (Real.exp_pos _)]
    linarith [h1 x, abs_nonneg B]
  · rw [h.frameDeriv_exp, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h2 := mul_le_mul (h1 x) ((hB x i).trans (le_abs_self B)) (abs_nonneg _) zero_le_one
    linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The derivatives of the difference with a multiple of an exhaustion. -/
theorem frameDeriv_sub_mul (hτ : IsExhaustion e τ) (δ : ℝ) (k : Fin 4) (x : M) :
    frameDeriv e k (fun x => ζ x - δ * τ x) x = frameDeriv e k ζ x - δ * frameDeriv e k τ x := by
  have h1 : (fun x => ζ x - δ * τ x) = fun x => ζ x + (-δ • ContinuousLinearMap.id ℝ ℝ) (τ x) :=
    funext fun x => by simp [sub_eq_add_neg]
  have h2 : ContMDiff I 𝓘(ℝ) ∞ fun x => (-δ • ContinuousLinearMap.id ℝ ℝ) (τ x) :=
    (-δ • ContinuousLinearMap.id ℝ ℝ).contDiff.comp_contMDiff hτ.contMDiff
  rw [h1, frameDeriv_fun_add e k (h.contMDiff.mdifferentiableAt (by simp))
    (h2.mdifferentiableAt (by simp)),
    frameDeriv_clm_apply e k _ (hτ.contMDiff.mdifferentiableAt (by simp))]
  simp [sub_eq_add_neg]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The difference with a multiple of an exhaustion. -/
theorem sub_mul (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (δ : ℝ) :
    IsWeightFunction e G fun x => ζ x - δ * τ x := by
  obtain ⟨B, hB⟩ := h.exists_bound
  obtain ⟨B', hB'⟩ := hτ.exists_bound
  refine ⟨h.contMDiff.sub (contMDiff_const.mul hτ.contMDiff), ⟨B + |δ| * B', fun x i => ?_⟩,
    fun g x => by rw [h.smul, hτG]⟩
  rw [h.frameDeriv_sub_mul hτ]
  refine (abs_sub _ _).trans (add_le_add (hB x i) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hB' x i) (abs_nonneg δ)

end IsWeightFunction

/-- The part of order zero which belongs to the weight `exp ζ`. -/
def gradientTerm (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    (hζ : IsWeightFunction e G ζ) : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  twistedField (frameVolume e) _ (hζ.memLp_top he) (hζ.isTwistedField ht)

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]

namespace IsWeightFunction

variable (ht : IsTwist e q) (hA : IsConnection I q A)
  (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hζ : IsWeightFunction e G ζ)

/-- **The orthogonal complement of the range** of the deformation operator with a weight. -/
theorem exists_of_mem_orthogonal (hτ : IsExhaustion e τ) {N : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    {v : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hv : ∀ K, ⟪v, deformationOperator ht hA hm K +
      gradientTerm ht he hζ (twistedValue (twistForm q) imaginaryForms he K)⟫ = 0) :
    ∃ K w, IsSmoothJet K w ∧ twistedValue (twistForm q) imaginaryForms he K = v ∧
      ∀ x, deformationAdjointAt he A w x +
        ∑ k, frameDeriv e k ζ x • adjoint (deformationSymbol k) (w x) = 0 := by
  have := isOpenPosMeasure_frameVolume he
  have hs := ht.isTwistedSymbol_deformationSymbol
  set b₀ := twistedField (frameVolume e) _ hm (ht.isTwistedField_deformationPotential hA)
  have h1 : v ∈ ((twistedOperator ht hs he (b₀ + gradientTerm ht he hζ)).range :
      Submodule ℝ _)ᗮ := by
    rw [twistedOperator_add]
    rintro _ ⟨K, rfl⟩
    exact (real_inner_comm _ _).trans (hv K)
  obtain ⟨K, hK, hKv⟩ := (mem_orthogonal_range_twistedOperator hτ ht hs hN v).1 h1
  have hadj : ∀ x w, adjoint (symbolAt e deformationSymbol ζ x) w =
      ∑ k, frameDeriv e k ζ x • adjoint (deformationSymbol k) w := fun x w => by
    simp [symbolAt]
  have hmem : ∀ x, ∀ w ∈ imaginaryForms,
      adjoint (symbolAt e deformationSymbol ζ x) w ∈ imaginaryForms := fun x w hw => by
    rw [hadj]
    refine imaginaryForms.sum_mem fun k _ => imaginaryForms.smul_mem _ ?_
    exact neg_mem_iff.1 ((hs.adjoint.mem_iff k w).2 hw)
  set B : M → FormSpace →L[ℝ] FormSpace := fun x => adjoint (deformationPotential he A x) -
    ∑ k, frameDivergence he k x • adjoint (deformationSymbol k) +
      adjoint (symbolAt e deformationSymbol ζ x)
  have hB : ContMDiff I 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ B := by
    have ha := (adjoint (𝕜 := ℝ) (E := FormSpace) (F := FormSpace)).contDiff (n := ∞)
    have hd : ContMDiff I 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ (symbolAt e deformationSymbol ζ) :=
      ContMDiff.sum fun k _ => (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn k))
        hζ.contMDiff).smul contMDiff_const
    exact ((ha.comp_contMDiff (contMDiff_deformationPotential he fun i => (hA i).1)).sub
      (ContMDiff.sum fun k _ => (contMDiff_frameDivergence he k).smul contMDiff_const)).add
        (ha.comp_contMDiff hd)
  have h2 : ∀ᵐ x ∂frameVolume e, ∑ k, -adjoint (deformationSymbol k) ((K.1.1 x).2 k) +
      B x (K.1.1 x).1 = 0 := by
    have h2 : twistedAdjoint ht hs hN (b₀ + gradientTerm ht he hζ) K = 0 := hK
    rw [twistedAdjoint_add] at h2
    have h2' : (twistedAdjoint ht hs hN b₀ K).1 + (adjoint (gradientTerm ht he hζ)
      (twistedValue (twistForm q) imaginaryForms he K)).1 = 0 := congrArg Subtype.val h2
    rw [gradientTerm, adjoint_twistedField _ _ ((hζ.isTwistedField ht).adjoint
      hs.source hs.target hmem)] at h2'
    filter_upwards [coeFn_twistedAdjoint ht hs hN hm (ht.isTwistedField_deformationPotential hA)
      adjoint_deformationPotential_mem K, coeFn_twistedField (memLp_top_adjoint
        (hζ.memLp_top he)) ((hζ.isTwistedField ht).adjoint hs.source hs.target hmem)
        (twistedValue (twistForm q) imaginaryForms he K),
      SeibergWitten.coeFn_jetValue he K.1, Lp.coeFn_add (twistedAdjoint ht hs hN b₀ K).1 _,
      (Lp.ext_iff.1 h2'), Lp.coeFn_zero FormSpace 2 (frameVolume e)] with x h3 h4 h5 h6 h7 h8
    rw [h6, h8, Pi.add_apply, h4] at h7
    exact ((add_assoc _ _ _).symm.trans (congrArg₂ (· + ·) h3.symm (congrArg _ h5.symm))).trans h7
  obtain ⟨w, hw, hKw⟩ := hs.isDiracSymbol.adjoint.exists_contMDiffOn_of_jet isOpen_univ
    hB.contMDiffOn (J := K.1) (h2.mono fun x hx _ => hx)
  rw [contMDiffOn_univ] at hw
  have hKw' : (fun x => (K.1.1 x).1) =ᵐ[frameVolume e] w :=
    hKw.mono fun x hx => congrArg Prod.fst (hx (mem_univ x))
  refine ⟨K, w, isSmoothJet_of_ae_eq ht hw hKw', hKv, fun x => ?_⟩
  have hc : Continuous fun x => ∑ k, -adjoint (deformationSymbol k) (frameDeriv e k w x) +
      B x (w x) := (continuous_finsetSum _ fun k _ =>
    ((adjoint (deformationSymbol k)).continuous.comp (contMDiff_frameDeriv
      (contMDiffOn_univ.1 (he.contMDiffOn k)) hw).continuous).neg).add
        (hB.continuous.clm_apply hw.continuous)
  have h3 := congrFun ((hc.ae_eq_iff_eq _ (continuous_const (y := (0 : FormSpace)))).1 (by
    filter_upwards [h2, hKw] with x h2 h3
    rwa [h3 (mem_univ x)] at h2)) x
  rw [← hadj, ← h3]
  exact add_assoc _ _ _

/-- **The cokernel of the deformation operator with a weight**: an element is the product of the
weight with a smooth form in the kernel of the formal adjoint, and it tends to zero. -/
theorem exists_of_forall_inner_eq_zero (hτ : IsExhaustion e τ) {N : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (htr : HasTranslations e τ) {S : ℝ≥0}
    (hS : ∀ J : ↥(frameSobolevJets FormSpace he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ‖J‖ₑ)
    {v : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hv : ∀ K, ⟪v, deformationOperator ht hA hm K +
      gradientTerm ht he hζ (twistedValue (twistForm q) imaginaryForms he K)⟫ = 0) :
    ∃ w, ContMDiff I 𝓘(ℝ, FormSpace) ∞ w ∧ IsCarried (twistForm q) imaginaryForms w ∧
      v.1 =ᵐ[frameVolume e] (fun x => Real.exp (ζ x) • w x) ∧
      (∀ x, deformationAdjointAt he A w x = 0) ∧
      Tendsto (fun x => Real.exp (ζ x) • w x) (cocompact M) (𝓝 0) := by
  obtain ⟨J, w, hJ, hJv, hw⟩ := exists_of_mem_orthogonal ht hA hm hζ hτ hN hv
  have hexp : ContMDiff I 𝓘(ℝ) ∞ fun x => Real.exp (-ζ x) :=
    Real.contDiff_exp.comp_contMDiff hζ.contMDiff.neg
  have h1 : (fun x => Real.exp (ζ x) • Real.exp (-ζ x) • w x) = w := funext fun x => by
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  refine ⟨fun x => Real.exp (-ζ x) • w x, hexp.smul hJ.contMDiff,
    ⟨fun x => imaginaryForms.smul_mem _ (hJ.isCarried.mem x), fun g x => by
      rw [hζ.smul, hJ.isCarried.smul, map_smul]⟩, ?_, fun x => ?_, ?_⟩
  · rw [h1, ← hJv]
    filter_upwards [SeibergWitten.coeFn_jetValue he J.1, hJ.ae_eq] with x h2 h3
    exact h2.trans (congrArg Prod.fst h3)
  · rw [deformationAdjointAt_smul he A (hexp.mdifferentiableAt (by simp))
      (hJ.contMDiff.mdifferentiableAt (by simp)), eq_neg_of_add_eq_zero_left (hw x)]
    simp only [hζ.frameDeriv_exp, neg_smul, Finset.sum_neg_distrib, mul_smul, ← Finset.smul_sum,
      smul_neg]
    abel
  · rw [h1]
    have := isOpenPosMeasure_frameVolume he
    have hs := ht.isTwistedSymbol_deformationSymbol
    have hJw : (fun x => (J.1.1 x).1) =ᵐ[frameVolume e] w :=
      hJ.ae_eq.mono fun x hx => congrArg Prod.fst hx
    have hw4 : MemLp w 4 (frameVolume e) := ⟨hJ.contMDiff.continuous.aestronglyMeasurable,
      (eLpNorm_congr_ae hJw).symm.trans_lt ((hS J.1).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top))⟩
    set B : M → FormSpace →L[ℝ] FormSpace := fun x => adjoint (deformationPotential he A x) -
      ∑ k, frameDivergence he k x • adjoint (deformationSymbol k) +
        adjoint (symbolAt e deformationSymbol ζ x)
    have hB : MemLp B ∞ (frameVolume e) := (MemLp.sub (E := FormSpace →L[ℝ] FormSpace)
      (memLp_top_adjoint hm) (memLp_top_divergence hN deformationSymbol)).add
        (memLp_top_adjoint (hζ.memLp_top he))
    set c := lpNorm B ∞ (frameVolume e)
    have hcl : IsClosed {x | ‖∑ k, (-adjoint (deformationSymbol k)) (frameDeriv e k w x)‖ ≤
        c * ‖w x‖} := isClosed_le (continuous_finsetSum _ fun k _ =>
      (-adjoint (deformationSymbol k)).continuous.comp (contMDiff_frameDeriv
        (contMDiffOn_univ.1 (he.contMDiffOn k)) hJ.contMDiff).continuous).norm
          (continuous_const.mul hJ.contMDiff.continuous.norm)
    have hdense := (frameVolume e).dense_of_ae ((ae_le_lpNorm_exponent_top hB).mono fun x hx =>
        show ‖∑ k, (-adjoint (deformationSymbol k)) (frameDeriv e k w x)‖ ≤ c * ‖w x‖ by
      have h2 : ∑ k, (-adjoint (deformationSymbol k)) (frameDeriv e k w x) = -B x (w x) := by
        have h3 : adjoint (symbolAt e deformationSymbol ζ x) (w x) =
            ∑ k, frameDeriv e k ζ x • adjoint (deformationSymbol k) (w x) := by
          simp [symbolAt]
        refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ (hw x))
        rw [← h3]
        exact (add_assoc _ _ _).symm
      rw [h2, norm_neg]
      exact (B x).le_of_opNorm_le hx _)
    refine htr.tendsto_cocompact_of_memLp he hτ.contMDiff.continuous hτ.isCompact_le
      hs.isDiracSymbol.adjoint hJ.contMDiff hw4 (R := 0) (B := c) fun x _ => ?_
    have h3 : x ∈ {x | ‖∑ k, (-adjoint (deformationSymbol k)) (frameDeriv e k w x)‖ ≤
        c * ‖w x‖} := hcl.closure_eq.subset (hdense x)
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ lpNorm_nonneg)
    nlinarith [norm_nonneg (w x)]

end IsWeightFunction

end FurtherProofs.PropertyP
