/-
The deformation operator at the connection zero on spaces with circles.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Analysis
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Finite
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleBound
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Rigidity
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Solution
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.SplitIndex

/-!
# The kernel on spaces with circles

On a space with circles the forms in the kernel of the deformation operator of the connection zero
are constant along the circles.  Therefore they commute with the quaternion of the half turn round
the circles, and all their multiples are flat connections.  Small multiples are not equivalent.  So
the kernel vanishes if the flat connections near the connection zero make finitely many classes.

## Main results

* `FurtherProofs.PropertyP.exists_deformationAt_eq_zero`: forms in the kernel of the deformation
  operator are smooth.
* `FurtherProofs.PropertyP.IsCircleMotion.exists_flat`: lines of flat connections.
* `FurtherProofs.PropertyP.IsCircleMotion.injective_deformationOperator`: the kernel vanishes.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Module
open ContinuousLinearMap (IsFredholm)
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {p : Fin 4}
  {ℓ : ℝ} {g g' : G} {Θ : ℝ → M → M} {τ : M → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [Fintype G] in
/-- Quaternions of a twist which anticommute with another one have square `-1`. -/
theorem IsTwist.mul_self_eq_neg_one (ht : IsTwist e q) (hg : q g' * q g = -(q g * q g')) :
    q g * q g = -1 := by
  have h1 : q g' * q g * (q g')⁻¹ = -q g := by
    rw [hg, neg_mul, mul_assoc, mul_inv_cancel₀ (ht.ne_zero g'), mul_one]
  have h2 : (q g).re = -(q g).re := by
    rw [← Quaternion.re_neg, ← h1, re_mul_comm, ← mul_assoc, inv_mul_cancel₀ (ht.ne_zero g'),
      one_mul]
  have h3 := Quaternion.self_mul_star (q g)
  rwa [Quaternion.star_eq_neg.2 (by linarith), Quaternion.normSq_eq_norm_mul_self,
    ht.norm_eq_one, mul_one, Quaternion.coe_one, mul_neg, neg_eq_iff_eq_neg] at h3

/-- Forms in the kernel of the operator at the connection zero are smooth. -/
theorem exists_deformationAt_eq_zero (ht : IsTwist e q) {A : Fin 4 → M → ℍ[ℝ]}
    {hA : IsConnection I q A} {hm : MemLp (deformationPotential he A) ∞ (frameVolume e)}
    {J : TwistedJets (twistForm q) imaginaryForms he} (hJ : deformationOperator ht hA hm J = 0) :
    ∃ w, IsSmoothJet J w ∧ ∀ x, deformationAt he A w x = 0 := by
  have := isOpenPosMeasure_frameVolume he
  have h1 : ∀ᵐ x ∂frameVolume e, ∑ k, deformationSymbol k ((J.1.1 x).2 k) +
      deformationPotential he A x (J.1.1 x).1 = 0 := by
    filter_upwards [coeFn_deformationOperator ht hA hm J, Lp.ext_iff.1 (congrArg Subtype.val hJ),
      Lp.coeFn_zero FormSpace 2 (frameVolume e)] with x a1 a2 a3
    exact a1.symm.trans (a2.trans a3)
  obtain ⟨w, hw, hJw⟩ := isDiracSymbol_deformationSymbol.exists_contMDiffOn_of_jet isOpen_univ
    (contMDiff_deformationPotential he fun i => (hA i).1).contMDiffOn (h1.mono fun x hx _ => hx)
  have hs := isSmoothJet_of_ae_eq ht (J := J) (contMDiffOn_univ.1 hw)
    (hJw.mono fun x hx => congrArg Prod.fst (hx (mem_univ x)))
  refine ⟨w, hs, congrFun (((continuous_deformationAt (fun i => (hA i).1.continuous)
    hs.contMDiff).1.ae_eq_iff_eq (frameVolume e) continuous_const).1 ?_)⟩
  filter_upwards [h1, hs.ae_eq] with x a1 a2
  rwa [a2] at a1

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Fintype G] in
/-- A motion round circles on the whole space. -/
theorem IsCircleMotion.isTranslation (h : IsCircleMotion I e univ p ℓ g Θ) :
    IsTranslation e p ℓ g Θ where
  continuous := by
    have h1 := h.contMDiffOn.continuousOn
    rwa [univ_prod_univ, continuousOn_univ] at h1
  isMIntegralCurve x s := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s => Θ s x := by
      have h1 := h.contMDiffOn
      rw [univ_prod_univ, contMDiffOn_univ] at h1
      exact h1.comp (contMDiff_id.prodMk contMDiff_const)
    have h2 := (h1.mdifferentiable (by simp) s).hasMFDerivAt
    have h3 : mfderiv 𝓘(ℝ, ℝ) I (fun s => Θ s x) s =
        (1 : ℝ →L[ℝ] ℝ).smulRight (ℓ • e p (Θ s x)) :=
      ContinuousLinearMap.ext_ring ((h.mfderiv_eq s x (mem_univ x)).trans (one_smul ℝ _).symm)
    rwa [h3] at h2
  zero x := h.zero x (mem_univ x)
  one x := h.one x (mem_univ x)
  measurePreserving s := by simpa using h.measurePreserving s

/-- **Forms in the kernel** on a space with circles are multiples of one quaternion. -/
theorem IsCircleMotion.eq_smul (h : IsCircleMotion I e univ p ℓ g Θ) (ht : IsTwist e q)
    (hp : IsParallelField he p) (hg : q g' * q g = -(q g * q g')) (hτ : IsExhaustion e τ)
    {h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ])}
    {hm : MemLp (deformationPotential he 0) ∞ (frameVolume e)}
    {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace} (hw : IsSmoothJet J w)
    (hJ : deformationOperator ht h0 hm J = 0) (x : M) (i : Fin 4) :
    w x i = ⟪q g, w x i⟫ • q g := by
  have := isOpenPosMeasure_frameVolume he
  -- the derivative along the circles vanishes
  have h1 : ∀ x, frameDeriv e p w x = 0 := by
    have h1 := hp.isSplitField.norm_jetDeriv_le hτ isDiracSymbol_deformationSymbol hm J.1
    have h2 : diracOperator he deformationSymbol (fieldMulL (frameVolume e) _ hm) J.1 =
        (deformationOperator ht h0 hm J).1 := by
      refine Eq.trans ?_ (coe_twistedOperator ht ht.isTwistedSymbol_deformationSymbol J).symm
      rw [diracOperator_eq_add (B := fieldMulL (frameVolume e) _ hm)]
      rfl
    rw [h2, hJ] at h1
    have h3 : jetDeriv he FormSpace p J.1 = 0 := norm_le_zero_iff.1 (h1.trans_eq norm_zero)
    refine congrFun (((contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn p))
      hw.contMDiff).continuous.ae_eq_iff_eq (frameVolume e) continuous_const).1 ?_)
    filter_upwards [coeFn_jetDeriv (he := he) p J.1, hw.ae_eq, Lp.ext_iff.1 h3,
      Lp.coeFn_zero FormSpace 2 (frameVolume e)] with x a1 a2 a3 a4
    rw [a2] at a1
    exact a1.symm.trans (a3.trans a4)
  have h2 : w (g • x) = w x := by
    have h2 := is_const_of_deriv_eq_zero (f := fun s => w (Θ s x))
      (fun s => (h.isTranslation.hasDerivAt_comp
        (hw.contMDiff.mdifferentiable (by simp)) x s).differentiableAt) (fun s => by
        rw [(h.isTranslation.hasDerivAt_comp (hw.contMDiff.mdifferentiable (by simp)) x s).deriv,
          h1, smul_zero]) 1 0
    simpa only [h.one x (mem_univ x), h.zero x (mem_univ x)] using h2
  -- so the values commute with the quaternion
  have h3 : q g * w x i = w x i * q g := by
    have h3 := congrArg (fun a : FormSpace => a i) ((hw.isCarried.smul g x).symm.trans h2)
    exact (mul_inv_eq_iff_eq_mul₀ (ht.ne_zero g)).1 h3
  have h4 := ht.mul_self_eq_neg_one hg
  have h5 : offLine (q g) (w x i) = 0 := by
    rw [offLine_apply, h3, mul_assoc, h4, mul_neg_one, add_neg_cancel, smul_zero]
  rwa [offLine_eq h4 (hw.isCarried.mem x i), sub_eq_zero] at h5

/-! ### Twisted spaces -/

variable {X : TwistedSpace} {γ γ' : Fin 2 → ℤˣ} {Ξ : ℝ → X → X}
  {h0 : IsConnection (𝓡 4) pairTwist (0 : Fin 4 → X → ℍ[ℝ])}
  {hm0 : MemLp (deformationPotential X.isLocalFrameOn 0) ∞ (frameVolume X.frame)}
  {J : TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn}

/-- **Forms in the kernel give lines of flat connections** on a space with circles. -/
theorem IsCircleMotion.exists_flat (h : IsCircleMotion (𝓡 4) X.frame univ p ℓ γ Ξ)
    (hp : IsParallelField X.isLocalFrameOn p)
    (hγ : pairTwist γ' * pairTwist γ = -(pairTwist γ * pairTwist γ'))
    (hJ : deformationOperator X.isTwist h0 hm0 J = 0) :
    ∃ w, IsSmoothJet J w ∧ IsCoclosed X.frame pairTwist 0 w ∧
      (∀ x i, w x i = ⟪pairTwist γ, w x i⟫ • pairTwist γ) ∧ ∀ t : ℝ,
        IsNear X.frame (components (t • w)) 0 ∧
          ∀ i j x, curvature X.isLocalFrameOn (components (t • w)) i j x = 0 := by
  obtain ⟨w, hw, hw0⟩ := exists_deformationAt_eq_zero X.isTwist hJ
  have hc := h.eq_smul X.isTwist hp hγ X.isExhaustion hw hJ
  obtain ⟨N, hN⟩ := X.exists_structureFunction_le
  obtain ⟨C, hC⟩ := X.exists_isEmbedded
  refine ⟨w, hw, fun φ hφ => ?_, hc, fun t => ?_⟩
  · refine Eq.trans (integral_congr_ae ?_) (isCoclosed_of_divergence_eq_zero h0 (J := J.1) ?_ φ hφ)
    · filter_upwards [hw.ae_eq] with x hx
      rw [hx]
    · filter_upwards [hw.ae_eq] with x hx
      rw [hx]
      exact congrArg (fun a : FormSpace => a 0) (hw0 x)
  have ht := hw.smul t
  have h1 : ∀ x, sliceEquation X.isLocalFrameOn (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) 0
      (t • w) x = 0 := fun x => by
    have h1 : ∀ i j, ⁅(t • w) x i, (t • w) x j⁆ = 0 := fun i j => by
      have h1 : ∀ i, (t • w) x i = (t * ⟪pairTwist γ, w x i⟫) • pairTwist γ := fun i => by
        rw [mul_smul, ← hc]
        rfl
      rw [h1, h1, Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (t * _), sub_self]
    have h2 : formBracket ((t • w) x) ((t • w) x) = 0 := by
      ext i : 1
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [formBracket_apply_zero, h1, Finset.sum_const_zero, PiLp.zero_apply]
      · simp only [formBracket_apply_succ, selfDual, h1, sub_self, add_zero, PiLp.zero_apply]
    have h3 : deformationAt X.isLocalFrameOn 0 (t • w) x = 0 := by
      obtain ⟨v, hv, hv0⟩ := exists_deformationAt_eq_zero X.isTwist
        (hA := h0) (hm := hm0) (J := t • J) (by rw [map_smul, hJ, smul_zero])
      rw [ht.eq hv]
      exact hv0 x
    have h4 : sliceEquation X.isLocalFrameOn (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) 0 0
        x = 0 := by
      have h4 : selfDualCurvature X.isLocalFrameOn 0 = 0 := by
        funext i x
        simp [selfDualCurvature, selfDual, curvature_zero]
      rw [sliceEquation_zero, h4, zero_add]
      exact selfDualForm_zero x
    have h5 : variation (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) 0 (t • w) x = 0 := by
      refine Eq.trans ?_ (selfDualForm_zero x)
      exact congrArg (selfDualForm · x) (sub_self (0 : Fin 3 → X → ℍ[ℝ]))
    rw [sliceEquation_eq h0 ht.contMDiff, h2, h4, h5, smul_zero, add_zero, add_zero, zero_add]
    exact h3
  have h2 : ∃ K, ∀ x, ‖(t • w) x‖ ≤ K :=
    (X.isEndSystem.hasTranslations X.isLocalFrameOn).exists_norm_le_of_sliceEquation
      X.isEndSystem.contMDiff.continuous X.isEndSystem.isCompact_le h0 (R := 0) (K := 64 * N)
      (L := 0) (fun x _ => ?_) (fun x _ => ?_) ht.contMDiff ht.isConnection
      ⟨ht.contMDiff.continuous.aestronglyMeasurable, (ht.eLpNorm_le hC).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top)⟩ fun x _ => h1 x
  · have h3 : IsNear X.frame (components (t • w)) 0 := by
      have h3 : toForm (components (t • w) - 0) = t • w := by
        rw [sub_zero]
        rfl
      refine ⟨?_, by rwa [h3]⟩
      rw [h3]
      refine ((ContinuousLinearMap.fst ℝ FormSpace _).comp_memLp' (Lp.memLp (t • J).1.1)).ae_eq ?_
      filter_upwards [ht.ae_eq] with x hx
      exact congrArg Prod.fst hx
    have h4 := ht.integrable_energyDensity_add h0 (by
      have h4 : energyDensity X.isLocalFrameOn 0 = 0 := funext fun x => by
        simp [energyDensity, curvature_zero]
      exact h4 ▸ integrable_zero _ _ _) hN (K := 0) (fun i x => by simp) hC
    rw [zero_add] at h4
    have h5 : IsSolution X.isLocalFrameOn (0 : Perturbation (I := 𝓡 4) X.frame pairTwist)
        (components (t • w)) := ⟨ht.isConnection, fun i x => by
      have h5 := congrArg (fun a : FormSpace => a i.succ) (h1 x)
      rw [← zero_add (components (t • w))]
      exact h5, h4⟩
    exact ⟨h3, h5.curvature_eq_zero X.isExhaustion h0 (curvature_zero _) h3⟩
  · exact (norm_deformationPotential_le (hN x) (K := 0) fun i => by simp).trans_eq (by ring)
  · have h3 : selfDualCurvature X.isLocalFrameOn 0 = 0 := by
      funext i x
      simp [selfDualCurvature, selfDual, curvature_zero]
    rw [h3, selfDualForm_zero, norm_zero]

/-- **The kernel vanishes** if the flat connections whose values are multiples of one quaternion and
whose multiples are near the connection zero make finitely many classes. -/
theorem IsCircleMotion.injective_deformationOperator
    (h : IsCircleMotion (𝓡 4) X.frame univ p ℓ γ Ξ) (hX : X.IsConnected)
    (hp : IsParallelField X.isLocalFrameOn p)
    (hγ : pairTwist γ' * pairTwist γ = -(pairTwist γ * pairTwist γ')) {κ : Type*} [Finite κ]
    {B : κ → Fin 4 → X → ℍ[ℝ]} (hB : ∀ A : Fin 4 → X → ℍ[ℝ],
      (∀ t : ℝ, IsConnection (𝓡 4) pairTwist (t • A) ∧ IsNear X.frame (t • A) 0 ∧
        ∀ i j x, curvature X.isLocalFrameOn (t • A) i j x = 0) →
      (∀ i x, A i x = ⟪pairTwist γ, A i x⟫ • pairTwist γ) →
        ∃ k, IsGaugeEquivalent X.frame pairTwist A (B k)) :
    Function.Injective (deformationOperator X.isTwist h0 hm0) := by
  have : Nonempty (Fin X.card) := ⟨0, hX.1⟩
  have := hX.preconnectedSpace
  refine (injective_iff_map_eq_zero _).2 fun J hJ => ?_
  obtain ⟨w, hw, hwc, hwq, hwF⟩ := h.exists_flat hp hγ hJ
  -- small multiples of the form are not equivalent
  obtain ⟨S, hS⟩ := X.isEndSystem.exists_isSobolevPiece_univ X.isLocalFrameOn
  obtain ⟨C₀, hgap⟩ := X.isEndSystem.exists_hasGap_of_integrable X.isTwist hasNoInvariants_pairTwist
    h0 (he := X.isLocalFrameOn) (by
      have h4 : energyDensity X.isLocalFrameOn 0 = 0 := funext fun x => by
        simp [energyDensity, curvature_zero]
      exact h4 ▸ integrable_zero _ _ _) ⟨0, fun x _ i => by
        simp [selfDualCurvature, selfDual, curvature_zero]⟩
  obtain ⟨D, hD⟩ := X.isEndSystem.exists_frameVolume_le X.isLocalFrameOn
  obtain ⟨χ, hχ⟩ := X.isExhaustion.exists_isSlowCutoff X.isEndSystem.smul hD
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ f, IsTwistedTest (𝓡 4) pairTwist f →
      eLpNorm f 4 (frameVolume X.frame) ≤
        C * eLpNorm (covForm X.frame 0 f) 2 (frameVolume X.frame) :=
    ⟨_, fun f hf => hgap.eLpNorm_four_le hS h0 hf⟩
  obtain ⟨C', hC'⟩ := X.exists_isEmbedded
  obtain ⟨L, hL⟩ := ENNReal.canLift.prf (eLpNorm w 4 (frameVolume X.frame))
    ((hw.eLpNorm_le hC').trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top)).ne
  set δ : ℝ≥0 := (4 * C * L + 1)⁻¹
  have hδ : 0 < δ := by positivity
  have h4 : ∀ t ∈ Ioo (0 : ℝ) δ, eLpNorm (t • w) 4 (frameVolume X.frame) ≤ (δ * L : ℝ≥0) :=
      fun t ht => by
    rw [eLpNorm_const_smul, ← hL, ENNReal.coe_mul]
    refine mul_le_mul' ?_ le_rfl
    rw [Real.enorm_of_nonneg ht.1.le]
    exact ENNReal.ofReal_le_of_le_toReal ht.2.le
  have h5 : ∀ t : ℝ, IsConnection (𝓡 4) pairTwist (components (t • w)) := fun t =>
    (hw.smul t).isConnection
  choose k hk using fun t : ℝ => hB (components (t • w)) (fun s => by
    rw [show s • components (t • w) = components ((s * t) • w) by rw [mul_smul]; rfl]
    exact ⟨h5 _, hwF _⟩) fun i x => by
    rw [components, Pi.smul_apply, PiLp.smul_apply, hwq, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, X.isTwist.norm_eq_one, one_pow, mul_one, smul_smul]
  have : Infinite (Ioo (0 : ℝ) δ) := (Ioo_infinite (NNReal.coe_pos.2 hδ)).to_subtype
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩, hst, hk'⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun t : Ioo (0 : ℝ) δ => k t
  have h6 : ∀ t : ℝ, toForm (components (t • w) - 0) = t • w := fun t => by
    rw [sub_zero]
    rfl
  have h7 : ∀ t : ℝ, IsCoclosed X.frame pairTwist 0 (t • w) := fun t φ hφ => by
    simp only [Pi.smul_apply, real_inner_smul_left, integral_const_mul, hwc φ hφ, mul_zero]
  have h8 : ∀ t : ℝ, (fun i x => (0 : Fin 4 → X → ℍ[ℝ]) i x + (t • w) x i) = components (t • w) :=
    fun t => funext fun i => funext fun x => zero_add _
  have h9 : s • w = t • w := by
    refine eq_of_isGaugeEquivalent X.isLocalFrameOn X.isTwist hχ (A := 0)
      (fun i => continuous_const) hC (fun x => (hw.smul s).isCarried.mem x)
      (fun x => (hw.smul t).isCarried.mem x) (h6 s ▸ (hwF s).1.memLp_two)
      (h6 t ▸ (hwF t).1.memLp_two) (h7 s) (h7 t) ?_ ?_
    · refine (mul_le_mul' le_rfl (add_le_add (h4 s hs) (h4 t ht))).trans ?_
      have h9 : 2 * C * (δ * L + δ * L) ≤ 1 := by
        rw [show 2 * C * (δ * L + δ * L) = 4 * C * L / (4 * C * L + 1) by
          rw [div_eq_mul_inv]
          ring]
        exact div_le_one_of_le₀ (le_add_of_nonneg_right zero_le) zero_le
      exact_mod_cast h9
    · rw [h8, h8]
      refine (hk s).trans ?_
      rw [show k s = k t from hk']
      exact (hk t).symm
  have h10 : w = 0 := by
    have h10 : (s - t) • w = 0 := by rw [sub_smul, h9, sub_self]
    exact (smul_eq_zero.1 h10).resolve_left (sub_ne_zero.2 fun h => hst (Subtype.ext h))
  exact hw.jet_eq (h10 ▸ .zero _ _ _)

end FurtherProofs.PropertyP
