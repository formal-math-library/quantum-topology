/-
The cokernel of the deformation operator of the connection zero on spaces with circles.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleKernel
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.EndUnit
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.LineObstruction
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.EndDetection

/-!
# The cokernel on spaces with circles

On a space with circles the symbol of their direction carries the kernel of the deformation operator
of the connection zero to the cokernel.  So the forms in the cokernel are multiples of one
quaternion, too.  They are detected on an end by the perturbations by the holonomies along the
circles.

## Main result

* `FurtherProofs.PropertyP.IsCircleMotion.exists_orthogonal`: a form in the cokernel and a
  perturbation which detects it.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace} {p : Fin 4} {ℓ : ℝ} {γ γ' : Fin 2 → ℤˣ} {Ξ : ℝ → X → X}
  {h0 : IsConnection (𝓡 4) pairTwist (0 : Fin 4 → X → ℍ[ℝ])}
  {hm0 : MemLp (deformationPotential X.isLocalFrameOn 0) ∞ (frameVolume X.frame)}
  {J : TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn}

/-- **The symbol of a parallel field** carries the kernel to the cokernel. -/
theorem IsParallelField.inner_symbolJets_eq_zero (hp : IsParallelField X.isLocalFrameOn p)
    (hJ : deformationOperator X.isTwist h0 hm0 J = 0)
    (K : TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn) :
    ⟪twistedValue (twistForm pairTwist) imaginaryForms X.isLocalFrameOn (symbolJets p X.isTwist
      X.isTwist.isTwistedSymbol_deformationSymbol X.isLocalFrameOn J),
        deformationOperator X.isTwist h0 hm0 K⟫ = 0 := by
  obtain ⟨N, hN⟩ := X.exists_structureFunction_le
  have ht := X.isTwist
  have hs := ht.isTwistedSymbol_deformationSymbol
  have hB := ht.isTwistedField_deformationPotential (he := X.isLocalFrameOn) h0
  have hB' : IsTwistedField (fun x => ContinuousLinearMap.adjoint (deformationPotential
      X.isLocalFrameOn 0 x)) (twistForm pairTwist) imaginaryForms (twistForm pairTwist)
        imaginaryForms :=
    hB.adjoint_of_starProjection hs.source hs.target fun x v => by
      rw [starProjection_imaginaryForms, starProjection_imaginaryForms]
      exact deformationPotential_zero_mapForm X.isLocalFrameOn x imaginaryPart v
  have h1 := hp.isSplitField.coe_twistedAdjoint_symbolJets ht hs hN hm0 hB hB'.mem J
  have h2 : (twistedOperator ht hs X.isLocalFrameOn (twistedField (frameVolume X.frame) _ hm0 hB)
    J).1 = 0 := congrArg Subtype.val hJ
  have h3 := hp.isSplitField.inner_jetDeriv X.isExhaustion hs.isDiracSymbol hm0 J.1
  have h4 : diracOperator X.isLocalFrameOn deformationSymbol
      (fieldMulL (frameVolume X.frame) _ hm0) J.1 = 0 := by
    refine Eq.trans ?_ h2
    refine Eq.trans ?_ (coe_twistedOperator ht hs J).symm
    rw [diracOperator_eq_add (B := fieldMulL (frameVolume X.frame) _ hm0)]
    rfl
  rw [h4, inner_zero_right, eq_comm, sq_eq_zero_iff, norm_eq_zero] at h3
  rw [h2, h3, map_zero, smul_zero, sub_zero] at h1
  exact (Submodule.mem_orthogonal' _ _).1 ((mem_orthogonal_range_twistedOperator X.isExhaustion ht
    hs hN _).2 ⟨_, Subtype.ext h1, rfl⟩) _ ⟨K, rfl⟩

/-- **Forms in the cokernel are detected** by a perturbation by the holonomies along the circles on
an end. -/
theorem IsCircleMotion.exists_orthogonal
    (h : IsCircleMotion (𝓡 4) X.frame univ p ℓ γ Ξ) (hX : X.IsConnected)
    (hp : IsParallelField X.isLocalFrameOn p)
    (hγ : pairTwist γ' * pairTwist γ = -(pairTwist γ * pairTwist γ'))
    (hJ : deformationOperator X.isTwist h0 hm0 J = 0) (hJ0 : J ≠ 0) (k : Fin X.card) {t : ℝ}
    (h2 : 2 ≤ t) (hg : (X.ends k).step γ ≠ 0) :
    ∃ ψ : TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume X.frame),
      (∀ K, ⟪ψ, deformationOperator X.isTwist h0 hm0 K⟫ = 0) ∧
      ∃ (R : Perturbation (I := 𝓡 4) X.frame pairTwist) (hR : frameVolume X.frame R.support ≠ ⊤)
        (w : Fin 3 → (Fin 4 → ℝ) → ℝ), R.IsTorusTerm (X.ends k) (Icc (t - 1) (t + 1)) ∧
        (∀ A, R.toFun A = ((X.ends k).segments h2 hg).term pairTwist w
          (((X.ends k).segments h2 hg).holonomy pairTwist A)) ∧
            ⟪ψ, perturbationForm h0 hR⟫ ≠ 0 := by
  have := hX.preconnectedSpace_carrier
  have := hX.preconnectedSpace
  have : Nonempty (Fin X.card) := ⟨k⟩
  have ht := X.isTwist
  have hs := ht.isTwistedSymbol_deformationSymbol
  obtain ⟨v, hv, hv0⟩ := exists_deformationAt_eq_zero ht hJ
  have hc := h.eq_smul ht hp hγ X.isExhaustion hv hJ
  have hψ := hp.inner_symbolJets_eq_zero hJ
  set K := symbolJets p ht hs X.isLocalFrameOn J
  have hK : IsSmoothJet K fun x => deformationSymbol p (v x) :=
    hv.twistedJetMul ht (isBoundedField_const X.frame (deformationSymbol p)) (hs.isTwistedField p)
  refine ⟨_, hψ, by_contra fun hR => hJ0 ?_⟩
  push Not at hR
  -- the first component vanishes
  obtain ⟨N, hN⟩ := X.exists_structureFunction_le
  obtain ⟨C, hC⟩ := X.exists_isEmbedded
  have hE : energyDensity X.isLocalFrameOn 0 = 0 := funext fun x => by
    simp [energyDensity, curvature_zero]
  have hF : ∀ i, selfDualCurvature X.isLocalFrameOn 0 i = 0 := fun i => funext fun x => by
    simp [selfDualCurvature, selfDual, curvature_zero]
  obtain ⟨C₀, hgap⟩ := X.isEndSystem.exists_hasGap_of_integrable ht hasNoInvariants_pairTwist h0
    (he := X.isLocalFrameOn) (hE ▸ integrable_zero _ _ _) ⟨0, fun x _ i => by rw [hF]; rfl⟩
  have hsol : IsSolution X.isLocalFrameOn (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) 0 :=
    ⟨h0, fun i x => by rw [hF]; exact add_zero 0, hE ▸ integrable_zero _ _ _⟩
  have hlin : deformationOperator ht h0 hm0 =
      sliceDeriv (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) ht h0 hm0 hC
        X.denseRange_smoothJet 0 :=
    (isLinearization_deformationOperator ht h0 hm0).eq X.denseRange_smoothJet
      (isLinearization_sliceDeriv ht h0 hm0 hC X.denseRange_smoothJet)
  have h3 := ae_apply_zero_eq_zero ht h0 hm0 hC X.denseRange_smoothJet X.isExhaustion hN (R := 0)
    (fun i x => by simp) hgap hsol (hlin ▸ hψ)
  -- the form vanishes on a cube
  set φ := (X.ends k).segments h2 hg
  have hre : (pairTwist γ).re = 0 := Quaternion.re_eq_zero_of_mul_self (ht.mul_self_eq_neg_one hγ)
  have hanti := ht.anticommute (a := γ) (b := γ') (by rw [hγ, neg_neg])
  have h4 := φ.ae_eq_zero_of_integral_term ht X.isLocalFrameOn
    (h := fun j _ => pairTwist (![γ, γ', γ * γ'] j)) (fun j => contDiff_const)
    (fun q _ => linearIndependent_im_of_anticommutator (fun j => ht.norm_eq_one _) fun i j hij => by
      rw [hanti i j hij, neg_add_cancel, norm_zero]
      norm_num) hK.isCarried ((Lp.memLp _).ae_eq hK.coeFn_twistedValue)
    (by filter_upwards [h3, hK.coeFn_twistedValue] with x a1 a2 using a2 ▸ a1) fun j w hw => ?_
  · obtain ⟨Ψ, -, hΨ, -⟩ := φ.exists_partialDiffeomorph X.isLocalFrameOn
    have h5 := isDiracSymbol_deformationSymbol.ae_eq_zero_of_jet isOpen_univ isPreconnected_univ
      (contMDiff_deformationPotential X.isLocalFrameOn fun i => (h0 i).1).contMDiffOn (J := J.1) (by
        filter_upwards [coeFn_deformationOperator ht h0 hm0 J,
          Lp.ext_iff.1 (congrArg Subtype.val hJ), Lp.coeFn_zero FormSpace 2 (frameVolume X.frame)]
          with x a1 a2 a3 _ using a1.symm.trans (a2.trans a3)) (O := φ.coord '' φ.box)
      (hΨ ▸ Ψ.open_target) ⟨_, mem_univ _, mem_image_of_mem _
        (Metric.mem_ball_self (X.ends k).radius_pos)⟩ (by
        filter_upwards [h4, hv.ae_eq] with x a1 a2 hx
        rw [a2, ← isDiracSymbol_deformationSymbol.adjoint_apply_apply p (v x), a1 hx, map_zero])
    refine Subtype.ext (Subtype.ext (Lp.ext ?_))
    filter_upwards [h5, Lp.coeFn_zero (FormSpace × (Fin 4 → FormSpace)) 2 (frameVolume X.frame)]
      with x a1 a2 using (a1 (mem_univ x)).trans a2.symm
  rcases eq_or_ne j 0 with rfl | hj
  · -- the perturbations
    obtain ⟨R, hR1, hR2⟩ := (X.ends k).exists_isTorusTerm ht X.isLocalFrameOn h2 hg (w := w) hw
    have hR3 := hR1.support_ne_top X.isEndSystem.toIsTorusTime X.isLocalFrameOn isCompact_Icc
      (fun s hs => (by linarith [hs.1] : (0 : ℝ) < s)) subset_rfl
    have a1 := hR R hR3 w hR1 hR2
    rw [inner_perturbationForm, hR2] at a1
    have a2 : (fun _ => pairTwist (![γ, γ', γ * γ'] 0)) = (-1 : ℝ) • φ.holonomy pairTwist 0 :=
      funext fun q => by
        rw [Pi.smul_apply, φ.holonomy_zero, neg_one_smul]
        exact (neg_eq_iff_eq_neg.2 (Quaternion.star_eq_neg.2 hre)).symm
    simp only [a2, PathFamily.term_smul, selfDualForm_smul, inner_smul_right, integral_const_mul]
    refine mul_eq_zero_of_right _ (Eq.trans (integral_congr_ae ?_) a1)
    filter_upwards [hK.coeFn_twistedValue] with x hx
    rw [hx]
  · -- the other quaternions are orthogonal to the form
    have a1 : ⟪pairTwist (![γ, γ', γ * γ'] j), pairTwist γ⟫ = 0 := by
      have a1 := congrArg QuaternionAlgebra.re (hanti j 0 hj)
      have a2 : (pairTwist γ * pairTwist (![γ, γ', γ * γ'] j)).re =
        (pairTwist (![γ, γ', γ * γ'] j) * pairTwist γ).re := re_mul_comm _ _
      rw [Quaternion.re_neg] at a1
      rw [Quaternion.inner_def, Quaternion.star_eq_neg.2 hre, mul_neg, Quaternion.re_neg]
      have a3 : (pairTwist (![γ, γ', γ * γ'] j) * pairTwist γ).re =
        -(pairTwist γ * pairTwist (![γ, γ', γ * γ'] j)).re := a1
      linarith
    have a2 : ∀ x, deformationSymbol p (v x) =
        mapForm (lineMap (pairTwist γ) (pairTwist γ)) (deformationSymbol p (v x)) := fun x => by
      rw [← deformationSymbol_mapForm]
      congr 1
      ext i : 1
      exact hc x i
    have a3 : ∀ x, ⟪selfDualForm (fun i => φ.push fun q =>
        w i q • pairTwist (![γ, γ', γ * γ'] j)) x, deformationSymbol p (v x)⟫ = 0 := fun x => by
      rw [a2, PiLp.inner_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [mapForm_apply, lineMap_apply, inner_smul_right]
      refine mul_eq_zero_of_right _ (Fin.cases (inner_zero_left _) (fun i => ?_) i)
      show ⟪φ.push _ x, pairTwist γ⟫ = 0
      by_cases hx : x ∈ φ.coord '' φ.box
      · obtain ⟨q, hq, rfl⟩ := hx
        rw [φ.push_coord _ hq, real_inner_smul_left, a1, mul_zero]
      · rw [φ.push_eq_zero _ hx, inner_zero_left]
    have a4 := ht.integral_inner_twistAverage ht.isIsometricAction_twistForm hK.isCarried
      (f := selfDualForm fun i => φ.push fun q => w i q • pairTwist (![γ, γ', γ * γ'] j)) (by
        simp only [a3]
        exact integrable_zero _ _ _)
    rw [← PathFamily.selfDualForm_term ht] at a4
    simp only [a3, integral_zero] at a4
    exact (integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)).trans a4

end FurtherProofs.PropertyP
