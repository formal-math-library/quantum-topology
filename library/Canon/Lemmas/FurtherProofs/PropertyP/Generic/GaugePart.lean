/-
The gauge part of the cokernel of the linearised equation of anti-self-duality.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.GaugeDirection
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.CovariantProjection
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Divergence

/-!
# The gauge part of the cokernel

At a solution the linearised equation maps gauge directions `d_A ξ` to functions.  So the first
component of a form which is orthogonal to its range is orthogonal to all `d_A^* d_A ξ`, and it
vanishes if the covariant derivative bounds functions.

## Main results

* `FurtherProofs.PropertyP.exists_comp_eq_of_norm_le`: operators which factor through another one.
* `FurtherProofs.PropertyP.exists_twistedValue_eq_of_orthogonal`: the cokernel consists of forms
  of class `L²_1`.
* `FurtherProofs.PropertyP.ae_apply_zero_eq_zero`: the first component vanishes.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion RealInnerProductSpace
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- **An operator which is bounded in terms of another one factors through it.** -/
theorem exists_comp_eq_of_norm_le {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] (S : X →L[ℝ] Y)
    (T : X →L[ℝ] Z) {C : ℝ} (h : ∀ x, ‖T x‖ ≤ C * ‖S x‖) : ∃ B : Y →L[ℝ] Z, ∀ x, B (S x) = T x := by
  set K := (LinearMap.range S.toLinearMap).topologicalClosure
  have hK : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hmem : ∀ x, S x ∈ K := fun x => Submodule.le_topologicalClosure _ ⟨x, rfl⟩
  set e : X →L[ℝ] K := S.codRestrict K hmem
  have he : DenseRange e := by
    rintro ⟨y, hy⟩
    rw [closure_subtype]
    refine closure_mono ?_ hy
    rintro _ ⟨x, rfl⟩
    exact ⟨e x, ⟨x, rfl⟩, rfl⟩
  set E : K →L[ℝ] Z := T.toLinearMap.extendOfNorm e.toLinearMap
  have hE : ∀ x, E (e x) = T x := LinearMap.extendOfNorm_eq he ⟨C, h⟩
  refine ⟨E ∘L K.orthogonalProjectionOnto, fun x => ?_⟩
  refine Eq.trans (congrArg E ?_) (hE x)
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (e x)

/-- The value as one component of a form, and zero in the others. -/
private def placed (i : Fin 4) : ℍ[ℝ] →L[ℝ] FormSpace :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℍ[ℝ]) i

private theorem placed_apply (i j : Fin 4) (v : ℍ[ℝ]) : placed i v j = if j = i then v else 0 := by
  simp [placed]

private theorem inner_placed (i : Fin 4) (a : FormSpace) (v : ℍ[ℝ]) :
    ⟪a, placed i v⟫ = ⟪a i, v⟫ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · rw [placed_apply, if_pos rfl]
  · intro j _ hj
    rw [placed_apply, if_neg hj, inner_zero_right]
  · simp

/-- The first component of a form. -/
private def first : FormSpace →L[ℝ] ℍ[ℝ] := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0

/-- The form with the components `[A i, v]`, for the first component `v` of a form. -/
private def firstBracket {M : Type*} (A : Fin 4 → M → ℍ[ℝ]) (x : M) : FormSpace →L[ℝ] FormSpace :=
  ∑ i, placed i ∘L (ContinuousLinearMap.mul ℝ ℍ[ℝ] (A i x) -
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (A i x)) ∘L first

private theorem firstBracket_apply {M : Type*} (A : Fin 4 → M → ℍ[ℝ]) (x : M) (v : FormSpace)
    (i : Fin 4) : firstBracket A x v i = ⁅A i x, v 0⁆ := by
  simp [firstBracket, placed_apply, first, Ring.lie_def, Finset.sum_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {A : Fin 4 → M → ℍ[ℝ]} {R : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The first component of a twisted form with compact support is a test function. -/
theorem isTwistedTest_components [T2Space M] {v : M → FormSpace}
    (hv : ContMDiff I 𝓘(ℝ, FormSpace) ∞ v) (hvc : HasCompactSupport v)
    (hvr : IsCarried (twistForm q) imaginaryForms v) : IsTwistedTest I q (components v 0) where
  contMDiff := first.contDiff.comp_contMDiff hv
  hasCompactSupport := HasCompactSupport.intro hvc fun x hx => by
    rw [components, image_eq_zero_of_notMem_tsupport hx]
    rfl
  re_eq_zero x := hvr.mem x 0
  isTwisted g x := congrArg (fun a : FormSpace => a 0) (hvr.smul g x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ChartedSpace H M]
  [IsManifold I ∞ M] in
private theorem memLp_firstBracket {μ : Measure M} (hA : ∀ i, Continuous (A i))
    (hR : ∀ i x, ‖A i x‖ ≤ R) : MemLp (firstBracket A) ∞ μ := by
  have hc : Continuous (firstBracket A) := by
    refine continuous_finsetSum _ fun i _ => ?_
    have := hA i
    fun_prop
  refine memLp_top_of_bound (E := FormSpace →L[ℝ] FormSpace) hc.aestronglyMeasurable (8 * |R|)
    (ae_of_all _ fun x => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_)
  have h1 : ∀ i, ‖firstBracket A x v i‖ ≤ 2 * (|R| * ‖v‖) := fun i => by
    have h2 := mul_le_mul ((hR i x).trans (le_abs_self R)) (PiLp.norm_apply_le v 0)
      (norm_nonneg _) (abs_nonneg R)
    have h3 := norm_sub_le (A i x * v 0) (v 0 * A i x)
    rw [norm_mul, norm_mul, mul_comm ‖v 0‖] at h3
    rw [firstBracket_apply, Ring.lie_def]
    linarith
  refine (norm_le_sum_norm _).trans ((Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

variable [BoundarylessManifold I M]

/-- The covariant derivative of the first component of a form of class `L²_1`. -/
private def firstDeriv (he : IsLocalFrameOn I E ∞ e univ)
    (hm : MemLp (firstBracket A) ∞ (frameVolume e)) :
    ↥(frameSobolevJets FormSpace he) →L[ℝ] Lp FormSpace 2 (frameVolume e) :=
  diracOperator he (fun i => placed i ∘L first) (fieldMulL (frameVolume e) _ hm)

private theorem coeFn_firstDeriv (hm : MemLp (firstBracket A) ∞ (frameVolume e))
    {J : ↥(frameSobolevJets FormSpace he)} {w : M → FormSpace}
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w)
    (hJ : ∀ᵐ x ∂frameVolume e, J.1 x = (w x, fun i => frameDeriv e i w x)) :
    firstDeriv he hm J =ᵐ[frameVolume e] covForm e A (components w 0) := by
  rw [firstDeriv, diracOperator_eq_add]
  filter_upwards [hJ, Lp.coeFn_add (diracOperator he (fun i => placed i ∘L first) 0 J)
      (fieldMulL (frameVolume e) _ hm (SeibergWitten.jetValue he FormSpace J)),
    coeFn_diracOperator_zero (γ := fun i => placed i ∘L first) J,
    coeFn_fieldMulL hm (SeibergWitten.jetValue he FormSpace J),
    SeibergWitten.coeFn_jetValue he J] with x h1 h2 h3 h4 h5
  rw [h2, Pi.add_apply, h3, h4, h5, h1]
  ext i : 1
  have h6 := frameDeriv_clm_apply e i first (hw.mdifferentiableAt (x := x) (by simp))
  rw [covForm_apply, PiLp.add_apply, firstBracket_apply]
  refine congrArg (· + _) (Eq.trans ?_ h6.symm)
  simp [placed_apply]

variable [SigmaCompactSpace M] [T2Space M] [Fintype G] {P : Perturbation (I := I) e q} {C : ℝ≥0}
  (ht : IsTwist e q) (hA : IsConnection I q A)
  (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

/-- **The linearised equation as an operator with a bounded part of order zero.** -/
theorem exists_twistedOperator_eq :
    ∃ B : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e),
      (∀ J, B (twistedValue (twistForm q) imaginaryForms he J) =
        perturbationDeriv P hA hC ht hd 0 J) ∧
      sliceDeriv P ht hA hm hC hd 0 = twistedOperator ht ht.isTwistedSymbol_deformationSymbol he
        (twistedField (frameVolume e) _ hm (ht.isTwistedField_deformationPotential hA) + B) := by
  obtain ⟨B, hB⟩ := exists_comp_eq_of_norm_le (twistedValue (twistForm q) imaginaryForms he)
    (perturbationDeriv P hA hC ht hd 0) (norm_perturbationDeriv_apply_le hA hC ht hd 0)
  refine ⟨B, hB, ContinuousLinearMap.ext fun J => ?_⟩
  set F := twistedField (frameVolume e) _ hm (ht.isTwistedField_deformationPotential hA)
  have h1 : sliceDeriv P ht hA hm hC hd 0 J =
      deformationOperator ht hA hm J + perturbationDeriv P hA hC ht hd 0 J := by
    simp [sliceDeriv]
  rw [h1, ← hB]
  have h2 := coe_twistedOperator (b := F) ht ht.isTwistedSymbol_deformationSymbol J
  have h3 := coe_twistedOperator (b := F + B) ht ht.isTwistedSymbol_deformationSymbol J
  refine Subtype.ext (Eq.trans ?_ h3.symm)
  exact (congrArg (· + (B (twistedValue _ _ he J)).1) h2).trans (add_assoc _ _ _)

/-- **The cokernel of the linearised equation** consists of forms of class `L²_1`. -/
theorem exists_twistedValue_eq_of_orthogonal {τ : M → ℝ} (hτ : IsExhaustion e τ) {N : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    {w : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hw : ∀ K, ⟪w, sliceDeriv P ht hA hm hC hd 0 K⟫ = 0) :
    ∃ K, twistedValue (twistForm q) imaginaryForms he K = w := by
  obtain ⟨B, -, hB⟩ := exists_twistedOperator_eq (P := P) ht hA hm hC hd
  obtain ⟨K, -, hK⟩ := (mem_orthogonal_range_twistedOperator (he := he) hτ ht
    ht.isTwistedSymbol_deformationSymbol hN w).1 ((Submodule.mem_orthogonal' _ w).2 (by
      rintro _ ⟨K, rfl⟩
      have h1 := hw K
      rwa [hB] at h1))
  exact ⟨K, hK⟩

/-- Smooth twisted forms with compact support have jets. -/
theorem exists_isSmoothJet (ht : IsTwist e q) {w : M → FormSpace}
    (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w) (hwc : HasCompactSupport w)
    (hwr : IsCarried (twistForm q) imaginaryForms w) :
    ∃ J : TwistedJets (twistForm q) imaginaryForms he, IsSmoothJet J w := by
  obtain ⟨J, hJ⟩ := exists_jet_of_hasCompactSupport he hw hwc
  have h1 : J ∈ twistedJets (twistForm q) imaginaryForms he :=
    (mem_twistedJets_iff ht ht.isIsometricAction_twistForm J).2 ⟨w, by
      filter_upwards [hJ, SeibergWitten.coeFn_jetValue he J] with x h1 h2
      rw [h2, h1], hwr⟩
  exact ⟨⟨J, h1⟩, hw, hwr, hJ⟩

/-- **The linearised equation in gauge directions**: only the divergence is left. -/
theorem exists_gaugeJet (hsol : IsSolution he P A) {φ : M → ℍ[ℝ]} (hφ : IsTwistedTest I q φ) :
    ∃ L : TwistedJets (twistForm q) imaginaryForms he, IsSmoothJet L (covForm e A φ) ∧
      ∀ᵐ x ∂frameVolume e, (sliceDeriv P ht hA hm hC hd 0 L).1 x =
        placed 0 ((∑ k, deformationSymbol k ((L.1.1 x).2 k) +
          deformationPotential he A x (L.1.1 x).1) 0) := by
  have ha : IsConnection I q (covDeriv e A φ) :=
    hA.covDeriv ht he hφ.contMDiff hφ.re_eq_zero hφ.isTwisted
  obtain ⟨L, hL⟩ := exists_isSmoothJet (he := he) ht (w := covForm e A φ)
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.comp_contMDiff
      (contMDiff_pi_space.2 fun i => (ha i).1)) (hasCompactSupport_covForm A hφ.hasCompactSupport)
    (hφ.isCarried_covForm ht fun i => (hA i).2.2)
  refine ⟨L, hL, ?_⟩
  have h1 : sliceDeriv P ht hA hm hC hd 0 L =
      deformationOperator ht hA hm L + perturbationDeriv P hA hC ht hd 0 L := by
    simp [sliceDeriv]
  rw [h1]
  filter_upwards [Lp.coeFn_add (deformationOperator ht hA hm L).1
      (perturbationDeriv P hA hC ht hd 0 L).1, coeFn_deformationOperator ht hA hm L,
    coeFn_perturbationDeriv (P := P) hA hC ht hd (.zero _ _ he) hL, hL.ae_eq] with x h2 h3 h4 h5
  refine h2.trans ?_
  have h6 : ∑ k, deformationSymbol k ((L.1.1 x).2 k) + deformationPotential he A x (L.1.1 x).1 =
      WithLp.toLp 2 fun i => deformation he A (covDeriv e A φ) i x := by
    rw [toLp_deformation, h5]
    refine congrArg (· + _) (Finset.sum_congr rfl fun k _ => congrArg _ ?_)
    ext i : 1
    exact (frameDeriv_clm_apply e k (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i)
      (hL.contMDiff.mdifferentiableAt (by simp))).symm
  have h7 : A + components (0 : M → FormSpace) = A := add_zero A
  rw [Pi.add_apply, h3, h4, h6]
  ext i : 1
  rw [placed_apply, PiLp.add_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · exact add_zero _
  · rw [if_neg (Fin.succ_ne_zero i)]
    refine Eq.trans ?_ (hsol.deformation_covDeriv_add ht hφ.contMDiff hφ.hasCompactSupport
      hφ.re_eq_zero hφ.isTwisted i x)
    rw [variationDeriv, h7]
    rfl

/-- **The first component of a form in the cokernel vanishes.** -/
theorem ae_apply_zero_eq_zero {τ : M → ℝ} (hτ : IsExhaustion e τ) {N : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hR : ∀ i x, ‖A i x‖ ≤ R) {C₁ : ℝ≥0}
    (hgap : HasGap (I := I) e q A C₁) (hsol : IsSolution he P A)
    {w : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hw : ∀ K, ⟪w, sliceDeriv P ht hA hm hC hd 0 K⟫ = 0) :
    ∀ᵐ x ∂frameVolume e, w.1 x 0 = 0 := by
  have hm' := memLp_firstBracket (μ := frameVolume e) (fun i => (hA i).1.continuous) hR
  have hpr := ht.isIsometricAction_twistForm.isTwistedProjection
  obtain ⟨K, rfl⟩ := exists_twistedValue_eq_of_orthogonal ht hA hm hC hd hτ hN hw
  set S := firstDeriv he hm'
  -- the estimate
  have h1 : ∀ J : TwistedJets (twistForm q) imaginaryForms he,
      ‖first.compLpL 2 (frameVolume e) (SeibergWitten.jetValue he FormSpace J.1)‖ ≤
        C₁ * ‖S J.1‖ := fun J => by
    refine induction_on_twisted ht hpr hτ (Q := fun J : TwistedJets (twistForm q)
      imaginaryForms he => ‖first.compLpL 2 (frameVolume e) (SeibergWitten.jetValue he FormSpace
        J.1)‖ ≤ C₁ * ‖S J.1‖) (isClosed_le ?_ ?_) (fun J v hv hvc hvr hJ => ?_) J
    · exact ((first.compLpL 2 (frameVolume e)).continuous.comp
        ((SeibergWitten.jetValue he FormSpace).continuous.comp continuous_subtype_val)).norm
    · exact (S.continuous.comp continuous_subtype_val).norm.const_mul _
    · have h1 := hgap _ (isTwistedTest_components hv hvc hvr)
      have h2 : first.compLpL 2 (frameVolume e) (SeibergWitten.jetValue he FormSpace J.1)
          =ᵐ[frameVolume e] components v 0 := by
        filter_upwards [first.coeFn_compLp (SeibergWitten.jetValue he FormSpace J.1), hJ,
          SeibergWitten.coeFn_jetValue he J.1] with x h2 h3 h4
        refine h2.trans ?_
        rw [h4, h3]
        rfl
      have h3 := coeFn_firstDeriv hm' hv hJ
      rw [← eLpNorm_congr_ae h2, ← eLpNorm_congr_ae h3] at h1
      have h4 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _)) h1
      rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ← Lp.norm_def, ← Lp.norm_def] at h4
  -- the equation
  have h2 : ∀ J : TwistedJets (twistForm q) imaginaryForms he, ⟪S K.1, S J.1⟫ = 0 := fun J => by
    refine induction_on_twisted ht hpr hτ (Q := fun J : TwistedJets (twistForm q)
      imaginaryForms he => ⟪S K.1, S J.1⟫ = 0) (isClosed_eq (continuous_const.inner
        (S.continuous.comp continuous_subtype_val)) continuous_const)
      (fun J v hv hvc hvr hJ => ?_) J
    obtain ⟨L, hL, hLD⟩ := exists_gaugeJet ht hA hm hC hd hsol (isTwistedTest_components hv hvc hvr)
    have h3 : ∀ K : TwistedJets (twistForm q) imaginaryForms he, ⟪S K.1, S J.1⟫ =
        -⟪twistedValue (twistForm q) imaginaryForms he K, sliceDeriv P ht hA hm hC hd 0 L⟫ :=
      fun K => by
        refine induction_on_twisted ht hpr hτ (Q := fun K : TwistedJets (twistForm q)
          imaginaryForms he => ⟪S K.1, S J.1⟫ = -⟪twistedValue (twistForm q) imaginaryForms he K,
            sliceDeriv P ht hA hm hC hd 0 L⟫) (isClosed_eq ((S.continuous.comp
              continuous_subtype_val).inner continuous_const) ((twistedValue (twistForm q)
                imaginaryForms he).continuous.inner continuous_const).neg)
          (fun K u hu huc hur hK => ?_) K
        have h4 := integral_inner_covForm hA L.1 (isTwistedTest_components hu huc hur).contMDiff
          (isTwistedTest_components hu huc hur).hasCompactSupport
        have h5 : ⟪twistedValue (twistForm q) imaginaryForms he K,
            sliceDeriv P ht hA hm hC hd 0 L⟫ = ⟪(twistedValue (twistForm q) imaginaryForms he K).1,
              (sliceDeriv P ht hA hm hC hd 0 L).1⟫ := rfl
        rw [h5, L2.inner_def, L2.inner_def]
        refine Eq.trans (integral_congr_ae ?_) (h4.trans (congrArg Neg.neg (integral_congr_ae ?_)))
        · filter_upwards [coeFn_firstDeriv hm' hv hJ, coeFn_firstDeriv hm' hu hK, hL.ae_eq]
            with x h6 h7 h8
          rw [h6, h7, h8, real_inner_comm]
        · filter_upwards [hLD, hK, SeibergWitten.coeFn_jetValue he K.1] with x h6 h7 h8
          have h9 : (twistedValue (twistForm q) imaginaryForms he K).1 x = u x :=
            h8.trans (congrArg Prod.fst h7)
          rw [h6, h9, inner_placed, real_inner_comm]
          rfl
    rw [h3, hw, neg_zero]
  have h3 := h1 K
  rw [inner_self_eq_zero.1 (h2 K), norm_zero, mul_zero, norm_le_zero_iff] at h3
  filter_upwards [first.coeFn_compLp (SeibergWitten.jetValue he FormSpace K.1),
    Lp.eq_zero_iff_ae_eq_zero.1 h3] with x h4 h5
  exact h4.symm.trans h5

end FurtherProofs.PropertyP
