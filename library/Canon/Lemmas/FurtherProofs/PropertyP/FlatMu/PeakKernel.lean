/-
The kernel of the linearised equation at a constant path of flat connections.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.LineKernel
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.LineSurjective
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SliceInterior

/-!
# The kernel at a constant path of flat connections

On the product of the line with a closed three-manifold, the perturbation is a slice term, whose
function is greatest at a flat connection `B`, multiplied by a function of the time that falls from
`1` to `-1`.  An element of the kernel of the linearised equation at the constant path `B` vanishes
if the second derivative of the function in the direction of its slice at the time zero is small
compared with the curvature.

## Main result

* `FurtherProofs.PropertyP.IsProductPart.exists_forall_ker_eq_zero`
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {he : IsLocalFrameOn I E ∞ e univ} {A₀ : Fin 4 → M → ℍ[ℝ]} {B : Fin 3 → N → ℍ[ℝ]}

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [BoundarylessManifold J N] [CompactSpace N]
  [T2Space N] in
/-- The slices near the time zero are smooth. -/
theorem IsKernelValue.contMDiffOn_slices {L : TwistedJets (twistForm q) imaginaryForms he}
    {w : M → FormSpace} (hw : IsKernelValue he A₀ {x | |τ x| < 1 / 2} L w)
    (h : IsProductPart G f e univ τ R j) (ht : IsTwist e q) (ht' : IsTwist f q) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, FormSpace) ∞ (fun p : ℝ × N => formTurn (R p.2) (w (j p)))
      (Ioo (-1 / 2) (1 / 2) ×ˢ univ) := fun p hp => by
  have h1 : j p ∈ {x | |τ x| < 1 / 2} := by
    rw [mem_ofPred_eq, h.height _ (mem_univ _)]
    exact abs_lt.2 ⟨by linarith [hp.1.1], hp.1.2⟩
  have hO : IsOpen {x | |τ x| < 1 / 2} := isOpen_lt h.contMDiff_time.continuous.abs continuous_const
  exact (((((h.isTurnField_line he ht ht').1.contMDiff.comp contMDiff_snd) p).clm_apply
    ((hw.contMDiffOn.contMDiffAt (hO.mem_nhds h1)).comp p
      (h.contMDiffAt (mem_univ p.1))))).contMDiffWithinAt

/-- **The linearised equation on the slices** near the time zero. -/
theorem IsKernelValue.deriv_add_eq_zero {L : TwistedJets (twistForm q) imaginaryForms he}
    {w : M → FormSpace} (hw : IsKernelValue he A₀ {x | |τ x| < 1 / 2} L w)
    (h : IsProductPart G f e univ τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
    (hA₀0 : ∀ t y, productForm R j A₀ 0 (t, y) = 0) (hA₀B : ∀ t, sliceForm R j A₀ t = B) {t : ℝ}
    (ht : |t| < 1 / 2) (y : N) :
    deriv (fun s => formTurn (R y) (w (j (s, y)))) t +
      sliceOperatorAt hf (fun y => formTurn (R y) (w (j (t, y)))) y +
        sliceBracket B y (formTurn (R y) (w (j (t, y)))) = 0 := by
  have hτ := h.contMDiff_time
  let χ : ContDiffBump t := ⟨(1 / 2 - |t|) / 3, (1 / 2 - |t|) / 2, by linarith, by linarith⟩
  set z : M → FormSpace := fun x => χ (τ x) • w x
  have hO : IsOpen {x | |τ x| < 1 / 2} := isOpen_lt hτ.continuous.abs continuous_const
  have hθO : tsupport (fun x => χ (τ x)) ⊆ {x | |τ x| < 1 / 2} := by
    refine (tsupport_comp_subset_preimage (g := χ) hτ.continuous).trans fun x hx => ?_
    have h1 : τ x ∈ tsupport χ := hx
    rw [χ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at h1
    have h2 : |τ x| ≤ |τ x - t| + |t| := by
      have := abs_add_le (τ x - t) t
      rwa [sub_add_cancel] at this
    have h3 : |τ x - t| ≤ (1 / 2 - |t|) / 2 := h1
    show |τ x| < 1 / 2
    linarith
  have hz : ContMDiff I 𝓘(ℝ, FormSpace) ∞ z := fun x => by
    by_cases hx : x ∈ {x | |τ x| < 1 / 2}
    · exact (χ.contDiff.comp_contMDiff hτ x).smul (hw.contMDiffOn.contMDiffAt (hO.mem_nhds hx))
    · refine (contMDiffAt_const (c := (0 : FormSpace))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport fun x => χ (τ x)).isOpen_compl.mem_nhds
        fun h => hx (hθO h)] with y hy
      have h1 : χ (τ y) = 0 := image_eq_zero_of_notMem_tsupport (f := fun x => χ (τ x)) hy
      simp only [z, h1, zero_smul]
  have h1 : ∀ᶠ s in 𝓝 t, χ s = 1 := χ.eventuallyEq_one
  have h2 : ∀ᶠ s in 𝓝 t, ∀ y, z (j (s, y)) = w (j (s, y)) := h1.mono fun s hs y => by
    simp only [z, h.height (s, y) (mem_univ s), hs, one_smul]
  have h3 : z =ᶠ[𝓝 (j (t, y))] w := by
    have h3 : Tendsto τ (𝓝 (j (t, y))) (𝓝 t) := by
      have := hτ.continuous.tendsto (j (t, y))
      rwa [h.height (t, y) (mem_univ t)] at this
    filter_upwards [h3.eventually h1] with x hx
    simp only [z, hx, one_smul]
  have h4 := h.formTurn_deformation_line hf he hA₀0 hA₀B hz t y
  simp only [frameDeriv_eq_of_eventuallyEq h3, h2.self_of_nhds] at h4
  rw [hw.eq _ (by rwa [mem_ofPred_eq, h.height _ (mem_univ _)]), map_zero,
    Filter.EventuallyEq.deriv_eq (h2.mono fun s hs => congrArg (formTurn (R y)) (hs y))] at h4
  exact (add_assoc _ _ _).trans h4.symm

end Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N] [Nonempty N] [MeasurableSpace N]
  [BorelSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {B : Form N}
  {G : Type*} [Group G] [Fintype G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **The kernel of the linearised equation** at a constant path of flat connections: its elements
vanish if the second derivative in their direction is small compared with the curvature. -/
theorem IsProductPart.exists_forall_ker_eq_zero
    (h : IsProductPart G f.toFun e univ τ R j) (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (ht' : IsTwist f.toFun q) {K₀ : ℝ≥0} (hK₀ : IsEmbedded he q K₀)
    (hB : IsConnection (𝓡 3) q B) (hB0 : ∀ i k y, curvature f.isFrame B i k y = 0) :
    ∃ ε > 0, ∀ (S : SliceTerm f.isFrame q) (ρ : ℝ → ℝ) (P : Perturbation (I := I) e q)
      (A₀ : Fin 4 → M → ℍ[ℝ]) (D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)),
      S.IsPeak B ε → S.IsHolonomyGradient → S.IsRegular B → IsTurn ρ → P.IsProductTerm S R j ρ →
      Disjoint {x | |τ x| < 1 / 2} P.support → IsConnection I q A₀ →
      (∀ t y, productForm R j A₀ 0 (t, y) = 0) → (∀ t, sliceForm R j A₀ t = B) →
      IsLinearization he P A₀ D → ∀ K, D K = 0 → ∃ (b : M → FormSpace) (δ : ℝ),
        HasValueOn K {x | |τ x| < 1 / 2} b ∧
        IsConnection (𝓡 3) q (sliceForm R j (components b) 0) ∧
        (∀ i k y, ‖covExtDeriv f.isFrame B (sliceForm R j (components b) 0) i k y‖ ≤ δ) ∧
        (-∫ y, ∑ i, ⟪S.deriv B (sliceForm R j (components b) 0) i y,
          sliceForm R j (components b) 0 i y⟫ ∂frameVolume f.toFun ≤ ε * δ ^ 2 → K = 0) := by
  have := completeSpace_frameSobolevJets (V := FormSpace) f.isFrame
  have : CompleteSpace (TwistedJets (twistForm q) imaginaryForms f.isFrame) :=
    (isClosed_twistedJets f.isFrame imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  obtain ⟨μ, hμ, hμT⟩ := exists_forall_isSmallNegative
    (compactResolvent_connectionOperator ht' f.isFrame hB)
  obtain ⟨σ, hσ, hσt, -, -⟩ := h.exists_isExhaustion_hasTranslations he
  obtain ⟨C, hC⟩ := hσt.exists_structureFunction_le he (hσ.isCompact_le 1)
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_covExtDeriv_le f.isFrame (fun i => (hB i).1) hB0
  set κ₁ := min μ (1 / 80)
  have hκ₁ : 0 < κ₁ := lt_min hμ (by norm_num)
  set ε := κ₁ / (1 + C₁)
  have hε : 0 < ε := by positivity
  have hε₁ : ε * (1 + C₁) = κ₁ := div_mul_cancel₀ _ (by positivity)
  have hεκ : ε ≤ κ₁ := by nlinarith
  refine ⟨ε, hε, fun S ρ P A₀ D hS hS' hreg hρ hP hPs hA₀ hA₀0 hA₀B hD K hK => ?_⟩
  have hm := h.memLp_deformationPotential_line he hB hA₀ hA₀0 hA₀B hC
  have hd := denseRange_smoothJet (he := he) ht ht.isIsometricAction_twistForm.isTwistedProjection
    h.isExhaustion
  have hO : IsOpen {x | |τ x| < 1 / 2} := isOpen_lt h.contMDiff_time.continuous.abs continuous_const
  have hOG : ∀ (g : G), ∀ x ∈ {x | |τ x| < 1 / 2}, g • x ∈ {x | |τ x| < 1 / 2} := fun g x hx => by
    rwa [mem_ofPred_eq, h.time_smul_line]
  have hO0 : ∀ y, j (0, y) ∈ {x | |τ x| < 1 / 2} := fun y => by
    rw [mem_ofPred_eq, h.height _ (mem_univ _)]
    norm_num
  obtain ⟨b, hb⟩ := exists_isKernelValue_of_isLinearization ht hA₀ hm hK₀ hd hD hO hPs hK
  have hbv := hb.hasValueOn hO subset_rfl
  set E₁ := ∫ t in (-1 / 4)..(1 / 4), ∫ y, ‖deriv (fun s => formTurn (R y) (b (j (s, y)))) t‖ ^ 2
    ∂frameVolume f.toFun
  refine ⟨b, √(C₁ * E₁), hbv, h.isConnection_sliceForm ht ht' hO hOG hb.contMDiffOn hbv hO0,
    fun i k y => Real.le_sqrt_of_sq_le ?_, fun hhol => ?_⟩
  · exact h₁ _ (hb.contMDiffOn_slices h ht ht') (fun t ht y => hb.deriv_add_eq_zero h f.isFrame hA₀0
      hA₀B (abs_lt.2 ⟨by linarith [ht.1], ht.2⟩) y) i k y
  -- the slice at the time zero as a square integrable form
  have hT := (h.isTurnField_line he ht ht').1
  have hx : (fun y => formTurn (R y) (b (j (0, y)))) ∈
      smoothTwisted (twistForm q) imaginaryForms f.isFrame :=
    mem_smoothTwisted ht' (isTwistedSymbol_sliceSymbol ht').source (fun y =>
      (hT.contMDiff y).clm_apply (((hb.contMDiffOn.contMDiffAt (hO.mem_nhds (hO0 y))).comp (0, y)
        (h.contMDiffAt (mem_univ 0))).comp y (contMDiffAt_const.prodMk contMDiffAt_id)))
      ⟨fun y => hT.isTwistedField.mem _ _ fun i => hbv.re_eq_zero ht hO (hO0 y) i, fun g y => by
        rw [h.smul g 0 y (mem_univ _), hbv.apply_smul ht hO hOG g (hO0 y), hT.isTwistedField.smul]⟩
  have hx₀ := SliceTerm.coeFn_smoothForm ⟨_, hx⟩
  have hK₁ : IsSmallNegative κ₁ (S.formOperator hB) :=
    ⟨SliceTerm.operator_mem_symmOps ht' hB, (hS.mono hεκ).norm_operator_sq_le ht' hB⟩
  obtain ⟨P', π, hP'⟩ := hS'.exists_gradient_eq
  refine hD.eq_zero_of_slice h ht ht' hB hA₀ hA₀0 hA₀B hm hρ hP hκ₁ (min_le_right _ _) hK₁
    (fun a s hs ha => ?_) hK hb hx₀ ?_
  · have h2 := hμT _ (hK₁.mono hκ₁.le (min_le_left _ _)) a s hs ha
    have h3 : S.formOperator hB (twistedValue _ _ f.isFrame a) = 0 :=
      (smul_eq_zero.1 (ha.symm.trans h2)).resolve_left fun h => by simp [h] at hs
    have h4 : connectionOperator ht' f.isFrame hB a +
        S.formOperator hB (twistedValue _ _ f.isFrame a) = 0 := by rw [h2, h3, add_zero]
    exact SliceTerm.injective_of_isRegular ht' hB
      (fun b hb => SliceTerm.gradientDeriv_eq hP' hB hb) hreg
        (((add_assoc _ _ _).symm.trans h4).trans (map_zero _).symm)
  · have hE : 0 ≤ E₁ := intervalIntegral.integral_nonneg (by norm_num) fun t _ =>
      integral_nonneg fun y => sq_nonneg _
    refine (congrArg Neg.neg (S.inner_operator_eq ht' hB hx hx₀)).trans_le (hhol.trans ?_)
    rw [Real.sq_sqrt (mul_nonneg hC₁ hE), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hE
    linarith [min_le_right μ (1 / 80)]

end FurtherProofs.PropertyP
