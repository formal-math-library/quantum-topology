/-
Product ends on which the solutions near the connection zero have one sign, for small slice terms.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ChargeLoss
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.SolvableNear
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SmallSliceTerm
import Canon.Lemmas.FurtherProofs.PropertyP.SlowNeck.SmallSlabs
import Canon.Lemmas.FurtherProofs.PropertyP.SlowNeck.WeightedSign

/-!
# Manifolds whose solutions have one sign

On a manifold with a product end the perturbation may be close to a slice term.  It may happen that
for small slice terms all solutions near the connection zero are regular, and that the relative
signs of their linearised equations are `1`.  Then these solutions do not disappear under small
further terms.

## Main definitions

* `FurtherProofs.PropertyP.SliceTerm.IsSmallMinimum S ht θ`: the connection zero is a
  nondegenerate minimum of a small function.
* `FurtherProofs.PropertyP.Perturbation.IsEndTermAfter P S τ R j ρ t₁`: the perturbation is the
  slice term far out and vanishes before the time `t₁`.
* `FurtherProofs.PropertyP.HasOneSign he hf q τ R j θ`: the solutions have one sign.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.exists_hasOneSign`: this follows from one lower bound for
  the deformation operators with a weight.
* `FurtherProofs.PropertyP.HasOneSign.isSolvableNear`: there is a solution.
* `FurtherProofs.PropertyP.HasOneSign.eventually_addTerms`: small further terms.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [Fintype G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {he : IsLocalFrameOn I E₄ ∞ e univ} {hf : IsLocalFrameOn J E' ∞ f univ}

/-- The connection zero is a nondegenerate minimum of the function of the slice term `S`, which is
small. -/
structure SliceTerm.IsSmallMinimum (S : SliceTerm hf q) (ht : IsTwist f q) (θ : ℝ≥0) : Prop
    extends S.HasSize θ where
  hasGradientBound : S.HasGradientBound θ
  toFun_zero : S.toFun 0 = 0
  eq_zero (x : ↥(twistedJets (twistForm q) imaginaryForms hf)) : sliceOperator ht hf x = 0 →
    S.operator (isConnection_zero J) (twistedValue (twistForm q) imaginaryForms hf x) = 0 → x = 0

/-- The perturbation `P` is the slice term `S` far out on the end and vanishes before the time
`t₁`. -/
structure Perturbation.IsEndTermAfter (P : Perturbation (I := I) e q) (S : SliceTerm hf q)
    (τ : M → ℝ) (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : ℝ × N → M) (ρ : ℝ → ℝ) (t₁ : ℝ) : Prop
    where
  isEndTerm : P.IsEndTerm S τ R j ρ
  isLocalOver : P.IsLocalOver τ
  support_subset : P.support ⊆ {x | t₁ < τ x}
  contDiff : ContDiff ℝ 1 ρ
  monotone : Monotone ρ
  mem_Icc (t : ℝ) : ρ t ∈ Icc 0 1
  pos : 0 < t₁
  eq_zero (t : ℝ) : t < t₁ → ρ t = 0
  exists_eq_one : ∃ T, ∀ t, T < t → ρ t = 1

variable [I.Boundaryless]

/-- For small slice terms on the end the solutions near the connection zero are regular, and the
relative signs of their linearised equations are `1`. -/
structure HasOneSign (he : IsLocalFrameOn I E₄ ∞ e univ) (hf : IsLocalFrameOn J E' ∞ f univ)
    (ht : IsTwist f q) (τ : M → ℝ) (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : ℝ × N → M) (θ : ℝ≥0) :
    Prop where
  isRegularSolution {S : SliceTerm hf q} {P : Perturbation (I := I) e q} {ρ : ℝ → ℝ} {t₁ : ℝ} :
    S.IsSmallMinimum ht θ → P.IsEndTermAfter S τ R j ρ t₁ → IsRegularSolution he P 0
  relSign_eq_one {S : SliceTerm hf q} {P₀ P : Perturbation (I := I) e q} {ρ : ℝ → ℝ} {t₁ : ℝ}
    {A₁ A₂ : Fin 4 → M → ℍ[ℝ]} {D₁ D₂ : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} :
    S.IsSmallMinimum ht θ → P₀.IsEndTermAfter S τ R j ρ t₁ → P.IsNearTerm P₀ τ t₁ θ →
      IsRegularSolution he P 0 → A₁ ∈ solutionsNear he P 0 → A₂ ∈ solutionsNear he P 0 →
        IsLinearization he P A₁ D₁ → IsLinearization he P A₂ D₂ →
          D₁.IsInvertible ∧ relSign D₁ D₂ = 1

variable {ht' : IsTwist f q} {S : SliceTerm hf q} {P₀ P : Perturbation (I := I) e q} {ρ : ℝ → ℝ}
  {t₁ : ℝ} {θ : ℝ≥0} (h : HasOneSign he hf ht' τ R j θ) (hS : S.IsSmallMinimum ht' θ)
  (hP₀ : P₀.IsEndTermAfter S τ R j ρ t₁)
include h hS hP₀

/-- **The connection zero** is a solution for the slice term. -/
theorem HasOneSign.isSolvableNear (hj : IsProductEnd G f e τ R j) (hθ : 0 < θ) :
    Perturbation.IsSolvableNear he P₀ P₀ τ t₁ θ 0 := by
  have h1 : ∀ i x, P₀.toFun 0 i x = 0 := fun i x => by
    by_cases hx : 0 < τ x
    · obtain ⟨⟨t, y⟩, hp, rfl⟩ := j.image_source_eq_target.superset (hj.target_eq.superset hx)
      rw [hj.source_eq] at hp
      have h1 : sliceForm R j (0 : Fin 4 → M → ℍ[ℝ]) t = 0 := by
        funext i y
        simp [sliceForm, productForm]
      have h2 := sum_norm_selfDualTurn_sq (hj.turn_mem y) fun k => P₀.toFun 0 k (j (t, y))
      simp only [hP₀.isEndTerm.toFun_eq _ y (isConnection_zero _) hp.1, h1, hS.toFun_zero,
        Pi.zero_apply, smul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Finset.sum_const_zero] at h2
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h2.symm i (Finset.mem_univ i)))
    · exact P₀.eq_zero i fun h => hx (hP₀.pos.trans (hP₀.support_subset h))
  refine ⟨⟨hP₀.isLocalOver, hP₀.support_subset, 0, hθ, .refl P₀⟩, h.isRegularSolution hS hP₀, 0,
    ⟨isConnection_zero _, fun i x => ?_, ?_⟩, .refl _⟩
  · rw [h1]
    simp [selfDualCurvature, selfDual, curvature_zero]
  · have h2 : energyDensity he (0 : Fin 4 → M → ℍ[ℝ]) = 0 :=
      funext fun x => by simp [energyDensity, curvature_zero]
    rw [h2]
    exact integrable_zero _ _ _

variable [SigmaCompactSpace M] [T2Space M]

/-- **Small further terms.** -/
theorem HasOneSign.eventually_addTerms (hP : Perturbation.IsSolvableNear he P P₀ τ t₁ θ 0)
    (hj : IsProductEnd G f e τ R j) (ht : IsTwist e q) (hτ : IsExhaustion e τ)
    {κ : Type*} [Fintype κ] {Q : κ → Perturbation (I := I) e q}
    (hQ : ∀ m, (Q m).IsLocalOver τ) (hQ' : ∀ m, (Q m).support ⊆ {x | t₁ < τ x})
    (hQv : ∀ m, frameVolume e (Q m).support ≠ ⊤) :
    ∀ᶠ w in 𝓝 (0 : κ → ℝ), Perturbation.IsSolvableNear he (P.addTerms Q w) P₀ τ t₁ θ 0 := by
  obtain ⟨K₀, hK₀⟩ := hj.exists_isSobolevPiece_univ hτ he
  refine hP.eventually_addTerms (isConnection_zero _) ⟨0, by simp⟩ ht (by simp) hτ
    hj.hasTranslations hK₀ (fun A hA => ?_) hQ hQ' hQv
  obtain ⟨N, hN⟩ := hj.hasTranslations.exists_structureFunction_le he (hτ.isCompact_le 1)
  obtain ⟨K, hK⟩ := hA.2.exists_norm_le_of_bounded ⟨0, by simp⟩
  have hD := isLinearization_sliceDeriv (P := P) ht hA.1.isConnection
    (memLp_top_deformationPotential (fun i => (hA.1.isConnection i).1.continuous) hN hK)
    (hτ.isEmbedded he hK₀ q)
    (denseRange_smoothJet ht ht.isIsometricAction_twistForm.isTwistedProjection hτ)
  exact ⟨_, hD, (h.relSign_eq_one hS hP₀ hP.toIsNearTerm hP.isRegularSolution hA hA hD hD).1⟩

omit h

section Bounds

variable (hj : IsProductEnd G f e τ R j) (ht : IsTwist e q) (hPP : P.IsClose P₀ θ)
  (hτ : IsExhaustion e τ)
include hj hPP hτ

omit [SigmaCompactSpace M] in
/-- The derivatives of perturbations near a small slice term. -/
private theorem norm_perturbationDeriv_le {C : ℝ≥0} (hC : IsEmbedded he q C)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) {B : Fin 4 → M → ℍ[ℝ]}
    (hB : IsConnection I q B) (J : TwistedJets (twistForm q) imaginaryForms he) :
    ‖perturbationDeriv P hB hC ht hd 0 J‖ ≤
      (5 * θ : ℝ≥0) * ‖twistedValue (twistForm q) imaginaryForms he J‖ := by
  have h2 := hPP.norm_perturbationDeriv_sub_le hB hC ht hd J
  have h3 := Perturbation.norm_perturbationDeriv_le_of_forall (P := P₀) (c := 4 * θ) hB hC ht hd
    (fun w hw => (hP₀.isEndTerm.eLpNorm_deriv_le hj he ht ht'
      (hP₀.support_subset.trans fun x hx => hP₀.pos.trans hx) hP₀.mem_Icc hS.toHasSize
      hτ.contMDiff.continuous hP₀.pos hP₀.eq_zero hB hw).trans_eq (by push_cast; rfl)) J
  have h4 := norm_add_le (perturbationDeriv P hB hC ht hd 0 J -
    perturbationDeriv P₀ hB hC ht hd 0 J) (perturbationDeriv P₀ hB hC ht hd 0 J)
  rw [sub_add_cancel] at h4
  push_cast at h3 ⊢
  linarith

include ht in
/-- The curvature of solutions near the connection zero. -/
private theorem curvature_and_energy_le (hP : P.support ⊆ {x | t₁ < τ x}) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : IsSolution he P A) (hn : IsNear e A 0) {r : ℝ} (hr : 0 ≤ r) :
    (∀ x i, ‖selfDualCurvature he A i x‖ ≤ 2 * θ) ∧ ∀ t, ∫⁻ x in {x | |τ x - t| < r},
      ENNReal.ofReal (energyDensity he A x) ∂frameVolume e ≤
        ENNReal.ofReal (8 * θ + 8 * θ ^ 2 * r * (frameVolume f univ).toReal + θ ^ 2 / 2) := by
  have hs₀ : P₀.support ⊆ {x | 0 < τ x} := hP₀.support_subset.trans fun x hx => hP₀.pos.trans hx
  have hE : energyDensity he (0 : Fin 4 → M → ℍ[ℝ]) = 0 :=
    funext fun x => by simp [energyDensity, curvature_zero]
  have hE' : chargeDensity he (0 : Fin 4 → M → ℍ[ℝ]) = 0 :=
    funext fun x => by simp [chargeDensity, curvature_zero]
  refine ⟨fun x i => ?_, fun t => ?_⟩
  · rw [eq_neg_of_add_eq_zero_left (hA.selfDualCurvature_add i x), norm_neg]
    exact (PiLp.norm_apply_le (selfDualForm (P.toFun A) x) i.succ).trans
      (hP₀.isEndTerm.norm_selfDualForm_le hj he ht ht' hP₀.mem_Icc hS.toHasSize hs₀ hPP
        hA.isConnection x)
  · have h1 : charge he A = 0 := by
      have h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ]) := isConnection_zero _
      have h1 := hn.charge_eq (he := he) hτ hA.isConnection h0 hA.integrable
        (hE ▸ integrable_zero _ _ _)
      rw [h1, charge, hE']
      simp
    exact hP₀.isEndTerm.setLIntegral_energyDensity_le hj ht ht' hτ.contMDiff.continuous.measurable
      hP₀.contDiff hP₀.monotone hP₀.mem_Icc hS.toHasSize hs₀ hPP hP₀.pos hP hA h1 hr t

end Bounds

omit hS hP₀
/-- **The solutions have one sign** for small slice terms, if the deformation operators with a
weight have one lower bound for all connections with little energy on each slab. -/
theorem IsProductEnd.exists_hasOneSign [Nonempty N]
    [PreconnectedSpace (MulAction.orbitRel.Quotient G M)] (hj : IsProductEnd G f e τ R j)
    (ht : IsTwist e q) (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x)
    (hc : ∀ {F : Fin 4 → Fin 4 → M → ℍ[ℝ]}, IsClosedTwoForm he F →
      (∀ i l, HasCompactSupport (F i l)) →
      ∫ x, ∑ i : Fin 3, ⟪F 0 i.succ x, F (i + 1).succ (i + 2).succ x⟫ ∂frameVolume e = 0)
    {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) (hs0 : ∀ x, leftCommutator he s x = 0) {δ : ℝ}
    (hδ : 0 ≤ δ) {h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ])}
    {hm0 : MemLp (deformationPotential he 0) ∞ (frameVolume e)}
    (hb : Function.Bijective (deformationOperator ht h0 hm0 +
      weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm q) imaginaryForms he)) {C η : ℝ≥0}
    {r : ℝ} (hη : 0 < η) (key : ∀ (A : Fin 4 → M → ℍ[ℝ]) (hA : IsConnection I q A)
      (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)),
      (∀ x i, ‖selfDualCurvature he A i x‖ ≤ 2) →
      (∀ t, ∫⁻ x in {x | |τ x - t| < r}, ENNReal.ofReal (energyDensity he A x) ∂frameVolume e ≤ η) →
      ∀ J, ‖twistedValue (twistForm q) imaginaryForms he J‖ ≤ C * ‖(deformationOperator ht hA hm +
        weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm q) imaginaryForms he) J‖) :
    ∃ θ : ℝ≥0, 0 < θ ∧ HasOneSign he hf ht' τ R j θ := by
  obtain ⟨B, hB⟩ := hj.hasTranslations.exists_structureFunction_le he (hτ.isCompact_le 1)
  obtain ⟨K₀, hK₀⟩ := hj.exists_isSobolevPiece_univ hτ he
  have hC := hτ.isEmbedded he hK₀ q
  have hd := denseRange_smoothJet (he := he) ht ht.isIsometricAction_twistForm.isTwistedProjection
    hτ
  have hm : ∀ {A : Fin 4 → M → ℍ[ℝ]}, IsConnection I q A → IsNear e A 0 →
      MemLp (deformationPotential he A) ∞ (frameVolume e) := fun hA hn => by
    obtain ⟨K, hK⟩ := hn.exists_norm_le_of_bounded ⟨0, by simp⟩
    exact memLp_top_deformationPotential (fun i => (hA i).1.continuous) hB hK
  set V := (frameVolume f univ).toReal
  obtain ⟨μ, hμ, hreg⟩ := hj.exists_forall_bijective_of_isLinearization hf he ht ht' h0 hm0 hτ hτG
    hB hc
  obtain ⟨θ, ⟨⟨hθ1, hθμ⟩, hθC, hθη⟩, hθ0⟩ : ∃ θ : ℝ≥0, ((θ ≤ 1 ∧ (θ : ℝ) ≤ μ) ∧ C * (5 * θ) < 1 ∧
      8 * (θ : ℝ) + 8 * θ ^ 2 * max r 0 * V + θ ^ 2 / 2 ≤ η) ∧ 0 < θ := by
    have h1 : Continuous fun θ : ℝ≥0 => C * (5 * θ) := by fun_prop
    have h2 : Continuous fun θ : ℝ≥0 => 8 * (θ : ℝ) + 8 * θ ^ 2 * max r 0 * V + θ ^ 2 / 2 := by
      fun_prop
    exact ((((tendsto_id (x := 𝓝 (0 : ℝ≥0))).eventually_le_const one_pos).and
      ((NNReal.continuous_coe.tendsto' 0 0 rfl).eventually_le_const hμ)).and
        (((h1.tendsto' 0 0 (by simp)).eventually_lt_const one_pos).and ((h2.tendsto' 0 0
          (by simp)).eventually_le_const (NNReal.coe_pos.2 hη)))).filter_mono nhdsWithin_le_nhds
            |>.and self_mem_nhdsWithin |>.exists (f := 𝓝[>] 0)
  have hk0 := key 0 h0 hm0 (fun x i => by simp [selfDualCurvature, selfDual, curvature_zero])
    fun t => by simp [energyDensity, curvature_zero]
  have hPτ : ∀ {P : Perturbation (I := I) e q}, P.IsLocalOver τ → P.IsTermOver τ := fun hP =>
    ⟨⟨0, hP.mono fun x y hxy => by rw [hxy]⟩, fun x => .inl ⟨τ, hP, fun _ h => h⟩⟩
  refine ⟨θ, hθ0, ⟨fun {S P ρ t₁} hS hP₀ => ?_,
    fun {S P₀ P ρ t₁ A₁ A₂ D₁ D₂} hS hP₀ hPP ⟨D, hD, hDi⟩ ⟨hA₁, hn₁⟩ ⟨hA₂, hn₂⟩ hD₁ hD₂ => ?_⟩⟩
  · have hD := isLinearization_sliceDeriv (P := P) ht h0 hm0 hC hd
    have h1 := (hreg hS.hasGradientBound θ.coe_nonneg hθμ hS.eq_zero hP₀.isEndTerm
      hP₀.exists_eq_one hD (injective_sliceDeriv_of_weight ht hC hd (hPτ hP₀.isLocalOver) hτ hτG hδ
        (norm_perturbationDeriv_le hS hP₀ hj ht ((Perturbation.IsClose.refl P).mono
          zero_le) hτ hC hd) hθC h0 hm0 hk0)).1
    exact ⟨_, hD, .ofBijective _ (LinearMap.ker_eq_bot.2 h1.1) (LinearMap.range_eq_top.2 h1.2), rfl⟩
  · obtain ⟨c, hc, hPP'⟩ := hPP.exists_isClose
    replace hPP' := hPP'.mono hc.le
    have h1 : ∀ {A : Fin 4 → M → ℍ[ℝ]} (hA : IsSolution he P A) (hn : IsNear e A 0) J,
        ‖twistedValue (twistForm q) imaginaryForms he J‖ ≤
          C * ‖(deformationOperator ht hA.isConnection (hm hA.isConnection hn) +
            weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm q) imaginaryForms he) J‖ :=
      fun {A} hA hn => by
        obtain ⟨h1, h2⟩ := curvature_and_energy_le hS hP₀ hj ht hPP' hτ
          hPP.support_subset hA hn (le_max_right r 0)
        refine key A hA.isConnection _ (fun x i => (h1 x i).trans ?_) fun t => ?_
        · have h2 : (θ : ℝ) ≤ 1 := hθ1
          linarith
        · exact (lintegral_mono_set fun x hx => lt_of_lt_of_le hx (le_max_left r 0)).trans
            ((h2 t).trans ((ENNReal.ofReal_le_ofReal hθη).trans_eq ENNReal.ofReal_coe_nnreal))
    have h2 := relSign_sliceDeriv_eq_one ht hs hs0 hC hd (hPτ hPP.isLocalOver) hτ hτG hδ
      (norm_perturbationDeriv_le hS hP₀ hj ht hPP' hτ hC hd) hθC h0 hm0 hb
      (hD.eq hd (isLinearization_sliceDeriv ht h0 hm0 hC hd) ▸ hDi) hk0 hA₁.isConnection
      hA₂.isConnection hn₁ hn₂ (hm hA₁.isConnection hn₁)
      (hm hA₂.isConnection hn₂) (h1 hA₁ hn₁) (h1 hA₂ hn₂)
    rwa [← hD₁.eq hd (isLinearization_sliceDeriv ht hA₁.isConnection _ hC hd),
      ← hD₂.eq hd (isLinearization_sliceDeriv ht hA₂.isConnection _ hC hd)] at h2

end FurtherProofs.PropertyP
