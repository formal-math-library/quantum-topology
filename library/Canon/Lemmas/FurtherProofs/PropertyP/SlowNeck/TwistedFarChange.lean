/-
Operators on twisted functions which are changed far out on the ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.SlowNeck.FarChange
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.FarOut
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Layered

/-!
# Operators on twisted functions which are changed far out

On a framed manifold with an exhaustion `τ` let an operator of Dirac type on twisted functions,
together with finitely many conditions, be invertible.  If its part of order zero is changed only
where `τ` is large, and if the new operator and its formal adjoint are bounded below far out, then
the new operator with the same conditions is invertible, with a bound which does not depend on
where the change begins.

## Main results

* `FurtherProofs.PropertyP.isAdjointPair_twistedOperator`: the formal adjoint is the adjoint.
* `FurtherProofs.PropertyP.exists_forall_equiv_border`: the inverses.
-/

open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace Quaternion
open Set Manifold MeasureTheory
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {G : Type*} [Group G] [MulAction G M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {s : G → W →L[ℝ] W} {W₀ : Submodule ℝ W} {γ : ι → V →L[ℝ] W} {q : G → ℍ[ℝ]} {τ θ : M → ℝ}
  {b b₀ : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)}

omit [FiniteDimensional ℝ W] in
/-- The norm of an operator which is extended by zero. -/
theorem norm_extendTwisted_le : ‖extendTwisted b‖ ≤ ‖b‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b) fun f =>
    (b.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((twistedLp r V₀ 2 (frameVolume e)).norm_orthogonalProjectionOnto_apply_le f) (norm_nonneg b))

/-- Multiplication by the complement of a cut-off. -/
private theorem lpSmul_one_sub {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hθ : IsBoundedCutoff e θ) (hθ' : IsBoundedCutoff e fun x => 1 - θ x)
    (f : Lp V 2 (frameVolume e)) : lpSmul V hθ' f = f - lpSmul V hθ f := Lp.ext (by
  filter_upwards [coeFn_lpSmul hθ' f, coeFn_lpSmul hθ f, Lp.coeFn_sub f (lpSmul V hθ f)]
    with x h1 h2 h3
  rw [h1, h3, Pi.sub_apply, h2, sub_smul, one_smul])

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Fintype G] [DecidableEq ι]
  {he : IsLocalFrameOn I E ∞ e univ}

/-- **The formal adjoint on twisted functions is the adjoint**: weak solutions are solutions. -/
theorem isAdjointPair_twistedOperator (hτ : IsExhaustion e τ) (ht : IsTwist e q)
    (h : IsTwistedSymbol γ r V₀ s W₀) {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (b : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)) :
    IsAdjointPair (twistedValue r V₀ he) (twistedOperator ht h he b) (twistedValue s W₀ he)
      (twistedAdjoint ht h hN b) where
  injective J K hJ := Subtype.ext (injective_jetValue he (congrArg Subtype.val hJ))
  injective' J K hJ := Subtype.ext (injective_jetValue he (congrArg Subtype.val hJ))
  inner_eq := inner_twistedOperator hτ ht h hN
  exists_eq f k hw := by
    have hT := isAdjointPair_diracOperator hτ h.isDiracSymbol hN (extendTwisted b)
    obtain ⟨K, h1, h2⟩ := hT.exists_eq f.1 k.1 fun J => by
      obtain ⟨J', a1, a2, a3, a4⟩ := isReducing_diracOperator ht h b (he := he) J
      have h3 := hw ⟨J', (mem_twistedJets_iff ht h.source _).2 a1⟩
      have h4 : ⟪f.1, diracOperator he γ (extendTwisted b) J'⟫ = ⟪k.1, jetValue he V J'⟫ := h3
      have h5 := (Submodule.mem_orthogonal _ _).1 a4 _ f.2
      have h6 := (Submodule.mem_orthogonal _ _).1 a2 _ k.2
      rw [inner_sub_right, sub_eq_zero] at h5 h6
      rw [h5, h6, h4]
    refine ⟨⟨K, (mem_twistedJets_iff ht h.target _).2 (h1 ▸ f.2)⟩, Subtype.ext h1, Subtype.ext ?_⟩
    exact (coe_twistedAdjoint ht h hN _).trans h2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Fintype G] in
/-- The symbol at the differential of an invariant function is compatible with the actions. -/
theorem isTwistedField_symbolAt (ht : IsTwist e q) (h : IsTwistedSymbol γ r V₀ s W₀)
    (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hθG : ∀ (g : G) (x : M), θ (g • x) = θ x) :
    IsTwistedField (symbolAt e γ θ) r V₀ s W₀ where
  mem x v hv := by
    rw [symbolAt, FunLike.coe_sum, Finset.sum_apply]
    exact W₀.sum_mem fun i _ => W₀.smul_mem _ ((h.mem_iff i v).2 hv)
  smul g x v := by
    have h1 : ∀ i, frameDeriv e i θ (g • x) = frameDeriv e i θ x := fun i => by
      have h1 := (ht.isFrameIdentification g).frameDeriv_comp (x := x) (mem_univ x) i (f := θ)
        (hθ.mdifferentiableAt (by simp))
      have h2 : θ ∘ (ht.homeomorph g).toOpenPartialHomeomorph = θ := funext (hθG g)
      rw [h2] at h1
      exact h1.symm
    simp only [symbolAt, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, map_sum, map_smul,
      h1, h.map_map]

/-- Multiplication of twisted functions by the symbol at the differential of an invariant
function. -/
def twistedSymbol (ht : IsTwist e q) (h : IsTwistedSymbol γ r V₀ s W₀)
    (he : IsLocalFrameOn I E ∞ e univ) (hθ : IsBoundedCutoff e θ)
    (hθG : ∀ (g : G) (x : M), θ (g • x) = θ x) :
    TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp s W₀ 2 (frameVolume e) :=
  twistedField (frameVolume e) (symbolAt e γ θ) (memLp_top_symbolAt he hθ γ)
    (isTwistedField_symbolAt ht h hθ.contMDiff hθG)

/-- **Cutting off commutes with the operator** up to the symbol, if it commutes with the part of
order zero. -/
theorem twistedOperator_twistedJetSmul (ht : IsTwist e q) (h : IsTwistedSymbol γ r V₀ s W₀)
    (hθ : IsBoundedCutoff e θ) (hθG : ∀ (g : G) (x : M), θ (g • x) = θ x)
    {J : TwistedJets r V₀ he} (hb : b (twistedSmul hθ hθG (twistedValue r V₀ he J)) =
      twistedSmul hθ hθG (b (twistedValue r V₀ he J))) :
    twistedOperator ht h he b (twistedJetSmul ht h.source he hθ hθG J) =
      twistedSmul hθ hθG (twistedOperator ht h he b J) +
        twistedSymbol ht h he hθ hθG (twistedValue r V₀ he J) := by
  refine Subtype.ext (diracOperator_jetSmul (B := extendTwisted b) (γ := γ) hθ J.1 ?_)
  have h2 := extendTwisted_apply (b := b) (twistedSmul hθ hθG (twistedValue r V₀ he J))
  have h3 := extendTwisted_apply (b := b) (twistedValue r V₀ he J)
  exact h2.trans ((congrArg Subtype.val hb).trans (congrArg (lpSmul W hθ) h3.symm))

/-- Cut-offs of the operator. -/
theorem isCutOff_twistedOperator (ht : IsTwist e q) (h : IsTwistedSymbol γ r V₀ s W₀)
    (hθ : IsBoundedCutoff e θ) (hθ1 : ∀ x, |θ x| ≤ 1) (hθG : ∀ (g : G) (x : M), θ (g • x) = θ x)
    (hb : ∀ f, (b (twistedSmul hθ hθG f)) = twistedSmul hθ hθG (b f)) :
    IsCutOff (twistedValue r V₀ he) (twistedOperator ht h he b)
      (twistedJetSmul ht h.source he hθ hθG) (twistedSmul hθ hθG)
      (twistedSymbol ht h he hθ hθG) where
  inner_eq f g := inner_lpSmul hθ f.1 g.1
  norm_le f := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [coeFn_lpSmul hθ f.1] with x hx
    refine (congrArg norm hx).trans_le ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hθ1 x)
  map_eq J := twistedOperator_twistedJetSmul ht h hθ hθG (hb _)

omit [Fintype G] [DecidableEq ι] in
/-- A jet whose value vanishes up to `R + 1` is supported where `τ` is at least `R`. -/
theorem mem_supportedJets_of_jetValue (hτ : IsExhaustion e τ) {R : ℝ}
    {J : ↥(frameSobolevJets V he)}
    (hJ : ∀ᵐ x ∂frameVolume e, τ x < R + 1 → jetValue he V J x = 0) :
    J ∈ supportedJets V he {x | R ≤ τ x} := by
  have hθ := hτ.isBoundedCutoff_one_sub_step R
  have h1 : jetSmul he hθ J = J := injective_jetValue he (Lp.ext (by
    rw [jetValue_jetSmul]
    filter_upwards [coeFn_lpSmul hθ (jetValue he V J), hJ] with x h1 h2
    rw [h1]
    rcases lt_or_ge (τ x) (R + 1) with h3 | h3
    · rw [h2 h3, smul_zero]
    · rw [stepCutoff_eq_zero h3, sub_zero, one_smul]))
  rw [← h1]
  refine jetSmul_mem_supportedJets hθ (fun x hx => ?_) J
  filter_upwards [(isOpen_Iio.preimage hτ.contMDiff.continuous).mem_nhds
    (show τ x < R from not_le.1 hx)] with y hy
  rw [stepCutoff_eq_one (le_of_lt hy), sub_self]

variable {F U : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  {Λ : TwistedJets r V₀ he →L[ℝ] F} {c : U →L[ℝ] F}
  {S₀ : (TwistedJets r V₀ he × U) ≃L[ℝ] (TwistedLp s W₀ 2 (frameVolume e) × F)}

/-- **Operators which are changed far out** are invertible, with one bound for all of them. -/
theorem exists_forall_equiv_border (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (ht : IsTwist e q)
    (h : IsTwistedSymbol γ r V₀ s W₀) {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    {R : ℝ} (hb₀ : IsLayeredAbove R τ b₀)
    (hΛ : ∀ J, J.1 ∈ supportedJets V he {x | R ≤ τ x} → Λ J = 0)
    (hS₀ : S₀.toContinuousLinearMap = border (twistedOperator ht h he b₀) Λ c) (B C : ℝ) :
    ∃ L₀ C₁ : ℝ, ∀ L, L₀ ≤ L → ∀ b, IsLayeredAbove R τ b → ‖b‖ ≤ B →
      (∀ f, (∀ᵐ x ∂frameVolume e, L < τ x → f.1 x = 0) → b f = b₀ f) →
      (∀ J, J.1 ∈ supportedJets V he {x | R ≤ τ x} →
        ‖twistedValue r V₀ he J‖ ≤ C * ‖twistedOperator ht h he b J‖) →
      (∀ K, K.1 ∈ supportedJets W he {x | R ≤ τ x} →
        ‖twistedValue s W₀ he K‖ ≤ C * ‖twistedAdjoint ht h hN b K‖) →
      ∃ S : (TwistedJets r V₀ he × U) ≃L[ℝ] (TwistedLp s W₀ 2 (frameVolume e) × F),
        S.toContinuousLinearMap = border (twistedOperator ht h he b) Λ c ∧
          ∀ z, ‖S.symm z‖ ≤ C₁ * ‖z‖ := by
  have := completeSpace_frameSobolevJets (V := V) he
  have : CompleteSpace ↥(twistedJets r V₀ he) :=
    (isClosed_twistedJets he V₀.closed_of_finiteDimensional).completeSpace_coe
  obtain ⟨ψ, D, hD, hψ, hψb, hc, hsl, h0, h1⟩ := hτ.exists_cutoffs
  set C₀ := ‖(S₀.symm : TwistedLp s W₀ 2 (frameVolume e) × F →L[ℝ] TwistedJets r V₀ he × U)‖
  set A := max (diracConstant γ N * (1 + |B|) * (1 + |C|)) |C|
  have hC0 : 0 ≤ C₀ := ContinuousLinearMap.opNorm_nonneg _
  have hA0 : 0 ≤ A := (abs_nonneg C).trans (le_max_right _ _)
  obtain ⟨n, hn⟩ := exists_nat_gt (max R (2 * ((C₀ + A) * ((∑ i, ‖γ i‖) * D))))
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  have hRn : R ≤ n := ((le_max_left _ _).trans_lt hn).le
  have hψ1 : ∀ x, |ψ n (τ x)| ≤ 1 := fun x => (hsl n x).1
  have hG : ∀ (g : G) (x : M), ψ n (τ (g • x)) = ψ n (τ x) := fun g x => by rw [hτG]
  have hc' : IsBoundedCutoff e fun x => 1 - ψ n (τ x) :=
    hτ.isBoundedCutoff_comp (ψ := fun t => 1 - ψ n t) (contDiff_const.sub (hψ n)) (C := max 2 D)
      fun t => ⟨(abs_sub _ _).trans (by
        rw [abs_one]
        linarith [(hψb n t).1, le_max_left 2 D]), by
        rw [deriv_const_sub, abs_neg]
        exact (hψb n t).2.trans (le_max_right _ _)⟩
  set m := twistedJetSmul ht h.source he (hc n) hG
  -- the part off the cut-off is far out
  have hfarm : ∀ J : TwistedJets r V₀ he, (J - m J).1 ∈ supportedJets V he {x | R ≤ τ x} := fun J =>
    mem_supportedJets_of_jetValue hτ (by
      have h2 : jetValue he V (J - m J).1 =
          jetValue he V J.1 - lpSmul V (hc n) (jetValue he V J.1) :=
        (map_sub (jetValue he V) J.1 (jetSmul he (hc n) J.1)).trans
          (congrArg _ (jetValue_jetSmul (hc n) J.1))
      rw [h2]
      filter_upwards [Lp.coeFn_sub (jetValue he V J.1) (lpSmul V (hc n) (jetValue he V J.1)),
        coeFn_lpSmul (hc n) (jetValue he V J.1)] with x h3 h4 hx
      rw [h3, Pi.sub_apply, h4, h1 n _ (by linarith), one_smul, sub_self])
  -- cutting off commutes with the parts of order zero
  have hcomm : ∀ b : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp s W₀ 2 (frameVolume e),
      IsLayeredAbove R τ b → ∀ f, b (twistedSmul (hc n) hG f) =
        twistedSmul (hc n) hG (b f) := fun b hb f => by
    have h3 := hb (fun t => 1 - ψ n t) hc' (fun t ht => by rw [h1 n t (by linarith), sub_self]) f
      (f - twistedSmul (hc n) hG f) (lpSmul_one_sub (hc n) hc' f.1).symm
    rw [lpSmul_one_sub (hc n), map_sub] at h3
    exact Subtype.ext (sub_right_injective h3)
  refine ⟨2 * (n + 1), 2 * (C₀ + 2 * A), fun L hL b hb hB hbb hfar hfar' => ?_⟩
  refine exists_equiv_of_farOut (isAdjointPair_twistedOperator hτ ht h hN b) (fun J => ?_)
    (isCutOff_twistedOperator ht h (hc n) hψ1 hG (hcomm b hb))
    (isCutOff_twistedOperator ht h (hc n) hψ1 hG (hcomm b₀ hb₀)) (fun J => ?_) (fun J => ?_) hS₀
    hC0 hA0 (fun z => S₀.symm.toContinuousLinearMap.le_opNorm z) (fun J => ?_)
    (fun g K hK => ?_) ?_
  · refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [coeFn_jetValue he J.1] with x hx
    exact (congrArg norm hx).trans_le (norm_fst_le _)
  · refine Subtype.ext ?_
    rw [coe_twistedOperator, coe_twistedOperator, hbb]
    have h2 : jetValue he V (m J).1 = lpSmul V (hc n) (jetValue he V J.1) :=
      jetValue_jetSmul (hc n) J.1
    show ∀ᵐ x ∂frameVolume e, L < τ x → jetValue he V (m J).1 x = 0
    rw [h2]
    filter_upwards [coeFn_lpSmul (hc n) (jetValue he V J.1)] with x hx hLx
    rw [hx, h0 n _ (hL.trans hLx.le), zero_smul]
  · exact (sub_eq_zero.1 ((map_sub Λ J (m J)).symm.trans (hΛ _ (hfarm J)))).symm
  · have h2 := hfar _ (hfarm J)
    have h3 := norm_le_diracOperator hτ h.isDiracSymbol hN (extendTwisted b) (J - m J).1
    have h4 : ‖extendTwisted b‖ ≤ |B| := norm_extendTwisted_le.trans (hB.trans (le_abs_self B))
    have h5 : ‖diracOperator he γ (extendTwisted b) (J - m J).1‖ =
      ‖twistedOperator ht h he b (J - m J)‖ := rfl
    have h6 : ‖jetValue he V (J - m J).1‖ = ‖twistedValue r V₀ he (J - m J)‖ := rfl
    have h7 : ‖J - m J‖ = ‖(J - m J).1‖ := rfl
    rw [h5, h6] at h3
    rw [h7]
    set t := ‖twistedOperator ht h he b (J - m J)‖
    have ht0 : 0 ≤ t := norm_nonneg _
    have h8 : ‖twistedValue r V₀ he (J - m J)‖ ≤ |C| * t :=
      h2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) ht0)
    have h9 := diracConstant_pos γ N
    calc _ ≤ diracConstant γ N * (1 + ‖extendTwisted b‖) *
          (t + ‖twistedValue r V₀ he (J - m J)‖) := h3
      _ ≤ diracConstant γ N * (1 + |B|) * (t + |C| * t) := by gcongr
      _ = diracConstant γ N * (1 + |B|) * (1 + |C|) * t := by ring
      _ ≤ A * t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht0
  · have h2 : K.1 ∈ supportedJets W he {x | R ≤ τ x} := mem_supportedJets_of_jetValue hτ (by
      have h2 : jetValue he W K.1 = g.1 - lpSmul W (hc n) g.1 := congrArg Subtype.val hK
      rw [h2]
      filter_upwards [Lp.coeFn_sub g.1 (lpSmul W (hc n) g.1), coeFn_lpSmul (hc n) g.1]
        with x h3 h4 hx
      rw [h3, Pi.sub_apply, h4, h1 n _ (by linarith), one_smul, sub_self])
    exact (hfar' K h2).trans (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_max_right _ _))
      (norm_nonneg _))
  · have h2 : ‖twistedSymbol ht h he (hc n) hG‖ ≤ (∑ i, ‖γ i‖) * (D / (n + 1)) :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => by
        refine norm_fieldMulL_apply_le (memLp_top_symbolAt he (hc n) γ) f.1
          (ae_of_all _ fun x _ => ?_)
        rw [symbolAt, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_left ((hsl n x).2 i) (norm_nonneg _)
    have h3 : 2 * ((C₀ + A) * ((∑ i, ‖γ i‖) * D)) ≤ n + 1 :=
      ((le_max_right _ _).trans_lt hn).le.trans (by linarith)
    calc _ ≤ 2 * ((C₀ + A) * ((∑ i, ‖γ i‖) * (D / (n + 1)))) := by gcongr
      _ = 2 * ((C₀ + A) * ((∑ i, ‖γ i‖) * D)) / (n + 1) := by ring
      _ ≤ 1 := (div_le_one hn0).2 h3

end FurtherProofs.PropertyP
