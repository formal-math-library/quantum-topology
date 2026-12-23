/-
Operators of Dirac type on the twisted functions of a framed manifold with ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.EndEstimate
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedReducing

/-!
# Operators on twisted functions

A symbol of Dirac type with symmetry and a bounded operator `b` on the square integrable twisted
functions give an operator from the twisted functions of class `L²_1` to those of class `L²`, and a
formal adjoint.  If the manifold has an exhaustion which the group preserves, `b` commutes far out
with its functions, and both operators are bounded below on functions with support far out, then the
operator is Fredholm, and its cokernel is the kernel of the formal adjoint.

## Main definitions

* `FurtherProofs.PropertyP.twistedOperator`: the operator.
* `FurtherProofs.PropertyP.twistedAdjoint`: the formal adjoint.
* `FurtherProofs.PropertyP.twistedSmul`: the product with an invariant function.

## Main results

* `FurtherProofs.PropertyP.range_twistedOperator_eq_top_iff`: when the operator is onto.
* `FurtherProofs.PropertyP.isFredholm_twistedOperator`: the Fredholm property and the index.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace Quaternion
open Set Manifold MeasureTheory Module Filter
open SeibergWitten (jetValue coeFn_jetValue)
open ContinuousLinearMap (IsFredholm)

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
  {s : G → W →L[ℝ] W} {W₀ : Submodule ℝ W} {γ : ι → V →L[ℝ] W} {q : G → ℍ[ℝ]}
  {b : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)}

instance {X : Type*} [MeasurableSpace X] [MulAction G X] {μ : Measure X} :
    CompleteSpace ↥(twistedLp r V₀ 2 μ) :=
  (isClosed_twistedLp V₀.closed_of_finiteDimensional).completeSpace_coe

instance {X : Type*} [MeasurableSpace X] [MulAction G X] {μ : Measure X} :
    InnerProductSpace ℝ (TwistedLp r V₀ 2 μ) :=
  inferInstanceAs (InnerProductSpace ℝ ↥(twistedLp r V₀ 2 μ))

omit [FiniteDimensional ℝ V] in
/-- The norm of a twisted function. -/
theorem norm_eq_norm_coe {X : Type*} [MeasurableSpace X] [MulAction G X] {μ : Measure X}
    (f : TwistedLp r V₀ 2 μ) : ‖f‖ = ‖f.1‖ := rfl

/-- An operator on twisted functions, extended by zero on the orthogonal complement. -/
def extendTwisted
    (b : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)) :
    Lp V 2 (frameVolume e) →L[ℝ] Lp W 2 (frameVolume e) :=
  (twistedLp s W₀ 2 (frameVolume e)).subtypeL ∘L b ∘L
    (twistedLp r V₀ 2 (frameVolume e)).orthogonalProjectionOnto

omit [FiniteDimensional ℝ W] in
/-- The extension on twisted functions. -/
theorem extendTwisted_apply (f : TwistedLp r V₀ 2 (frameVolume e)) :
    extendTwisted b f.1 = (b f).1 :=
  congrArg (fun g => (b g).1) (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self f)

/-- The adjoint of the extension is the extension of the adjoint. -/
theorem adjoint_extendTwisted :
    ContinuousLinearMap.adjoint (extendTwisted b) =
      extendTwisted (ContinuousLinearMap.adjoint b) := by
  have h (b : ↥(twistedLp r V₀ 2 (frameVolume e)) →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e))) :
      ContinuousLinearMap.adjoint ((twistedLp s W₀ 2 (frameVolume e)).subtypeL ∘L b ∘L
        (twistedLp r V₀ 2 (frameVolume e)).orthogonalProjectionOnto) =
      (twistedLp r V₀ 2 (frameVolume e)).subtypeL ∘L ContinuousLinearMap.adjoint b ∘L
        (twistedLp s W₀ 2 (frameVolume e)).orthogonalProjectionOnto := by
    simp only [ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL,
      Submodule.adjoint_orthogonalProjectionOnto, ContinuousLinearMap.comp_assoc]
  exact h b

/-- The field `A` of linear maps is compatible with the actions on values and with the subspaces. -/
structure IsTwistedField (A : M → V →L[ℝ] W) (r : G → V →L[ℝ] V) (V₀ : Submodule ℝ V)
    (s : G → W →L[ℝ] W) (W₀ : Submodule ℝ W) : Prop where
  mem (x : M) (v : V) : v ∈ V₀ → A x v ∈ W₀
  smul (g : G) (x : M) (v : V) : A (g • x) (r g v) = s g (A x v)

/-- Multiplication of twisted functions by a field. -/
def twistedField (μ : Measure M) (A : M → V →L[ℝ] W) (hA : MemLp A ∞ μ)
    (h : IsTwistedField A r V₀ s W₀) : TwistedLp r V₀ 2 μ →L[ℝ] TwistedLp s W₀ 2 μ :=
  (fieldMulL μ A hA ∘L (twistedLp r V₀ 2 μ).subtypeL).codRestrict _ fun f => by
    obtain ⟨f', hf, hf'⟩ := f.2
    refine ⟨fun x => A x (f' x), ?_, fun x => h.mem x _ (hf'.mem x), fun g x => ?_⟩
    · filter_upwards [coeFn_fieldMulL hA f.1, hf] with x h1 h2
      exact h1.trans (by rw [h2])
    · rw [hf'.smul, h.smul]

variable [BoundarylessManifold I M]

variable (r V₀) in
/-- The value of a twisted jet. -/
def twistedValue (he : IsLocalFrameOn I E ∞ e univ) :
    TwistedJets r V₀ he →L[ℝ] TwistedLp r V₀ 2 (frameVolume e) :=
  (jetValue he V ∘L (twistedJets r V₀ he).subtypeL).codRestrict _
    fun J => jetValue_mem_twistedLp J.2

variable [Fintype G] [SigmaCompactSpace M] [DecidableEq ι]

/-- **The twisted functions reduce the operator.** -/
theorem isReducing_diracOperator (ht : IsTwist e q) (h : IsTwistedSymbol γ r V₀ s W₀)
    {he : IsLocalFrameOn I E ∞ e univ}
    (b : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)) :
    IsReducing (jetValue he V) (diracOperator he γ (extendTwisted b))
      (twistedLp r V₀ 2 (frameVolume e)) (twistedLp s W₀ 2 (frameVolume e)) := by
  intro J
  obtain ⟨J', h1, h2, h3, h4⟩ := isReducing_twistedLp ht h (he := he) J
  have h5 : extendTwisted b (jetValue he V J) = extendTwisted b (jetValue he V J') := by
    refine congrArg (fun g => (b g).1) ?_
    rw [← sub_eq_zero, ← map_sub]
    exact Submodule.orthogonalProjectionOnto_eq_zero_iff.2 h2
  refine ⟨J', h1, h2, ?_, ?_⟩
  · rw [diracOperator_eq_add]
    exact Submodule.add_mem _ h3 (b _).2
  · rw [diracOperator_eq_add, diracOperator_eq_add J', h5, add_sub_add_right_eq_sub]
    exact h4

variable [T2Space M]

/-- **The operator on twisted functions** with the symbol `γ` and the part `b` of order zero. -/
def twistedOperator (ht : IsTwist e q) (h : IsTwistedSymbol γ r V₀ s W₀)
    (he : IsLocalFrameOn I E ∞ e univ)
    (b : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)) :
    TwistedJets r V₀ he →L[ℝ] TwistedLp s W₀ 2 (frameVolume e) :=
  (diracOperator he γ (extendTwisted b) ∘L (twistedJets r V₀ he).subtypeL).codRestrict _ fun J =>
    (isReducing_diracOperator ht h b).map_mem (injective_jetValue he) (jetValue_mem_twistedLp J.2)

/-- The values of the operator. -/
theorem coe_twistedOperator (ht : IsTwist e q) (h : IsTwistedSymbol γ r V₀ s W₀)
    {he : IsLocalFrameOn I E ∞ e univ} (J : TwistedJets r V₀ he) :
    (twistedOperator ht h he b J).1 =
      diracOperator he γ 0 J.1 + (b (twistedValue r V₀ he J)).1 := by
  rw [← extendTwisted_apply]
  exact diracOperator_eq_add J.1

omit [Fintype G] [SigmaCompactSpace M] [BoundarylessManifold I M] [T2Space M] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The field in the formal adjoint given by the divergences is compatible with the actions. -/
theorem isTwistedField_divergence (ht : IsTwist e q) (h : IsTwistedSymbol γ r V₀ s W₀)
    (he : IsLocalFrameOn I E ∞ e univ) :
    IsTwistedField (fun x => ∑ i, frameDivergence he i x • ContinuousLinearMap.adjoint (γ i))
      s W₀ r V₀ where
  mem x v hv := by
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine V₀.sum_mem fun i _ => V₀.smul_mem _ ?_
    have h1 := (h.adjoint.mem_iff i v).2 hv
    rwa [_root_.neg_apply, neg_mem_iff] at h1
  smul g x v := by
    have := FiniteDimensional.complete ℝ E
    simp only [FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, map_sum, map_smul,
      ht.frameDivergence_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := h.adjoint.map_map i g v
    rw [_root_.neg_apply, _root_.neg_apply, map_neg, neg_inj] at h1
    rw [h1]

variable {N : ℝ} {he : IsLocalFrameOn I E ∞ e univ}

/-- **The formal adjoint on twisted functions.** -/
def twistedAdjoint (ht : IsTwist e q) (h : IsTwistedSymbol γ r V₀ s W₀)
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (b : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)) :
    TwistedJets s W₀ he →L[ℝ] TwistedLp r V₀ 2 (frameVolume e) :=
  twistedOperator ht h.adjoint he (ContinuousLinearMap.adjoint b -
    twistedField (frameVolume e) _ (memLp_top_divergence hN γ) (isTwistedField_divergence ht h he))

/-- It is the restriction of the formal adjoint. -/
theorem coe_twistedAdjoint (ht : IsTwist e q) (h : IsTwistedSymbol γ r V₀ s W₀)
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (K : TwistedJets s W₀ he) :
    (twistedAdjoint ht h hN b K).1 = formalAdjoint hN γ (extendTwisted b) K.1 := by
  refine (coe_twistedOperator ht h.adjoint K).trans
    (Eq.trans (congrArg (diracOperator he _ 0 K.1 + ·) ?_) (diracOperator_eq_add K.1).symm)
  rw [adjoint_extendTwisted]
  exact congrArg (· - _)
    (extendTwisted_apply (b := ContinuousLinearMap.adjoint b) (twistedValue s W₀ he K)).symm

/-- **Green's identity on twisted functions.** -/
theorem inner_twistedOperator {τ : M → ℝ} (hτ : IsExhaustion e τ) (ht : IsTwist e q)
    (h : IsTwistedSymbol γ r V₀ s W₀) (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (J : TwistedJets r V₀ he) (K : TwistedJets s W₀ he) :
    ⟪twistedOperator ht h he b J, twistedValue s W₀ he K⟫ =
      ⟪twistedValue r V₀ he J, twistedAdjoint ht h hN b K⟫ :=
  (inner_diracOperator hτ hN J.1 K.1).trans
    (congrArg (inner ℝ (jetValue he V J.1)) (coe_twistedAdjoint ht h hN K).symm)

/-- **The orthogonal complement of the range is the kernel of the formal adjoint.** -/
theorem mem_orthogonal_range_twistedOperator {τ : M → ℝ} (hτ : IsExhaustion e τ) (ht : IsTwist e q)
    (h : IsTwistedSymbol γ r V₀ s W₀) (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (w : TwistedLp s W₀ 2 (frameVolume e)) :
    w ∈ ((twistedOperator ht h he b).range : Submodule ℝ _)ᗮ ↔
      ∃ K ∈ (twistedAdjoint ht h hN b).ker, twistedValue s W₀ he K = w := by
  refine ((isAdjointPair_diracOperator hτ h.isDiracSymbol hN (extendTwisted b)).mem_orthogonal_range
    (isReducing_diracOperator ht h b) (mem_twistedJets_iff ht h.source)
    (mem_twistedJets_iff ht h.target) (D := twistedOperator ht h he b) (fun _ => rfl)
    (D' := twistedAdjoint ht h hN b) (coe_twistedAdjoint ht h hN) w).trans
    (exists_congr fun K => and_congr_right fun _ => ?_)
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- **A Fredholm operator is onto if the kernel of the formal adjoint vanishes.** -/
theorem range_twistedOperator_eq_top_iff {τ : M → ℝ} (hτ : IsExhaustion e τ) (ht : IsTwist e q)
    (h : IsTwistedSymbol γ r V₀ s W₀) (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (hF : IsFredholm (twistedOperator ht h he b)) :
    (twistedOperator ht h he b).range = ⊤ ↔ (twistedAdjoint ht h hN b).ker = ⊥ := by
  have : CompleteSpace ↥(twistedOperator ht h he b).range := hF.isClosed_range.completeSpace_coe
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff, Submodule.eq_bot_iff]
  constructor
  · intro h0 K hK
    have h1 := h0 _ ((mem_orthogonal_range_twistedOperator hτ ht h hN _).2 ⟨K, hK, rfl⟩)
    exact Subtype.ext (injective_jetValue he ((congrArg Subtype.val h1).trans (map_zero _).symm))
  · intro h0 w hw
    obtain ⟨K, hK, rfl⟩ := (mem_orthogonal_range_twistedOperator hτ ht h hN w).1 hw
    rw [h0 K hK, map_zero]

omit [Fintype G] [SigmaCompactSpace M] [BoundarylessManifold I M] [T2Space M] [DecidableEq ι] in
/-- Products of twisted functions with invariant functions. -/
theorem lpSmul_mem_twistedLp {θ : M → ℝ} (hθ : IsBoundedCutoff e θ)
    (hθG : ∀ (g : G) (x : M), θ (g • x) = θ x) {f : Lp V 2 (frameVolume e)}
    (hf : f ∈ twistedLp r V₀ 2 (frameVolume e)) :
    lpSmul V hθ f ∈ twistedLp r V₀ 2 (frameVolume e) := by
  obtain ⟨f', hf, hf'⟩ := hf
  refine ⟨fun x => θ x • f' x, ?_, fun x => V₀.smul_mem _ (hf'.mem x), fun g x => ?_⟩
  · filter_upwards [coeFn_lpSmul hθ f, hf] with x h1 h2
    rw [h1, h2]
  · rw [hθG, hf'.smul, map_smul]

/-- Products of twisted functions with an invariant function, as a linear map. -/
def twistedSmul {θ : M → ℝ} (hθ : IsBoundedCutoff e θ)
    (hθG : ∀ (g : G) (x : M), θ (g • x) = θ x) :
    TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp r V₀ 2 (frameVolume e) :=
  (lpSmul V hθ ∘L (twistedLp r V₀ 2 (frameVolume e)).subtypeL).codRestrict _ fun f =>
    lpSmul_mem_twistedLp hθ hθG f.2

omit [Fintype G] [SigmaCompactSpace M] [BoundarylessManifold I M] [T2Space M] [DecidableEq ι] in
/-- The projection onto the twisted functions commutes with invariant functions. -/
theorem orthogonalProjectionOnto_lpSmul {θ : M → ℝ} (hθ : IsBoundedCutoff e θ)
    (hθG : ∀ (g : G) (x : M), θ (g • x) = θ x) (f : Lp V 2 (frameVolume e)) :
    ((twistedLp r V₀ 2 (frameVolume e)).orthogonalProjectionOnto (lpSmul V hθ f) :
        Lp V 2 (frameVolume e)) =
      lpSmul V hθ ((twistedLp r V₀ 2 (frameVolume e)).orthogonalProjectionOnto f) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (lpSmul_mem_twistedLp hθ hθG (Subtype.prop _)) fun w hw => ?_
  rw [← map_sub, inner_lpSmul]
  exact (Submodule.mem_orthogonal' _ _).1 (Submodule.sub_starProjection_mem_orthogonal f) _
    (lpSmul_mem_twistedLp hθ hθG hw)

omit [Fintype G] [SigmaCompactSpace M] [BoundarylessManifold I M] [T2Space M] [DecidableEq ι] in
/-- The extension of an operator which commutes far out with functions of `τ`. -/
theorem isLayered_extendTwisted {τ : M → ℝ} (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) {R : ℝ}
    (hb : ∀ (ψ : ℝ → ℝ) (hψ : IsBoundedCutoff e fun x => ψ (τ x)), (∀ t ≤ R, ψ t = 0) →
      ∀ f f' : TwistedLp r V₀ 2 (frameVolume e), f'.1 = lpSmul V hψ f.1 →
        (b f').1 = lpSmul W hψ (b f).1) : IsLayered τ (extendTwisted b) :=
  ⟨R, fun ψ hψ h0 f => hb ψ hψ h0 _ _
    (orthogonalProjectionOnto_lpSmul hψ (fun g x => by rw [hτG]) f)⟩

omit [Fintype G] [SigmaCompactSpace M] [BoundarylessManifold I M] [T2Space M] [DecidableEq ι] in
/-- Multiplication by a field commutes with functions. -/
theorem isLayered_twistedField {τ : M → ℝ} (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x)
    {A : M → V →L[ℝ] W} (hA : MemLp A ∞ (frameVolume e)) (h : IsTwistedField A r V₀ s W₀) :
    IsLayered τ (extendTwisted (twistedField (frameVolume e) A hA h)) := by
  obtain ⟨R, hR⟩ := isLayered_fieldMulL hA τ
  exact isLayered_extendTwisted hτG fun ψ hψ h0 f f' hf => by
    show fieldMulL (frameVolume e) A hA f'.1 = lpSmul W hψ (fieldMulL (frameVolume e) A hA f.1)
    rw [hf, hR ψ hψ h0]

/-- The operator is bounded below on the twisted functions with support far out. -/
def IsCoerciveFarOut (τ : M → ℝ)
    (T : TwistedJets r V₀ he →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)) : Prop :=
  ∃ R C : ℝ, ∀ J : TwistedJets r V₀ he, J.1 ∈ supportedJets V he {x | R ≤ τ x} →
    ‖twistedValue r V₀ he J‖ ≤ C * ‖T J‖

/-- **The operator on twisted functions is Fredholm** if its part of order zero commutes far out
with functions of the invariant exhaustion `τ` and if it and its formal adjoint are bounded below
far out.  The index is the difference of the dimensions of the two kernels. -/
theorem isFredholm_twistedOperator {τ : M → ℝ} (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (ht : IsTwist e q)
    (h : IsTwistedSymbol γ r V₀ s W₀) (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (hb : IsLayered τ (extendTwisted b)) (hc : IsCoerciveFarOut τ (twistedOperator ht h he b))
    (hc' : IsCoerciveFarOut τ (twistedAdjoint ht h hN b)) :
    IsFredholm (twistedOperator ht h he b) ∧ (twistedOperator ht h he b).toLinearMap.index =
      (finrank ℝ (twistedOperator ht h he b).ker : ℤ) -
        finrank ℝ (twistedAdjoint ht h hN b).ker := by
  have := completeSpace_frameSobolevJets (V := V) he
  have := completeSpace_frameSobolevJets (V := W) he
  obtain ⟨R, C, hC⟩ := hc
  obtain ⟨θ, hθ, C₁, hθc, hC₁⟩ := exists_norm_le_of_farOut (𝒥 := twistedJets r V₀ he)
    (B := extendTwisted b) (γ := γ) (fun J hJ => hC ⟨J, hJ⟩) hτ h.isDiracSymbol hN hb
    fun ψ hψ J hJ => (mem_twistedJets_iff ht h.source _).2 (by
      rw [jetValue_jetSmul]
      exact lpSmul_mem_twistedLp hψ (fun g x => by rw [hτG]) (jetValue_mem_twistedLp hJ))
  have hlay : IsLayered τ (ContinuousLinearMap.adjoint (extendTwisted b) -
      fieldMulL (frameVolume e) _ (memLp_top_divergence hN γ)) := by
    rw [sub_eq_add_neg]
    exact hb.adjoint.add (isLayered_fieldMulL _ τ).neg
  obtain ⟨R', C', hC'⟩ := hc'
  have hn (K : TwistedJets s W₀ he) :
      ‖twistedAdjoint ht h hN b K‖ = ‖formalAdjoint hN γ (extendTwisted b) K.1‖ := by
    rw [norm_eq_norm_coe, coe_twistedAdjoint]
  have hC'' (K : ↥(frameSobolevJets W he)) (hK : K ∈ twistedJets s W₀ he)
      (hK' : K ∈ supportedJets W he {x | R' ≤ τ x}) :
      ‖jetValue he W K‖ ≤ C' * ‖formalAdjoint hN γ (extendTwisted b) K‖ := by
    rw [← hn ⟨K, hK⟩]
    exact hC' ⟨K, hK⟩ hK'
  obtain ⟨θ', hθ', C₂, hθc', hC₂⟩ := exists_norm_le_of_farOut (𝒥 := twistedJets s W₀ he)
    (B := ContinuousLinearMap.adjoint (extendTwisted b) -
      fieldMulL (frameVolume e) _ (memLp_top_divergence hN γ))
    (γ := fun i => -ContinuousLinearMap.adjoint (γ i)) hC'' hτ h.adjoint.isDiracSymbol hN
    hlay fun ψ hψ J hJ => (mem_twistedJets_iff ht h.target _).2 (by
      rw [jetValue_jetSmul]
      exact lpSmul_mem_twistedLp hψ (fun g x => by rw [hτG]) (jetValue_mem_twistedLp hJ))
  have key := (isAdjointPair_diracOperator hτ h.isDiracSymbol hN (extendTwisted b)).isFredholm
    (isReducing_diracOperator ht h b) (mem_twistedJets_iff ht h.source)
    (mem_twistedJets_iff ht h.target)
    (D := (twistedOperator ht h he b : ↥(twistedJets r V₀ he) →L[ℝ]
      ↥(twistedLp s W₀ 2 (frameVolume e)))) (fun _ => rfl)
    (D' := (twistedAdjoint ht h hN b : ↥(twistedJets s W₀ he) →L[ℝ]
      ↥(twistedLp r V₀ 2 (frameVolume e)))) (coe_twistedAdjoint ht h hN)
    (isClosed_twistedLp V₀.closed_of_finiteDimensional)
    (isClosed_twistedLp W₀.closed_of_finiteDimensional)
    (isCompactOperator_jetValue_jetSmul hθ hθc) hC₁ (isCompactOperator_jetValue_jetSmul hθ' hθc')
    hC₂
  exact key

end FurtherProofs.PropertyP
