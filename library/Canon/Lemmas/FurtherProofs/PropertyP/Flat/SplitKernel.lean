/-
The kernels of an operator with a split field and of its formal adjoint.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.SplitField
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ProductFredholm
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedField
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.TwistedFields

/-!
# The cokernel of an operator with a split field

Let the field `p` of a frame split off from an operator `D` of Dirac type, and let `B` be a bounded
operator of order zero which is orthogonal to the derivatives along the field and anticommutes with
its symbol.  Then the symbol carries the kernel of `D - B` onto that of the formal adjoint of
`D + B`.  So the indices of `D - B` and `D + B` are opposite.

## Main definitions

* `FurtherProofs.PropertyP.symbolJets`: the symbol of a parallel field on twisted jets.
* `FurtherProofs.PropertyP.IsSplitTerm`: the conditions on `B`.

## Main results

* `FurtherProofs.PropertyP.IsSplitField.inner_jetDeriv`: the derivative along the field.
* `FurtherProofs.PropertyP.IsSplitField.finrank_ker_eq`: the two kernels.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace Quaternion
open Set Manifold MeasureTheory Module
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : ι → V →L[ℝ] W} {A : M → V →L[ℝ] W} {p : ι} {he : IsLocalFrameOn I E ∞ e univ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Constant fields of linear maps are bounded. -/
theorem isBoundedField_const (e : ι → (x : M) → TangentSpace I x) (L : V →L[ℝ] W) :
    IsBoundedField e fun _ : M => L :=
  ⟨contMDiff_const, ‖L‖, fun x => ⟨le_rfl, fun i => by
    rw [frameDeriv_fun_const, norm_zero]
    exact norm_nonneg _⟩⟩

namespace IsSplitField

variable (h : IsSplitField he γ A p)
include h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The formal adjoint after multiplication by the symbol of the field, in one point. -/
theorem adjoint_apply (hγ : IsDiracSymbol γ) (x : M) (v : V) (d : ι → V) :
    ∑ k, -ContinuousLinearMap.adjoint (γ k) (γ p (d k)) + (ContinuousLinearMap.adjoint (A x) -
        ∑ k, frameDivergence he k x • ContinuousLinearMap.adjoint (γ k)) (γ p v) =
      ContinuousLinearMap.adjoint (γ p) (∑ k, γ k (d k) + A x v) - (2 : ℝ) • d p := by
  refine ext_inner_right ℝ fun w => ?_
  have h1 : ∀ k, -⟪γ p (d k), γ k w⟫ = ⟪γ k (d k), γ p w⟫ - if k = p then 2 * ⟪d k, w⟫ else 0 :=
    fun k => by
      rw [← hγ.inner_add_inner k p (d k) w]
      ring
  have h2 := h.inner_sub_inner x v w
  simp only [inner_add_left, inner_sub_left, sum_inner, inner_neg_left, _root_.sub_apply,
    FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left, h1, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [real_inner_comm (A x v)] at h2
  linarith

variable {τ : M → ℝ} (hτ : IsExhaustion e τ)
include hτ

omit [FiniteDimensional ℝ W] in
/-- **The derivative along the field and the operator.** -/
theorem inner_jetDeriv (hγ : IsDiracSymbol γ) (hA : MemLp A ∞ (frameVolume e))
    (J : ↥(frameSobolevJets V he)) :
    ⟪fieldMulL (frameVolume e) (fun _ => γ p) (memLp_top_const (γ p)) (jetDeriv he V p J),
      diracOperator he γ (fieldMulL (frameVolume e) A hA) J⟫ = ‖jetDeriv he V p J‖ ^ 2 := by
  refine hτ.induction_on_smooth (P := fun J => ⟪fieldMulL (frameVolume e) (fun _ => γ p)
      (memLp_top_const (γ p)) (jetDeriv he V p J),
        diracOperator he γ (fieldMulL (frameVolume e) A hA) J⟫ = ‖jetDeriv he V p J‖ ^ 2)
    (isClosed_eq (((fieldMulL (frameVolume e) (fun _ => γ p)
      (memLp_top_const (γ p))).continuous.comp (jetDeriv he V p).continuous).inner
        (diracOperator he γ _).continuous) ((jetDeriv he V p).continuous.norm.pow 2))
          (fun J w hw hwc hJ => ?_) J
  have := isLocallyFiniteMeasure_frameVolume he
  have h1 : jetDeriv he V p J =ᵐ[frameVolume e] frameDeriv e p w := by
    filter_upwards [coeFn_jetDeriv (he := he) p J, hJ] with x hx hx'
    rw [hx, hx']
  have hp := contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn p)) hw
  have hpc := hasCompactSupport_frameDeriv e p hwc
  rw [norm_sq_eq_integral h1, L2.inner_def]
  have h2 : ∫ x, ‖frameDeriv e p w x‖ ^ 2 ∂frameVolume e =
      ∫ x, (‖frameDeriv e p w x‖ ^ 2 + ⟪γ p (frameDeriv e p w x), restOperator e γ A p w x⟫)
        ∂frameVolume e := by
    rw [integral_add (hp.continuous.memLp_of_hasCompactSupport hpc).norm.integrable_sq
      (h.integrable_inner_restOperator hp hpc hw), h.integral_inner_eq_zero hγ hw hwc, add_zero]
  rw [h2]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fieldMulL (memLp_top_const (γ p)) (jetDeriv he V p J), h1, hJ,
    coeFn_diracOperator_zero (γ := γ) J, coeFn_jetValue he J, coeFn_fieldMulL hA (jetValue he V J),
    Lp.coeFn_add (diracOperator he γ 0 J) (fieldMulL (frameVolume e) A hA (jetValue he V J))]
    with x a1 a2 a3 a4 a5 a6 a7
  rw [diracOperator_eq_add, a7, Pi.add_apply, a1, a2, a4, a6, a5, a3,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ p), add_assoc, inner_add_right, hγ.inner_map_map,
    real_inner_self_eq_norm_sq]
  rfl

end IsSplitField

variable {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {r : G → V →L[ℝ] V}
  {V₀ : Submodule ℝ V} {s : G → W →L[ℝ] W} {W₀ : Submodule ℝ W}

omit [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  [Fintype ι] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The symbol as a constant field. -/
theorem IsTwistedSymbol.isTwistedField (hs : IsTwistedSymbol γ r V₀ s W₀) (p : ι) :
    IsTwistedField (fun _ : M => γ p) r V₀ s W₀ :=
  ⟨fun _ v hv => (hs.mem_iff p v).2 hv, fun g _ v => hs.map_map p g v⟩

omit [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  [Fintype ι] in
/-- The adjoint of the symbol as a constant field. -/
theorem IsTwistedSymbol.isTwistedField_adjoint (hs : IsTwistedSymbol γ r V₀ s W₀) (p : ι) :
    IsTwistedField (fun _ : M => ContinuousLinearMap.adjoint (γ p)) s W₀ r V₀ :=
  (hs.isTwistedField p).adjoint hs.source hs.target fun _ w hw => by
    rw [← hs.mem_iff p, hs.isDiracSymbol.apply_adjoint_apply]
    exact hw

variable (ht : IsTwist e q) (hs : IsTwistedSymbol γ r V₀ s W₀)

variable (p) in
/-- Multiplication of jets by the symbol of a field. -/
def symbolJets (he : IsLocalFrameOn I E ∞ e univ) : TwistedJets r V₀ he →L[ℝ] TwistedJets s W₀ he :=
  twistedJetMul he ht (isBoundedField_const e (γ p)) (hs.isTwistedField p)

omit [SigmaCompactSpace M] in
/-- The values of the jets multiplied by the symbol. -/
theorem coeFn_symbolJets (J : TwistedJets r V₀ he) : (symbolJets p ht hs he J).1.1 =ᵐ[frameVolume e]
    fun x => (γ p (J.1.1 x).1, fun i => γ p ((J.1.1 x).2 i)) := by
  filter_upwards [coeFn_twistedJetMul he ht (isBoundedField_const e (γ p)) (hs.isTwistedField p) J]
    with x hx
  refine hx.trans ?_
  simp [frameDeriv_fun_const]

omit [SigmaCompactSpace M] in
/-- Multiplication by the symbol is bijective. -/
theorem bijective_symbolJets : Function.Bijective (symbolJets p ht hs he) := by
  have hγ := hs.isDiracSymbol
  set S := twistedJetMul he ht (isBoundedField_const e (ContinuousLinearMap.adjoint (γ p)))
    (hs.isTwistedField_adjoint p) with hS
  refine Function.bijective_iff_has_inverse.2 ⟨S, fun J => ?_, fun K => ?_⟩
  · refine Subtype.ext (Subtype.ext (Lp.ext ?_))
    filter_upwards [coeFn_symbolJets (p := p) ht hs J, coeFn_twistedJetMul he ht
      (isBoundedField_const e _) (hs.isTwistedField_adjoint p) (symbolJets p ht hs he J)]
      with x a1 a2
    rw [a2, a1]
    simp [frameDeriv_fun_const, hγ.adjoint_apply_apply]
  · refine Subtype.ext (Subtype.ext (Lp.ext ?_))
    filter_upwards [coeFn_symbolJets (p := p) ht hs (S K), coeFn_twistedJetMul he ht
      (isBoundedField_const e _) (hs.isTwistedField_adjoint p) K] with x a1 a2
    rw [a1, a2]
    simp [frameDeriv_fun_const, hγ.apply_adjoint_apply]

variable [Fintype G] {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
  (hA : MemLp A ∞ (frameVolume e)) (hA' : IsTwistedField A r V₀ s W₀)
  (hm : ∀ x, ∀ w ∈ W₀, ContinuousLinearMap.adjoint (A x) w ∈ V₀)
  {B : TwistedLp r V₀ 2 (frameVolume e) →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)}

variable (γ p he B) in
/-- The operator `B` is orthogonal to the derivatives along the field `p` and anticommutes with its
symbol. -/
structure IsSplitTerm : Prop where
  inner_jetDeriv_eq_zero (J : TwistedJets r V₀ he) (u : TwistedLp r V₀ 2 (frameVolume e)) :
    ⟪fieldMulL (frameVolume e) (fun _ => γ p) (memLp_top_const (γ p)) (jetDeriv he V p J.1),
      (B u).1⟫ = 0
  inner_eq_neg (u v : TwistedLp r V₀ 2 (frameVolume e)) :
    ⟪fieldMulL (frameVolume e) (fun _ => γ p) (memLp_top_const (γ p)) u.1, (B v).1⟫ =
      -⟪fieldMulL (frameVolume e) (fun _ => γ p) (memLp_top_const (γ p)) v.1, (B u).1⟫

omit [SigmaCompactSpace M] [Fintype G] in
/-- The adjoint of the term after the symbol. -/
theorem IsSplitTerm.coe_adjoint_symbolJets (hB : IsSplitTerm γ p he B) (J : TwistedJets r V₀ he) :
    (ContinuousLinearMap.adjoint B (twistedValue s W₀ he (symbolJets p ht hs he J))).1 =
      -fieldMulL (frameVolume e) _ (memLp_top_adjoint (memLp_top_const (γ p)))
        (B (twistedValue r V₀ he J)).1 := by
  set u := twistedValue r V₀ he J
  set z := twistedField (frameVolume e) _ (memLp_top_adjoint (memLp_top_const (γ p)))
    (hs.isTwistedField_adjoint p) (B u)
  have h1 : (twistedValue s W₀ he (symbolJets p ht hs he J)).1 =
      fieldMulL (frameVolume e) (fun _ => γ p) (memLp_top_const (γ p)) u.1 := by
    refine Lp.ext ?_
    filter_upwards [coeFn_jetValue he (symbolJets p ht hs he J).1,
      coeFn_symbolJets (p := p) ht hs J, coeFn_fieldMulL (memLp_top_const (γ p)) u.1,
      coeFn_jetValue he J.1] with x a1 a2 a3 a4
    refine a1.trans (Eq.trans ?_ a3.symm)
    rw [a2]
    exact congrArg (γ p) a4.symm
  refine congrArg Subtype.val (ext_inner_right ℝ (x := ContinuousLinearMap.adjoint B
    (twistedValue s W₀ he (symbolJets p ht hs he J))) (y := -z) fun v => ?_)
  rw [ContinuousLinearMap.adjoint_inner_left, inner_neg_left]
  refine (congrArg (inner ℝ · (B v).1) h1).trans ((hB.inner_eq_neg u v).trans (congrArg Neg.neg ?_))
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_fieldMulL, real_inner_comm]
  rfl

namespace IsSplitField

variable (h : IsSplitField he γ A p)
include h

include hm in
/-- **The formal adjoint after multiplication by the symbol of the field.** -/
theorem coe_twistedAdjoint_symbolJets (J : TwistedJets r V₀ he) :
    (twistedAdjoint ht hs hN (twistedField (frameVolume e) A hA hA') (symbolJets p ht hs he J)).1 =
      fieldMulL (frameVolume e) _ (memLp_top_adjoint (memLp_top_const (γ p)))
        (twistedOperator ht hs he (twistedField (frameVolume e) A hA hA') J).1 -
          (2 : ℝ) • jetDeriv he V p J.1 := by
  refine Lp.ext ?_
  set T := (twistedOperator ht hs he (twistedField (frameVolume e) A hA hA') J).1
  filter_upwards [coeFn_twistedAdjoint ht hs hN hA hA' hm (symbolJets p ht hs he J),
    coeFn_symbolJets (p := p) ht hs J,
    Lp.coeFn_sub (fieldMulL (frameVolume e) _ (memLp_top_adjoint (memLp_top_const (γ p))) T)
      ((2 : ℝ) • jetDeriv he V p J.1), Lp.coeFn_smul (2 : ℝ) (jetDeriv he V p J.1),
    coeFn_fieldMulL (memLp_top_adjoint (memLp_top_const (γ p))) T,
    coeFn_twistedOperator ht hs hA hA' J, coeFn_jetDeriv (he := he) p J.1]
    with x a1 a2 a3 a4 a5 a6 a7
  rw [a1, a2, a3, Pi.sub_apply, a5, a6, a4, Pi.smul_apply, a7]
  exact h.adjoint_apply hs.isDiracSymbol x _ _

include hm in
/-- The formal adjoint of the operator with a further term. -/
theorem coe_twistedAdjoint_add_symbolJets (hB : IsSplitTerm γ p he B) (J : TwistedJets r V₀ he) :
    (twistedAdjoint ht hs hN (twistedField (frameVolume e) A hA hA' + B)
      (symbolJets p ht hs he J)).1 =
      fieldMulL (frameVolume e) _ (memLp_top_adjoint (memLp_top_const (γ p)))
        (twistedOperator ht hs he (twistedField (frameVolume e) A hA hA' - B) J).1 -
          (2 : ℝ) • jetDeriv he V p J.1 := by
  have h1 := h.coe_twistedAdjoint_symbolJets ht hs hN hA hA' hm J
  have h2 := hB.coe_adjoint_symbolJets ht hs J
  rw [twistedAdjoint_add, sub_eq_add_neg (twistedField (frameVolume e) A hA hA'),
    twistedOperator_add]
  refine (congrArg₂ (· + ·) h1 h2).trans ?_
  refine Eq.trans ?_ (congrArg (· - (2 : ℝ) • jetDeriv he V p J.1) (map_add (fieldMulL
    (frameVolume e) _ (memLp_top_adjoint (memLp_top_const (γ p)))) (twistedOperator ht hs he
      (twistedField (frameVolume e) A hA hA') J).1 (-(B (twistedValue r V₀ he J)).1)).symm)
  rw [map_neg]
  abel

/-- The derivative along the field and the operator with a further term. -/
theorem inner_jetDeriv_sub {τ : M → ℝ} (hτ : IsExhaustion e τ) (hB : IsSplitTerm γ p he B)
    (J : TwistedJets r V₀ he) :
    ⟪fieldMulL (frameVolume e) (fun _ => γ p) (memLp_top_const (γ p)) (jetDeriv he V p J.1),
      (twistedOperator ht hs he (twistedField (frameVolume e) A hA hA' - B) J).1⟫ =
        ‖jetDeriv he V p J.1‖ ^ 2 := by
  have h1 : (twistedOperator ht hs he (twistedField (frameVolume e) A hA hA' - B) J).1 =
      diracOperator he γ (fieldMulL (frameVolume e) A hA) J.1 - (B (twistedValue r V₀ he J)).1 := by
    refine (coe_twistedOperator ht hs J).trans (Eq.trans ?_ (congrArg (· - _)
      (diracOperator_eq_add (he := he) (γ := γ) (B := fieldMulL (frameVolume e) A hA) J.1).symm))
    exact (add_sub_assoc _ _ _).symm
  rw [h1, inner_sub_right, h.inner_jetDeriv hτ hs.isDiracSymbol hA, hB.inner_jetDeriv_eq_zero,
    sub_zero]

include hm in
/-- **The symbol of the field carries the kernel to the cokernel.** -/
theorem finrank_ker_eq {τ : M → ℝ} (hτ : IsExhaustion e τ) (hB : IsSplitTerm γ p he B) :
    finrank ℝ (twistedAdjoint ht hs hN (twistedField (frameVolume e) A hA hA' + B)).ker =
      finrank ℝ (twistedOperator ht hs he (twistedField (frameVolume e) A hA hA' - B)).ker := by
  have hb := bijective_symbolJets (p := p) (he := he) ht hs
  have hmap : (twistedOperator ht hs he (twistedField (frameVolume e) A hA hA' - B)).ker.map
      (symbolJets p ht hs he).toLinearMap =
        (twistedAdjoint ht hs hN (twistedField (frameVolume e) A hA hA' + B)).ker := by
    have key := h.coe_twistedAdjoint_add_symbolJets ht hs hN hA hA' hm hB
    have horth := h.inner_jetDeriv_sub ht hs hA hA' hτ hB
    refine le_antisymm ?_ fun K hK => ?_
    · rintro _ ⟨J, hJ, rfl⟩
      have h0 : (twistedOperator ht hs he (twistedField (frameVolume e) A hA hA' - B) J).1 = 0 :=
        congrArg Subtype.val hJ
      have h1 := horth J
      have h2 := key J
      rw [h0, inner_zero_right] at h1
      rw [h0, map_zero, norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1.symm), smul_zero,
        sub_zero] at h2
      exact Subtype.ext h2
    · obtain ⟨J, rfl⟩ := hb.2 K
      have h0 : (twistedAdjoint ht hs hN (twistedField (frameVolume e) A hA hA' + B)
        (symbolJets p ht hs he J)).1 = 0 := congrArg Subtype.val hK
      have h1 := sub_eq_zero.1 ((key J).symm.trans h0)
      have h2 := horth J
      rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_fieldMulL, h1, real_inner_smul_right,
        real_inner_self_eq_norm_sq] at h2
      rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith :
        ‖jetDeriv he V p J.1‖ ^ 2 = 0)), smul_zero] at h1
      refine ⟨J, Subtype.ext (Lp.ext ?_), rfl⟩
      set T := (twistedOperator ht hs he (twistedField (frameVolume e) A hA hA' - B) J).1
      filter_upwards [coeFn_fieldMulL (memLp_top_adjoint (memLp_top_const (γ p))) T,
        Lp.coeFn_zero V 2 (frameVolume e), Lp.coeFn_zero W 2 (frameVolume e)] with x a1 a2 a3
      rw [h1, a2] at a1
      refine (hs.isDiracSymbol.apply_adjoint_apply p (T x)).symm.trans (Eq.trans ?_ a3.symm)
      rw [← a1]
      exact map_zero _
  rw [← hmap]
  exact (Submodule.equivMapOfInjective _ hb.1 _).finrank_eq.symm

end IsSplitField

end FurtherProofs.PropertyP
