/-
Operators of Dirac type with a bounded part of order zero on framed manifolds.
-/
import Canon.Lemmas.Manifold.FrameDiracType.Garding
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.DiracSymbol
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Exhaustion

/-!
# Operators of Dirac type

On a framed manifold, compact or not, a symbol `γ` of Dirac type and a bounded operator `B` on
square integrable functions, not necessarily local, give the operator `u ↦ ∑ i, γ i (e i u) + B u`
from `L²_1` to `L²`.  Cut-offs commute with the principal part up to the symbol of their
differential.  When the frame has a proper function with bounded derivatives and bounded structure
functions, the principal part and the value bound the jet.

## Main definitions

* `FurtherProofs.PropertyP.diracOperator`: the operator.
* `FurtherProofs.PropertyP.lpSmul`, `FurtherProofs.PropertyP.lpSymbol`: multiplication by a
  cut-off and by the symbol of its differential.

## Main results

* `FurtherProofs.PropertyP.diracOperator_jetSmul`: the commutation with cut-offs.
* `FurtherProofs.PropertyP.sum_norm_sq_jetDeriv_le`: Gårding's inequality in `L²_1`, with a
  constant which only depends on the symbol and the bound of the structure functions.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory Module Filter
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The square of the norm in `L²` is the integral of the square. -/
theorem norm_sq_eq_integral {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : Lp F 2 μ} {f' : X → F} (h : f =ᵐ[μ] f') :
    ‖f‖ ^ 2 = ∫ x, ‖f' x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {θ : M → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {γ : ι → V →L[ℝ] W}

/-- The principal part at a point, on jets. -/
def principalSymbol (γ : ι → V →L[ℝ] W) : V × (ι → V) →L[ℝ] W :=
  ∑ i, γ i ∘L ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd ℝ V (ι → V)

/-- Its value. -/
@[simp]
theorem principalSymbol_apply (γ : ι → V →L[ℝ] W) (J : V × (ι → V)) :
    principalSymbol γ J = ∑ i, γ i (J.2 i) := by
  simp [principalSymbol]

/-- The symbol at the differential of a function. -/
def symbolAt (e : ι → (x : M) → TangentSpace I x) (γ : ι → V →L[ℝ] W) (θ : M → ℝ) (x : M) :
    V →L[ℝ] W :=
  ∑ i, frameDeriv e i θ x • γ i

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] {he : IsLocalFrameOn I E ∞ e univ}
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] [IsManifold I ∞ M] in
/-- A bounded function gives a bounded field of multiples of the identity. -/
theorem memLp_top_smul_id (hθ : IsBoundedCutoff e θ) (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {μ : Measure M} :
    MemLp (fun x => θ x • ContinuousLinearMap.id ℝ V) ∞ μ := by
  obtain ⟨C, hC⟩ := hθ.exists_bound
  refine memLp_top_of_bound (hθ.contMDiff.continuous.smul continuous_const).aestronglyMeasurable C
    (ae_of_all _ fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans (hC x).1

/-- The symbol at the differential of a cut-off is a bounded field. -/
theorem memLp_top_symbolAt (he : IsLocalFrameOn I E ∞ e univ) (hθ : IsBoundedCutoff e θ)
    (γ : ι → V →L[ℝ] W) : MemLp (symbolAt e γ θ) ∞ (frameVolume e) := by
  obtain ⟨C, hC⟩ := hθ.exists_bound
  have hd : ∀ i, Continuous (frameDeriv e i θ) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hθ.contMDiff
      (by simp)
  refine memLp_top_of_bound (continuous_finsetSum _ fun i _ =>
    (hd i).smul continuous_const).aestronglyMeasurable (∑ i, C * ‖γ i‖) (ae_of_all _ fun x => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hC x).2 i) (norm_nonneg _)

variable (V) in
/-- Multiplication by a cut-off. -/
def lpSmul (hθ : IsBoundedCutoff e θ) :
    Lp V 2 (frameVolume e) →L[ℝ] Lp V 2 (frameVolume e) :=
  fieldMulL (frameVolume e) (fun x => θ x • ContinuousLinearMap.id ℝ V) (memLp_top_smul_id hθ V)

/-- It is the pointwise product. -/
theorem coeFn_lpSmul (hθ : IsBoundedCutoff e θ) (f : Lp V 2 (frameVolume e)) :
    lpSmul V hθ f =ᵐ[frameVolume e] fun x => θ x • f x := coeFn_fieldMulL _ f

/-- Multiplication by the symbol at the differential of a cut-off. -/
def lpSymbol (he : IsLocalFrameOn I E ∞ e univ) (γ : ι → V →L[ℝ] W) (hθ : IsBoundedCutoff e θ) :
    Lp V 2 (frameVolume e) →L[ℝ] Lp W 2 (frameVolume e) :=
  fieldMulL (frameVolume e) (symbolAt e γ θ) (memLp_top_symbolAt he hθ γ)

/-- It is the pointwise product. -/
theorem coeFn_lpSymbol (hθ : IsBoundedCutoff e θ) (f : Lp V 2 (frameVolume e)) :
    lpSymbol he γ hθ f =ᵐ[frameVolume e] fun x => ∑ i, frameDeriv e i θ x • γ i (f x) := by
  filter_upwards [coeFn_fieldMulL (memLp_top_symbolAt he hθ γ) f] with x hx
  refine hx.trans ?_
  simp [symbolAt]

variable [BoundarylessManifold I M]

/-- **The operator of Dirac type** `u ↦ ∑ i, γ i (e i u) + B u`. -/
def diracOperator (he : IsLocalFrameOn I E ∞ e univ) (γ : ι → V →L[ℝ] W)
    (B : Lp V 2 (frameVolume e) →L[ℝ] Lp W 2 (frameVolume e)) :
    ↥(frameSobolevJets V he) →L[ℝ] Lp W 2 (frameVolume e) :=
  (principalSymbol γ).compLpL 2 (frameVolume e) ∘L (frameSobolevJets V he).subtypeL +
    B ∘L jetValue he V

variable {B : Lp V 2 (frameVolume e) →L[ℝ] Lp W 2 (frameVolume e)}

omit [FiniteDimensional ℝ W] in
/-- The operator is the sum of its principal part and the part of order zero. -/
theorem diracOperator_eq_add (J : ↥(frameSobolevJets V he)) :
    diracOperator he γ B J = diracOperator he γ 0 J + B (jetValue he V J) := by
  simp [diracOperator]

omit [FiniteDimensional ℝ W] in
/-- The principal part is the pointwise operator. -/
theorem coeFn_diracOperator_zero (J : ↥(frameSobolevJets V he)) :
    diracOperator he γ 0 J =ᵐ[frameVolume e] fun x => ∑ i, γ i ((J.1 x).2 i) := by
  have h : diracOperator he γ 0 J = (principalSymbol γ).compLp J.1 := by
    simp [diracOperator]
    rfl
  rw [h]
  filter_upwards [(principalSymbol γ).coeFn_compLp J.1] with x hx
  rw [hx, principalSymbol_apply]

section Jets

variable [T2Space M]

/-- The value of a jet multiplied by a cut-off. -/
theorem jetValue_jetSmul (hθ : IsBoundedCutoff e θ) (J : ↥(frameSobolevJets V he)) :
    jetValue he V (jetSmul he hθ J) = lpSmul V hθ (jetValue he V J) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_jetValue he (jetSmul he hθ J), coeFn_jetSmul he hθ J,
    coeFn_lpSmul hθ (jetValue he V J), coeFn_jetValue he J] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- **Cut-offs commute with the operator up to the symbol of their differential**, if they commute
with the part of order zero. -/
theorem diracOperator_jetSmul (hθ : IsBoundedCutoff e θ) (J : ↥(frameSobolevJets V he))
    (hB : B (lpSmul V hθ (jetValue he V J)) = lpSmul W hθ (B (jetValue he V J))) :
    diracOperator he γ B (jetSmul he hθ J) =
      lpSmul W hθ (diracOperator he γ B J) + lpSymbol he γ hθ (jetValue he V J) := by
  rw [diracOperator_eq_add, diracOperator_eq_add J, jetValue_jetSmul, hB, map_add,
    add_right_comm]
  congr 1
  refine Lp.ext ?_
  filter_upwards [coeFn_diracOperator_zero (γ := γ) (jetSmul he hθ J),
    coeFn_diracOperator_zero (γ := γ) J, coeFn_jetSmul he hθ J,
    coeFn_lpSmul hθ (diracOperator he γ 0 J),
    coeFn_lpSymbol (he := he) (γ := γ) hθ (jetValue he V J), coeFn_jetValue he J,
    Lp.coeFn_add (lpSmul W hθ (diracOperator he γ 0 J)) (lpSymbol he γ hθ (jetValue he V J))]
    with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, h7, Pi.add_apply, h4, h5, h2, h3, h6, Finset.smul_sum, ← Finset.sum_add_distrib]
  simp only [map_add, map_smul]

end Jets

/-- The derivative of a jet along a field of the frame. -/
def jetDeriv (he : IsLocalFrameOn I E ∞ e univ) (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (i : ι) :
    ↥(frameSobolevJets V he) →L[ℝ] Lp V 2 (frameVolume e) :=
  (ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd ℝ V (ι → V)).compLpL 2 (frameVolume e) ∘L
    (frameSobolevJets V he).subtypeL

/-- Its values. -/
theorem coeFn_jetDeriv (i : ι) (J : ↥(frameSobolevJets V he)) :
    jetDeriv he V i J =ᵐ[frameVolume e] fun x => (J.1 x).2 i :=
  (ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd ℝ V (ι → V)).coeFn_compLp J.1

/-- A jet is bounded by its value and its derivatives. -/
theorem norm_jet_le (J : ↥(frameSobolevJets V he)) :
    ‖J‖ ≤ ‖jetValue he V J‖ + ∑ i, ‖jetDeriv he V i J‖ := by
  set G : Lp ℝ 2 (frameVolume e) := (Lp.memLp (jetValue he V J)).norm.toLp _ +
    ∑ i, (Lp.memLp (jetDeriv he V i J)).norm.toLp _
  have hG : ∀ᵐ x ∂frameVolume e, ‖J.1 x‖ ≤ ‖G x‖ := by
    filter_upwards [coeFn_jetValue he J, ae_all_iff.2 fun i => coeFn_jetDeriv (he := he) i J,
      Lp.coeFn_add ((Lp.memLp (jetValue he V J)).norm.toLp _)
        (∑ i, (Lp.memLp (jetDeriv he V i J)).norm.toLp _),
      Lp.coeFn_finsetSum Finset.univ fun i => (Lp.memLp (jetDeriv he V i J)).norm.toLp _,
      (Lp.memLp (jetValue he V J)).norm.coeFn_toLp,
      ae_all_iff.2 fun i => (Lp.memLp (jetDeriv he V i J)).norm.coeFn_toLp] with x h1 h2 h3 h4 h5 h6
    have hGx : G x = ‖(J.1 x).1‖ + ∑ i, ‖(J.1 x).2 i‖ := by
      rw [h3, Pi.add_apply, h4, Finset.sum_apply, h5]
      simp only [h6, h1, h2]
    have h0 : 0 ≤ ∑ i, ‖(J.1 x).2 i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [hGx, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine norm_prod_le_iff.2 ⟨le_add_of_nonneg_right h0,
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
    exact (Finset.single_le_sum (f := fun i => ‖(J.1 x).2 i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (norm_nonneg _))
  refine (Lp.norm_le_norm_of_ae_le (g := G) hG).trans ((norm_add_le _ _).trans (add_le_add
    (le_of_eq ?_) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => le_of_eq ?_)))) <;>
  · rw [Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def]

variable [T2Space M] [SigmaCompactSpace M] [DecidableEq ι]

/-- Gårding's inequality for a smooth function. -/
private theorem integral_sq_frameDeriv_le (he : IsLocalFrameOn I E ∞ e univ) (hγ : IsDiracSymbol γ)
    {N : ℝ} {w : M → V} (hw : ContMDiff I 𝓘(ℝ, V) ∞ w) (hwc : HasCompactSupport w)
    (hN : ∀ x ∈ tsupport w, ∀ i j k, |structureFunction he i j k x| ≤ N) :
    ∫ x, ∑ i, ‖frameDeriv e i w x‖ ^ 2 ∂frameVolume e ≤
      2 * ∫ x, ‖∑ i, γ i (frameDeriv e i w x)‖ ^ 2 ∂frameVolume e +
        FrameDiracType.gardingConstant (doubleSymbol γ) N * ∫ x, ‖w x‖ ^ 2 ∂frameVolume e := by
  set L : V →L[ℝ] WithLp 2 (V × W) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ V W).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl ℝ V W
  have hL : ∀ v, ‖L v‖ = ‖v‖ := fun v => by
    rw [WithLp.prod_norm_eq_of_L2]
    simp [L]
  have hd : ∀ i x, frameDeriv e i (fun y => L (w y)) x = L (frameDeriv e i w x) := fun i x =>
    frameDeriv_clm_apply e i L (hw.mdifferentiableAt (by simp))
  have h := FrameDiracType.integral_sq_frameDeriv_le_of_bound he (σ := doubleSymbol γ)
    (fun i p q => doubleSymbol_skew γ i p q) (fun i j p => doubleSymbol_anticomm hγ i j p)
    (u := fun x => L (w x)) (L.contMDiff.comp hw) (hwc.comp_left (map_zero L))
    fun x hx => hN x (tsupport_comp_subset (map_zero L) w hx)
  have hσ : ∀ x, ‖∑ i, doubleSymbol γ i (L (frameDeriv e i w x))‖ =
      ‖∑ i, γ i (frameDeriv e i w x)‖ := fun x => by
    have h1 : ∑ i, doubleSymbol γ i (L (frameDeriv e i w x)) =
        WithLp.toLp 2 ((0 : V), ∑ i, γ i (frameDeriv e i w x)) := by
      refine (WithLp.equiv 2 (V × W)).injective (Prod.ext ?_ ?_)
      · simp [WithLp.ofLp_sum, Prod.fst_sum, L, doubleSymbol]
      · simp [WithLp.ofLp_sum, Prod.snd_sum, L, doubleSymbol]
    rw [h1, WithLp.prod_norm_eq_of_L2]
    simp
  simpa only [hd, hL, hσ] using h

/-- **Gårding's inequality in `L²_1`**, on a framed manifold with bounded structure functions and a
proper function with bounded derivatives.  The constant only depends on the symbol and the bound. -/
theorem sum_norm_sq_jetDeriv_le {τ : M → ℝ} (hτ : IsExhaustion e τ) (hγ : IsDiracSymbol γ) {N : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (J : ↥(frameSobolevJets V he)) :
    ∑ i, ‖jetDeriv he V i J‖ ^ 2 ≤ 2 * ‖diracOperator he γ 0 J‖ ^ 2 +
      FrameDiracType.gardingConstant (doubleSymbol γ) N * ‖jetValue he V J‖ ^ 2 := by
  have c1 : Continuous fun J : ↥(frameSobolevJets V he) => ∑ i, ‖jetDeriv he V i J‖ ^ 2 :=
    continuous_finsetSum _ fun i _ => (jetDeriv he V i).continuous.norm.pow 2
  have c2 : Continuous fun J : ↥(frameSobolevJets V he) => 2 * ‖diracOperator he γ 0 J‖ ^ 2 +
      FrameDiracType.gardingConstant (doubleSymbol γ) N * ‖jetValue he V J‖ ^ 2 :=
    (((diracOperator he γ 0).continuous.norm.pow 2).const_mul 2).add
      (((jetValue he V).continuous.norm.pow 2).const_mul _)
  refine hτ.induction_on_smooth (isClosed_le c1 c2) (fun J w hw hwc hJ => ?_) J
  have h1 : ∀ i, jetDeriv he V i J =ᵐ[frameVolume e] frameDeriv e i w := fun i => by
    filter_upwards [coeFn_jetDeriv (he := he) i J, hJ] with x hx hx'
    rw [hx, hx']
  have h2 : diracOperator he γ 0 J =ᵐ[frameVolume e] fun x => ∑ i, γ i (frameDeriv e i w x) := by
    filter_upwards [coeFn_diracOperator_zero (γ := γ) J, hJ] with x hx hx'
    rw [hx, hx']
  have h3 : jetValue he V J =ᵐ[frameVolume e] w := by
    filter_upwards [coeFn_jetValue he J, hJ] with x hx hx'
    rw [hx, hx']
  simp only [norm_sq_eq_integral (h1 _), norm_sq_eq_integral h2, norm_sq_eq_integral h3]
  rw [← integral_finsetSum _ fun i _ => ((Lp.memLp (jetDeriv he V i J)).ae_eq (h1 i)
    ).norm.integrable_sq]
  exact integral_sq_frameDeriv_le he hγ hw hwc fun x _ => hN x

/-- The constant of the elliptic estimate. -/
def diracConstant (γ : ι → V →L[ℝ] W) (N : ℝ) : ℝ :=
  1 + Fintype.card ι * (2 + √(FrameDiracType.gardingConstant (doubleSymbol γ) N))

omit [DecidableEq ι] in
/-- It is positive. -/
theorem diracConstant_pos (γ : ι → V →L[ℝ] W) (N : ℝ) : 0 < diracConstant γ N := by
  unfold diracConstant
  positivity

/-- **The elliptic estimate**: the principal part and the value bound the jet. -/
theorem norm_le_diracConstant_mul {τ : M → ℝ} (hτ : IsExhaustion e τ) (hγ : IsDiracSymbol γ)
    {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (J : ↥(frameSobolevJets V he)) :
    ‖J‖ ≤ diracConstant γ N * (‖diracOperator he γ 0 J‖ + ‖jetValue he V J‖) := by
  set C := FrameDiracType.gardingConstant (doubleSymbol γ) N with hC
  have hC0 : 0 ≤ C := FrameDiracType.gardingConstant_nonneg _ N
  set a := ‖diracOperator he γ 0 J‖
  set b := ‖jetValue he V J‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have h1 : ∀ i, ‖jetDeriv he V i J‖ ≤ 2 * a + √C * b := fun i => by
    refine pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero |>.1 ?_
    refine (Finset.single_le_sum (f := fun i => ‖jetDeriv he V i J‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans ((sum_norm_sq_jetDeriv_le hτ hγ hN J).trans ?_)
    nlinarith [Real.sq_sqrt hC0, mul_nonneg (Real.sqrt_nonneg C) (mul_nonneg ha hb)]
  refine (norm_jet_le J).trans ((add_le_add le_rfl (Finset.sum_le_sum fun i _ => h1 i)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, diracConstant, ← hC]
  have hn : (0 : ℝ) ≤ Fintype.card ι := by positivity
  nlinarith [mul_nonneg hn ha, mul_nonneg hn hb, mul_nonneg (mul_nonneg hn (Real.sqrt_nonneg C)) ha]

/-- The elliptic estimate of the operator. -/
theorem norm_le_diracOperator {τ : M → ℝ} (hτ : IsExhaustion e τ) (hγ : IsDiracSymbol γ)
    {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (B : Lp V 2 (frameVolume e) →L[ℝ] Lp W 2 (frameVolume e)) (J : ↥(frameSobolevJets V he)) :
    ‖J‖ ≤ diracConstant γ N * (1 + ‖B‖) * (‖diracOperator he γ B J‖ + ‖jetValue he V J‖) := by
  refine (norm_le_diracConstant_mul hτ hγ hN J).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (diracConstant_pos γ N).le
  have h1 : ‖diracOperator he γ 0 J‖ ≤ ‖diracOperator he γ B J‖ + ‖B‖ * ‖jetValue he V J‖ := by
    rw [eq_sub_of_add_eq (diracOperator_eq_add (B := B) J).symm]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (B.le_opNorm _))
  nlinarith [mul_nonneg (norm_nonneg B) (norm_nonneg (diracOperator he γ B J))]

end FurtherProofs.PropertyP
