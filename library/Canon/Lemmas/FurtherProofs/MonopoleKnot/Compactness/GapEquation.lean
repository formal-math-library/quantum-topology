/-
Scalar equations of second order whose energy bounds the square integral.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.ScalarEquation
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symbol
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.DiracOperator
import Canon.Lemmas.SeibergWitten.Generic.Coefficients

/-!
# Scalar equations with a gap

On a framed four-manifold let `m ≥ 0` be a bounded potential such that the energy, the integral of
`|dφ|² + m φ²`, bounds the square integral of the test functions `φ`.  Then the equation
`div (a - dθ) + m θ = g` has a smooth solution `θ` for all smooth and square integrable `a` and `g`,
bounded in `L²_1` by `a` and `g` in square mean.  The manifold need not be complete.

## Main results

* `FurtherProofs.MonopoleKnot.integral_sq_le_of_forall_le`: a condition for the bound.
* `FurtherProofs.MonopoleKnot.exists_weakSolution_of_gap`: weak solutions.
* `FurtherProofs.MonopoleKnot.exists_solution_of_gap`: smooth solutions.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Module Filter
open FurtherProofs.PropertyP
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

/-- **The theorem of Lax and Milgram** for the form `⟪S x, S y⟫`. -/
theorem exists_forall_inner_eq_apply {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (S : X →L[ℝ] G) {K : ℝ≥0} (hS : ∀ x, ‖x‖ ≤ K * ‖S x‖) (l : X →L[ℝ] ℝ) :
    ∃ x, (∀ y, ⟪S x, S y⟫ = l y) ∧ ‖x‖ ≤ K ^ 2 * ‖l‖ := by
  have h1 : AntilipschitzWith K S := S.antilipschitz_of_bound hS
  have h2 : IsClosed (range S) := h1.isClosed_range S.uniformContinuous
  have : CompleteSpace S.range := h2.completeSpace_coe
  set f := S.equivRange h1.injective h2
  set r := (InnerProductSpace.toDual ℝ S.range).symm (l ∘L (f.symm : S.range →L[ℝ] X))
  have h3 : S (f.symm r) = r := congrArg Subtype.val (f.apply_symm_apply r)
  have h4 : ∀ y, ⟪S (f.symm r), S y⟫ = l y := fun y => by
    have h4 : ⟪r, f y⟫ = l (f.symm (f y)) := InnerProductSpace.toDual_symm_apply
    rw [h3, ← f.symm_apply_apply y, ← h4, f.symm_apply_apply]
    rfl
  refine ⟨f.symm r, h4, ?_⟩
  set x := f.symm r
  have h5 : ‖S x‖ * ‖S x‖ ≤ ‖l‖ * (K * ‖S x‖) := by
    rw [← real_inner_self_eq_norm_mul_norm, h4]
    exact ((le_abs_self _).trans (l.le_opNorm x)).trans
      (mul_le_mul_of_nonneg_left (hS x) (norm_nonneg _))
  have h6 : ‖S x‖ ≤ K * ‖l‖ := by
    rcases (norm_nonneg (S x)).eq_or_lt with h | h
    · rw [← h]
      positivity
    · exact le_of_mul_le_mul_right (h5.trans_eq (by ring)) h
  exact (hS x).trans ((mul_le_mul_of_nonneg_left h6 K.coe_nonneg).trans_eq (by ring))

/-- The scalar product of real functions in `L²` is the integral of the product. -/
theorem inner_eq_integral_mul {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : Lp ℝ 2 μ}
    {f' g' : X → ℝ} (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    Integrable (fun x => f' x * g' x) μ ∧ ⟪f, g⟫ = ∫ x, f' x * g' x ∂μ := by
  have h : (fun x => ⟪f x, g x⟫) =ᵐ[μ] fun x => f' x * g' x := by
    filter_upwards [hf, hg] with x hx hx'
    rw [hx, hx', RCLike.inner_apply', RCLike.conj_to_real]
  exact ⟨(L2.integrable_inner f g).congr h, (L2.inner_def f g).trans (integral_congr_ae h)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x}

/-- **A gap from a function.**  A function `g` whose field `g e i` has the divergence at least
`c + g² - m` bounds the square integral of the test functions by their energy. -/
theorem integral_sq_le_of_forall_le (he : IsLocalFrameOn I E ∞ e univ) (i : Fin 4) {g m : M → ℝ}
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) (hm : ContMDiff I 𝓘(ℝ) ∞ m) {c : ℝ} (hc : 0 < c)
    (h : ∀ y, c ≤ frameDeriv e i g y + frameDivergence he i y * g y - g y ^ 2 + m y) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ y, φ y ^ 2 ∂frameVolume e ≤
      c⁻¹ * ∫ y, ∑ j, frameDeriv e j φ y ^ 2 + m y * φ y ^ 2 ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  set w : M → ℝ := fun y => g y * (φ y * φ y)
  have hφ2 : ContMDiff I 𝓘(ℝ) ∞ fun y => φ y * φ y := hφ.mul hφ
  have hw : ContMDiff I 𝓘(ℝ) ∞ w := hg.mul hφ2
  have hwc : HasCompactSupport w := (hφc.mul_left (f := φ)).mul_left (f := g)
  have hdw (y : M) : frameDeriv e i w y =
      2 * (g y * φ y * frameDeriv e i φ y) + frameDeriv e i g y * φ y ^ 2 := by
    simp only [w]
    rw [frameDeriv_fun_mul _ _ (hg.mdifferentiableAt (by simp))
      (hφ2.mdifferentiableAt (by simp)), frameDeriv_fun_mul _ _
      (hφ.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))]
    ring
  have hi {u : M → ℝ} (hu : Continuous u) (h : ∀ y ∉ tsupport φ, u y = 0) :
      Integrable u (frameVolume e) :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.intro hφc h)
  have i1 : Integrable (fun y => ∑ j, frameDeriv e j φ y ^ 2 + m y * φ y ^ 2) (frameVolume e) :=
    hi ((continuous_finsetSum _ fun j _ => (contMDiff_frameDeriv (hei j) hφ).continuous.pow 2).add
      (hm.continuous.mul (hφ.continuous.pow 2))) fun y hy => by
        simp [frameDeriv_eq_zero_of_notMem_tsupport _ _ hy, image_eq_zero_of_notMem_tsupport hy]
  have i2 : Integrable (fun y => frameDeriv e i w y + frameDivergence he i y • w y)
      (frameVolume e) := hi ((contMDiff_frameDeriv (hei i) hw).continuous.add
        ((continuous_frameDivergence he i).smul hw.continuous)) fun y hy => by
          rw [hdw]
          simp [w, image_eq_zero_of_notMem_tsupport hy]
  have i3 : Integrable (fun y => c * φ y ^ 2) (frameVolume e) :=
    hi (continuous_const.mul (hφ.continuous.pow 2)) fun y hy => by
      simp [image_eq_zero_of_notMem_tsupport hy]
  have h2 := integral_mono i3 (i1.fun_add i2) fun y => by
    have h3 := mul_le_mul_of_nonneg_right (h y) (sq_nonneg (φ y))
    have h4 : frameDeriv e i φ y ^ 2 ≤ ∑ j, frameDeriv e j φ y ^ 2 :=
      Finset.single_le_sum (f := fun j => frameDeriv e j φ y ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    simp only [hdw, smul_eq_mul, w]
    nlinarith [sq_nonneg (frameDeriv e i φ y + g y * φ y)]
  rw [integral_add i1 i2, integral_const_mul,
    integral_frameDeriv_add_frameDivergence_smul he i (hw.of_le (by simp)) hwc, add_zero] at h2
  rwa [le_inv_mul_iff₀ hc]

/-- The closure of the jets of the smooth functions with compact support. -/
private def compactJets (he : IsLocalFrameOn I E ∞ e univ) : Submodule ℝ ↥(frameSobolevJets ℝ he) :=
  Submodule.topologicalClosure
    { carrier := {J | ∃ w : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ w ∧ HasCompactSupport w ∧
        ∀ᵐ x ∂frameVolume e, J.1 x = (w x, fun i => frameDeriv e i w x)}
      zero_mem' := by
        refine ⟨fun _ => 0, contMDiff_const, HasCompactSupport.zero, ?_⟩
        filter_upwards [Lp.coeFn_zero (ℝ × (Fin 4 → ℝ)) 2 (frameVolume e)] with x hx
        refine hx.trans (Prod.ext rfl (funext fun i => ?_))
        exact (frameDeriv_fun_const e i (0 : ℝ) x).symm
      add_mem' := by
        rintro J J' ⟨w, hw, hwc, hJ⟩ ⟨w', hw', hwc', hJ'⟩
        refine ⟨fun x => w x + w' x, hw.add hw', hwc.add hwc', ?_⟩
        filter_upwards [hJ, hJ', Lp.coeFn_add J.1 J'.1] with x h1 h2 h3
        rw [Submodule.coe_add, h3, Pi.add_apply, h1, h2]
        refine Prod.ext rfl (funext fun i => ?_)
        exact (frameDeriv_fun_add e i (hw.mdifferentiableAt (by simp))
          (hw'.mdifferentiableAt (by simp))).symm
      smul_mem' := by
        rintro c J ⟨w, hw, hwc, hJ⟩
        refine ⟨fun x => c * w x, contMDiff_const.mul hw, hwc.mul_left, ?_⟩
        filter_upwards [hJ, Lp.coeFn_smul c J.1] with x h1 h2
        rw [Submodule.coe_smul, h2, Pi.smul_apply, h1]
        refine Prod.ext rfl (funext fun i => ?_)
        exact (frameDeriv_clm_apply e i (ContinuousLinearMap.mul ℝ ℝ c)
          (hw.mdifferentiableAt (by simp))).symm }

/-- The derivatives of a function along the frame and its product with the root of `m`. -/
private def energyJet (he : IsLocalFrameOn I E ∞ e univ) {m : M → ℝ}
    (hs : MemLp (fun x => √(m x) • ContinuousLinearMap.id ℝ ℝ) ∞ (frameVolume e)) :
    ↥(frameSobolevJets ℝ he) →L[ℝ] PiLp 2 fun _ : Option (Fin 4) => Lp ℝ 2 (frameVolume e) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Option (Fin 4) =>
    Lp ℝ 2 (frameVolume e)).symm.toContinuousLinearMap ∘L ContinuousLinearMap.pi fun o => o.elim
      (fieldMulL (frameVolume e) _ hs ∘L jetValue he ℝ) fun i => jetDeriv he ℝ i

omit [T2Space M] [SigmaCompactSpace M] in
/-- The product with the root of `m`. -/
private theorem energyJet_none {he : IsLocalFrameOn I E ∞ e univ} {m : M → ℝ}
    (hs : MemLp (fun x => √(m x) • ContinuousLinearMap.id ℝ ℝ) ∞ (frameVolume e))
    {J : ↥(frameSobolevJets ℝ he)} {w : M → ℝ} (hJ : jetValue he ℝ J =ᵐ[frameVolume e] w) :
    (energyJet he hs J).ofLp none =ᵐ[frameVolume e] fun x => √(m x) * w x := by
  filter_upwards [coeFn_fieldMulL hs (jetValue he ℝ J), hJ] with x h1 h2
  refine h1.trans ?_
  rw [h2]
  rfl

variable (he : IsLocalFrameOn I E ∞ e univ) {m : M → ℝ} (hm : ContMDiff I 𝓘(ℝ) ∞ m)
  (hm0 : ∀ x, 0 ≤ m x) {C K : ℝ} (hmC : ∀ x, m x ≤ C)
  (hgap : ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ → ∫ x, φ x ^ 2 ∂frameVolume e ≤
    K * ∫ x, ∑ i, frameDeriv e i φ x ^ 2 + m x * φ x ^ 2 ∂frameVolume e)
include hm hm0 hgap

omit [SigmaCompactSpace M] in
/-- The energy bounds the jets. -/
private theorem norm_le_energyJet
    (hs : MemLp (fun x => √(m x) • ContinuousLinearMap.id ℝ ℝ) ∞ (frameVolume e))
    {J : ↥(frameSobolevJets ℝ he)} (hJ : J ∈ compactJets he) :
    ‖J‖ ≤ (√|K| + 4).toNNReal * ‖energyJet he hs J‖ := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hK : ‖jetValue he ℝ J‖ ^ 2 ≤ |K| * ‖energyJet he hs J‖ ^ 2 := by
    have c1 : Continuous fun J => ‖jetValue he ℝ J‖ ^ 2 := (jetValue he ℝ).continuous.norm.pow 2
    have c2 : Continuous fun J => |K| * ‖energyJet he hs J‖ ^ 2 :=
      ((energyJet he hs).continuous.norm.pow 2).const_mul _
    refine closure_minimal ?_ (isClosed_le c1 c2) hJ
    rintro J ⟨w, hw, hwc, hJ⟩
    have e1 : jetValue he ℝ J =ᵐ[frameVolume e] w := by
      filter_upwards [coeFn_jetValue _ J, hJ] with x hx hx'
      rw [hx, hx']
    have e2 (i : Fin 4) : jetDeriv he ℝ i J =ᵐ[frameVolume e] frameDeriv e i w := by
      filter_upwards [coeFn_jetDeriv i J, hJ] with x hx hx'
      rw [hx, hx']
    have h0 : ‖energyJet he hs J‖ ^ 2 =
        ‖(energyJet he hs J).ofLp none‖ ^ 2 + ∑ i, ‖jetDeriv he ℝ i J‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
      rfl
    rw [mem_ofPred_eq, h0, norm_sq_eq_integral e1, norm_sq_eq_integral (energyJet_none hs e1),
      Finset.sum_congr rfl fun i _ => norm_sq_eq_integral (e2 i)]
    simp only [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hm0 _)]
    have hi {u : M → ℝ} (hu : Continuous u) (h : ∀ x ∉ tsupport w, u x = 0) :
        Integrable u (frameVolume e) :=
      hu.integrable_of_hasCompactSupport (HasCompactSupport.intro hwc h)
    have i1 (i : Fin 4) : Integrable (fun x => frameDeriv e i w x ^ 2) (frameVolume e) :=
      hi ((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hw).continuous.pow 2)
        fun x hx => by rw [frameDeriv_eq_zero_of_notMem_tsupport _ _ hx, zero_pow two_ne_zero]
    have i2 : Integrable (fun x => m x * w x ^ 2) (frameVolume e) :=
      hi (hm.continuous.mul (hw.continuous.pow 2)) fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx, zero_pow two_ne_zero, mul_zero]
    have h2 : 0 ≤ ∫ x, ∑ i, frameDeriv e i w x ^ 2 + m x * w x ^ 2 ∂frameVolume e :=
      integral_nonneg fun x => add_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)
        (mul_nonneg (hm0 x) (sq_nonneg _))
    refine (hgap w hw hwc).trans ((mul_le_mul_of_nonneg_right (le_abs_self K) h2).trans_eq ?_)
    rw [integral_add (integrable_finsetSum _ fun i _ => i1 i) i2,
      integral_finsetSum _ fun i _ => i1 i, add_comm]
  rw [Real.coe_toNNReal _ (by positivity), add_mul]
  refine (norm_jet_le J).trans (add_le_add ?_ ?_)
  · rw [← Real.sqrt_sq (norm_nonneg (energyJet he hs J)), ← Real.sqrt_mul (abs_nonneg K)]
    exact Real.le_sqrt_of_sq_le hK
  · refine (Finset.sum_le_sum fun i _ => PiLp.norm_apply_le (energyJet he hs J) (some i)).trans
      (le_of_eq ?_)
    simp

include hmC

/-- **Weak solutions of scalar equations with a gap.** -/
theorem exists_weakSolution_of_gap : ∃ L : ℝ≥0, ∀ (g : Lp ℝ 2 (frameVolume e))
    (a : Fin 4 → Lp ℝ 2 (frameVolume e)), ∃ J : ↥(frameSobolevJets ℝ he),
      ‖J‖ ≤ L * (‖g‖ + ∑ i, ‖a i‖) ∧
      ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
        ∫ x, (∑ i, (J.1 x).2 i * frameDeriv e i φ x + m x * (J.1 x).1 * φ x) ∂frameVolume e =
          ∫ x, (g x * φ x + ∑ i, a i x * frameDeriv e i φ x) ∂frameVolume e := by
  have := completeSpace_frameSobolevJets (V := ℝ) he
  have hX : CompleteSpace ↥(compactJets he) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hs : MemLp (fun x => √(m x) • ContinuousLinearMap.id ℝ ℝ) ∞ (frameVolume e) := by
    refine memLp_top_of_bound ((hm.continuous.sqrt).smul continuous_const).aestronglyMeasurable √C
      (ae_of_all _ fun x => ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) ContinuousLinearMap.norm_id_le).trans
      (Real.sqrt_le_sqrt (hmC x))
  refine ⟨(√|K| + 4).toNNReal ^ 2, fun g a => ?_⟩
  set S := energyJet he hs
  set l : ↥(frameSobolevJets ℝ he) →L[ℝ] ℝ :=
    innerSL ℝ g ∘L jetValue he ℝ + ∑ i, innerSL ℝ (a i) ∘L jetDeriv he ℝ i
  have hl (J : ↥(frameSobolevJets ℝ he)) :
      l J = ⟪g, jetValue he ℝ J⟫ + ∑ i, ⟪a i, jetDeriv he ℝ i J⟫ := by simp [l]
  obtain ⟨J, hJ, hJl⟩ := exists_forall_inner_eq_apply (S ∘L (compactJets he).subtypeL)
    (fun J => norm_le_energyJet he hm hm0 hgap hs J.2) (l ∘L (compactJets he).subtypeL)
  refine ⟨J.1, hJl.trans ?_, fun φ hφ hφc => ?_⟩
  · rw [NNReal.coe_pow]
    refine mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      fun J => ?_) (by positivity)
    have h1 : ‖jetValue he ℝ J.1‖ ≤ ‖J‖ := Lp.norm_le_norm_of_ae_le (by
      filter_upwards [coeFn_jetValue he J.1] with x hx
      rw [hx]
      exact norm_fst_le _)
    have h2 (i : Fin 4) : ‖jetDeriv he ℝ i J.1‖ ≤ ‖J‖ := Lp.norm_le_norm_of_ae_le (by
      filter_upwards [coeFn_jetDeriv i J.1] with x hx
      rw [hx]
      exact (norm_le_pi_norm _ i).trans (norm_snd_le _))
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hl, add_mul, Finset.sum_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)))
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h2 i) (norm_nonneg _))
  · obtain ⟨Jφ, hJφ⟩ := exists_jet_of_hasCompactSupport he hφ hφc
    have e1 : jetValue he ℝ Jφ =ᵐ[frameVolume e] φ := by
      filter_upwards [coeFn_jetValue _ Jφ, hJφ] with x hx hx'
      rw [hx, hx']
    have e2 (i : Fin 4) : jetDeriv he ℝ i Jφ =ᵐ[frameVolume e] frameDeriv e i φ := by
      filter_upwards [coeFn_jetDeriv i Jφ, hJφ] with x hx hx'
      rw [hx, hx']
    have i1 := inner_eq_integral_mul (energyJet_none hs (coeFn_jetValue he J.1))
      (energyJet_none hs e1)
    have i2 (i : Fin 4) := inner_eq_integral_mul (coeFn_jetDeriv i J.1) (e2 i)
    have i3 := inner_eq_integral_mul (f := g) .rfl e1
    have i4 (i : Fin 4) := inner_eq_integral_mul (f := a i) .rfl (e2 i)
    have h0 : ⟪S J.1, S Jφ⟫ = l Jφ :=
      hJ ⟨Jφ, Submodule.le_topologicalClosure _ ⟨φ, hφ, hφc, hJφ⟩⟩
    rw [hl, PiLp.inner_apply, Fintype.sum_option] at h0
    have h1 : ⟪(S J.1).ofLp none, (S Jφ).ofLp none⟫ +
        ∑ i, ⟪jetDeriv he ℝ i J.1, jetDeriv he ℝ i Jφ⟫ =
          ⟪g, jetValue he ℝ Jφ⟫ + ∑ i, ⟪a i, jetDeriv he ℝ i Jφ⟫ := h0
    rw [i3.2, i1.2, Finset.sum_congr rfl fun i _ => (i2 i).2,
      Finset.sum_congr rfl fun i _ => (i4 i).2, ← integral_finsetSum _ fun i _ => (i2 i).1,
      ← integral_finsetSum _ fun i _ => (i4 i).1,
      ← integral_add i1.1 (integrable_finsetSum _ fun i _ => (i2 i).1),
      ← integral_add i3.1 (integrable_finsetSum _ fun i _ => (i4 i).1)] at h1
    rw [← h1]
    exact integral_congr_ae (ae_of_all _ fun x => by
      linear_combination (-((J.1.1 x).1 * φ x)) * Real.mul_self_sqrt (hm0 x))

/-- **Smooth solutions of scalar equations with a gap**, bounded in `L²_1`. -/
theorem exists_solution_of_gap : ∃ L : ℝ≥0, ∀ (g : M → ℝ) (a : Fin 4 → M → ℝ),
    ContMDiff I 𝓘(ℝ) ∞ g → (∀ i, ContMDiff I 𝓘(ℝ) ∞ (a i)) → MemLp g 2 (frameVolume e) →
    (∀ i, MemLp (a i) 2 (frameVolume e)) →
      ∃ θ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ θ ∧
        eLpNorm θ 2 (frameVolume e) ≤
          L * (eLpNorm g 2 (frameVolume e) + ∑ i, eLpNorm (a i) 2 (frameVolume e)) ∧
        (∀ i, eLpNorm (frameDeriv e i θ) 2 (frameVolume e) ≤
          L * (eLpNorm g 2 (frameVolume e) + ∑ i, eLpNorm (a i) 2 (frameVolume e))) ∧
        ∀ x, ∑ i, (frameDeriv e i (fun y => a i y - frameDeriv e i θ y) x +
          frameDivergence he i x * (a i x - frameDeriv e i θ x)) + m x * θ x = g x := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  obtain ⟨L, hL⟩ := exists_weakSolution_of_gap he hm hm0 hmC hgap
  obtain ⟨b, hb⟩ := exists_norm_eq (WithLp 2 (FormSpace × FormSpace)) zero_le_one
  refine ⟨L, fun g a hg ha hgL haL => ?_⟩
  obtain ⟨J, hJL, hJ⟩ := hL (hgL.toLp g) fun i => (haL i).toLp (a i)
  have hfd {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (i : Fin 4) :
      ContMDiff I 𝓘(ℝ) ∞ (frameDeriv e i f) :=
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf
  have hdiv {c : Fin 4 → M → ℝ} (hc : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (c i)) : ContMDiff I 𝓘(ℝ) ∞
      fun x => ∑ i, (frameDeriv e i (c i) x + frameDivergence he i x * c i x) :=
    ContMDiff.sum fun i _ => (hfd (hc i) i).add ((contMDiff_frameDivergence he i).mul (hc i))
  have hparts {c : Fin 4 → M → ℝ} (hc : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (c i)) {φ : M → ℝ}
      (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφc : HasCompactSupport φ) :=
    integral_sum_frameDeriv_mul_eq_neg he (c := fun x i => c i x)
      (fun i => (hc i).of_le (by simp)) hφ hφc
  have hi {φ u : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφc : HasCompactSupport φ)
      (hu : Continuous u) : Integrable (fun x => φ x * u x) (frameVolume e) :=
    (hφ.continuous.mul hu).integrable_of_hasCompactSupport hφc.mul_right
  have hJ' (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφc : HasCompactSupport φ) :
      ∫ x, (∑ i, (J.1 x).2 i * frameDeriv e i φ x + m x * (J.1 x).1 * φ x) ∂frameVolume e =
        ∫ x, (g x - ∑ i, (frameDeriv e i (a i) x + frameDivergence he i x * a i x)) * φ x
          ∂frameVolume e := by
    have h1 := hparts ha hφ hφc
    have h2 : ∫ x, (φ x * g x + ∑ i, frameDeriv e i φ x * a i x) ∂frameVolume e =
        ∫ x, (g x - ∑ i, (frameDeriv e i (a i) x + frameDivergence he i x * a i x)) * φ x
          ∂frameVolume e := by
      rw [integral_add (hi hφ hφc hg.continuous) h1.1, h1.2, ← sub_eq_add_neg,
        ← integral_sub (hi hφ hφc hg.continuous) (hi hφ hφc (hdiv ha).continuous)]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    refine (hJ φ hφ hφc).trans ((integral_congr_ae ?_).trans h2)
    filter_upwards [hgL.coeFn_toLp, ae_all_iff.2 fun i => (haL i).coeFn_toLp] with x hx hx'
    simp only [hx, hx', mul_comm (φ x), mul_comm (frameDeriv e _ φ x)]
  have hvL : MemLp (fun x => (J.1 x).1) 2 (frameVolume e) :=
    (ContinuousLinearMap.fst ℝ ℝ (Fin 4 → ℝ)).comp_memLp' (Lp.memLp J.1)
  have hdL (i : Fin 4) : MemLp (fun x => (J.1 x).2 i) 2 (frameVolume e) :=
    (ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd ℝ ℝ (Fin 4 → ℝ)).comp_memLp'
      (Lp.memLp J.1)
  obtain ⟨θ, hθ, hJθ⟩ := exists_contMDiff_ae_eq_of_weakScalar he
    (fun i p q => doubleSymbol_skew deformationSymbol i p q)
    (fun i j p => doubleSymbol_anticomm isDiracSymbol_deformationSymbol i j p) hb hvL hdL J.2 hm
    (hg.sub (hdiv ha)) hJ'
  have hJd (i : Fin 4) : (fun x => (J.1 x).2 i) =ᵐ[frameVolume e] frameDeriv e i θ :=
    (J.2 i).ae_eq ((isWeakFrameDeriv_frameDeriv he i (hθ.of_le (by simp))).congr hJθ.symm
      (ae_eq_refl _))
  have hnorm : ENNReal.ofReal ‖J‖ ≤
      L * (eLpNorm g 2 (frameVolume e) + ∑ i, eLpNorm (a i) 2 (frameVolume e)) := by
    refine (ENNReal.ofReal_le_ofReal hJL).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_add (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _, Lp.norm_toLp,
      ENNReal.ofReal_toReal hgL.eLpNorm_ne_top]
    exact congrArg (fun r => L * (eLpNorm g 2 (frameVolume e) + r)) (Finset.sum_congr rfl
      fun i _ => by rw [Lp.norm_toLp, ENNReal.ofReal_toReal (haL i).eLpNorm_ne_top])
  have hle {f : M → ℝ} (h : ∀ᵐ x ∂frameVolume e, ‖f x‖ ≤ ‖J.1 x‖) :
      eLpNorm f 2 (frameVolume e) ≤ ENNReal.ofReal ‖J‖ := by
    refine (eLpNorm_mono_ae h).trans (le_of_eq ?_)
    rw [Submodule.coe_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top J.1)]
  refine ⟨θ, hθ, (hle ?_).trans hnorm, fun i => (hle ?_).trans hnorm, fun x => sub_eq_zero.1 ?_⟩
  · filter_upwards [hJθ] with x hx
    rw [← hx]
    exact norm_fst_le _
  · filter_upwards [hJd i] with x hx
    rw [← hx]
    exact (norm_le_pi_norm _ i).trans (norm_snd_le _)
  · have hc (i : Fin 4) : ContMDiff I 𝓘(ℝ) ∞ fun x => a i x - frameDeriv e i θ x :=
      (ha i).sub (hfd hθ i)
    have hG := ((hdiv hc).continuous.add (hm.continuous.mul hθ.continuous)).sub hg.continuous
    refine congrFun ((hG.ae_eq_iff_eq (frameVolume e) continuous_const).1
      (ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hG.locallyIntegrable
        fun φ hφ hφc => ?_)) x
    have h1 := hparts (fun i => hfd hθ i) hφ hφc
    have h2 : ∫ x, (∑ i, frameDeriv e i φ x * frameDeriv e i θ x + φ x * (m x * θ x))
        ∂frameVolume e = ∫ x, φ x * (g x - ∑ i, (frameDeriv e i (a i) x +
          frameDivergence he i x * a i x)) ∂frameVolume e := by
      refine Eq.trans (integral_congr_ae ?_) ((hJ' φ hφ hφc).trans
        (integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)))
      filter_upwards [hJθ, ae_all_iff.2 hJd] with x h3 h4
      simp only [h3, h4, mul_comm (frameDeriv _ _ θ x)]
      ring
    have i1 : Integrable (fun x => φ x * (m x * θ x)) (frameVolume e) :=
      hi hφ hφc (hm.continuous.mul hθ.continuous)
    have i2 := hi hφ hφc (hdiv fun i => hfd hθ i).continuous
    have i3 := hi hφ hφc (hg.sub (hdiv ha)).continuous
    rw [integral_add h1.1 i1, h1.2] at h2
    have h3 (x : M) : φ x • (∑ i, (frameDeriv e i (fun y => a i y - frameDeriv e i θ y) x +
        frameDivergence he i x * (a i x - frameDeriv e i θ x)) + m x * θ x - g x) =
        φ x * (m x * θ x) - φ x * ∑ i, (frameDeriv e i (frameDeriv e i θ) x +
          frameDivergence he i x * frameDeriv e i θ x) - φ x * (g x - ∑ i, (frameDeriv e i (a i) x +
            frameDivergence he i x * a i x)) := by
      have h4 (i : Fin 4) : frameDeriv e i (a i) x =
          frameDeriv e i (fun y => a i y - frameDeriv e i θ y) x +
            frameDeriv e i (frameDeriv e i θ) x := by
        rw [← frameDeriv_fun_add e i ((hc i).mdifferentiableAt (by simp))
          ((hfd hθ i).mdifferentiableAt (by simp))]
        simp only [sub_add_cancel]
      simp only [h4, smul_eq_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    have i4 : Integrable (fun x => φ x * (m x * θ x) - φ x * ∑ i, (frameDeriv e i
        (frameDeriv e i θ) x + frameDivergence he i x * frameDeriv e i θ x)) (frameVolume e) :=
      i1.sub i2
    refine (integral_congr_ae (ae_of_all _ h3)).trans ?_
    rw [integral_sub i4 i3, integral_sub i1 i2]
    linarith

end FurtherProofs.MonopoleKnot
