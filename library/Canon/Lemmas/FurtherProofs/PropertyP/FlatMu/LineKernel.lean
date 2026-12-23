/-
The kernel of the linearised equation on the product of the line with a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.Manifold.FrameDerivLocal
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.LineEquation
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SliceValue
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Number

/-!
# The kernel of the linearised equation on a product with the line

At a constant path of connections on the product of the line with a closed three-manifold, the
linearised equation with a term that changes its sign has a kernel.  An element of the kernel
vanishes if the second derivative of the term is small at its slice at the time zero, compared with
its derivative in the time.

## Main results

* `FurtherProofs.PropertyP.IsKernelValue.isSmoothJet`: products of elements of the kernel with
  functions.
* `FurtherProofs.PropertyP.IsLinearization.eq_zero_of_slice`: the theorem.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace ENNReal
open Set Manifold MeasureTheory Filter
open SeibergWitten (jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The term with the derivative of the function of the time is small compared with the energy if it
is so at the time zero. -/
theorem IsSymmetricPath.integral_deriv_mul_inner_le_mul {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℝ 𝓗] {u u' v : ℝ → 𝓗} (h : IsSymmetricPath u u' v) {K : 𝓗 →L[ℝ] 𝓗}
    {ρ : ℝ → ℝ} (hρ : IsTurn ρ) {κ : ℝ} (hκ : 0 < κ) (hK : IsSmallNegative κ K) {ε : ℝ}
    (h0 : -⟪K (u 0), u 0⟫ ≤ ε * ∫ t, ‖u' t‖ ^ 2) (hε : 0 ≤ ε) :
    ∫ t, deriv ρ t * ⟪K (u t), u t⟫ ≤ 4 * (ε + 5 * κ) *
      ((∫ t, ‖u' t + (v t + ρ t • K (u t))‖ ^ 2) + ∫ t, deriv ρ t * ⟪K (u t), u t⟫) := by
  have hu := h.continuous
  have hu' := h.continuous_deriv
  have hv := h.continuous_image
  have hρ0 := hρ.contDiff.continuous
  have h1 := h.integral_add hK.1 (hρ.contDiff.of_le (by simp)) (one_pow 2)
  simp only [one_smul, one_mul] at h1
  have h2 := h.integral_deriv_mul_inner_le hρ (hK.inner_nonpos hκ) (κ := κ) (fun x => ?_) hκ.le
  · have h3 : ∫ t, ‖u' t‖ ^ 2 ≤ ∫ t, (‖u' t‖ ^ 2 + ‖v t + ρ t • K (u t)‖ ^ 2) :=
      integral_mono (h.integrable (by fun_prop) fun t _ h1 _ => by simp [h1])
        (h.integrable (by fun_prop) fun t h0 h1 h2 => by simp [h0, h1, h2])
          fun t => le_add_of_nonneg_right (sq_nonneg _)
    rw [← h1]
    refine h2.trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h3 hε, mul_le_mul_of_nonneg_left h3 hκ.le]
  · have h4 := hK.2 x
    have h5 := neg_le_of_abs_le ((abs_real_inner_le_norm (K x) x).trans_eq' rfl)
    have h6 : -⟪K x, x⟫ ≤ ‖K x‖ * ‖x‖ := by linarith
    nlinarith [sq_nonneg (‖K x‖ - κ * ‖x‖), norm_nonneg x, norm_nonneg (K x)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {G : Type*} [Group G] [Fintype G] [MulAction G M] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

/-- **Products of elements of the kernel with functions** whose support lies where the elements are
smooth. -/
theorem IsKernelValue.isSmoothJet {A : Fin 4 → M → ℍ[ℝ]} {O : Set M}
    {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace}
    (h : IsKernelValue he A O J w) (ht : IsTwist e q) (hO : IsOpen O)
    (hOG : ∀ (g : G), ∀ x ∈ O, g • x ∈ O) {θ : M → ℝ} (hθ : IsBoundedCutoff e θ)
    (hθG : ∀ (g : G) (x : M), θ (g • x) = θ x) (hθO : tsupport θ ⊆ O) :
    IsSmoothJet (twistedJetSmul ht ht.isIsometricAction_twistForm he hθ hθG J)
      fun x => θ x • w x := by
  have h1 := h.hasValueOn hO subset_rfl
  have h0 : ∀ {x}, x ∉ O → θ x = 0 := fun hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hθO h)
  refine ⟨fun x => ?_, ⟨fun x => ?_, fun g x => ?_⟩, ?_⟩
  · by_cases hx : x ∈ O
    · exact (hθ.contMDiff x).smul (h.contMDiffOn.contMDiffAt (hO.mem_nhds hx))
    · refine (contMDiffAt_const (c := (0 : FormSpace))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds fun h => hx (hθO h)] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  · by_cases hx : x ∈ O
    · exact imaginaryForms.smul_mem _ fun i => h1.re_eq_zero ht hO hx i
    · rw [h0 hx, zero_smul]
      exact imaginaryForms.zero_mem
  · by_cases hx : x ∈ O
    · rw [hθG, h1.apply_smul ht hO hOG g hx, map_smul]
    · rw [hθG, h0 hx, zero_smul, zero_smul, map_zero]
  · filter_upwards [coeFn_jetSmul he hθ J.1, h.ae_eq] with x h2 h3
    refine h2.trans ?_
    by_cases hx : x ∈ O
    · rw [h3 hx]
      refine Prod.ext rfl (funext fun i => ?_)
      exact (frameDeriv_fun_smul e i (hθ.contMDiff.mdifferentiableAt (by simp))
        ((h.contMDiffOn.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp))).symm
    · have h4 : θ =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds fun h => hx (hθO h)] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have h5 : (fun y => θ y • w y) =ᶠ[𝓝 x] fun _ => 0 := h4.mono fun y hy => by
        beta_reduce
        rw [hy, zero_smul]
      refine Prod.ext (by simp [h0 hx]) (funext fun i => ?_)
      show θ x • (J.1.1 x).2 i + frameDeriv e i θ x • (J.1.1 x).1 =
        frameDeriv e i (fun x => θ x • w x) x
      rw [frameDeriv_eq_of_eventuallyEq h4, frameDeriv_eq_of_eventuallyEq h5, h0 hx,
        frameDeriv_fun_const, frameDeriv_fun_const, zero_smul, zero_smul, add_zero]

/-- Inequalities for forms which agree with the form `L` near a slice hold for `L`. -/
private theorem le_of_forall_smooth (ht : IsTwist e q) {σ : M → ℝ} (hσ : IsExhaustion e σ)
    (T : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedJets (twistForm q) imaginaryForms he)
    {F F' : TwistedJets (twistForm q) imaginaryForms he → ℝ} (hF : Continuous F)
    (hF' : Continuous F') {L : TwistedJets (twistForm q) imaginaryForms he}
    (h : ∀ X v, IsSmoothJet X v → HasCompactSupport v →
      F (X + (T L - T X)) ≤ F' (X + (T L - T X))) :
    F L ≤ F' L := by
  have hc := continuous_id.add ((continuous_const (y := T L)).sub T.continuous)
  have h1 : F (L + (T L - T L)) ≤ F' (L + (T L - T L)) :=
    induction_on_twisted ht ht.isIsometricAction_twistForm.isTwistedProjection hσ
      (Q := fun X : TwistedJets (twistForm q) imaginaryForms he =>
        F (X + (T L - T X)) ≤ F' (X + (T L - T X)))
      (isClosed_le (hF.comp hc) (hF'.comp hc))
      (fun X v hv hvc hvr hX => h X v ⟨hv, hvr, hX⟩ hvc) L
  rwa [sub_self, add_zero] at h1

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  [MulAction G N] {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M} {ρ : ℝ → ℝ}
  {P : Perturbation (I := I) e q} {A₀ : Fin 4 → M → ℍ[ℝ]} {B : Fin 3 → N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ}

variable (h : IsProductPart G f e univ τ R j) (ht : IsTwist e q) (ht' : IsTwist f q)
  (hB : IsConnection J q B) (hA₀ : IsConnection I q A₀)
  (hA₀0 : ∀ t y, productForm R j A₀ 0 (t, y) = 0) (hA₀B : ∀ t, sliceForm R j A₀ t = B)
  (hm : MemLp (deformationPotential he A₀) ∞ (frameVolume e)) (hρ : IsTurn ρ)
  {S : SliceTerm hf q} (hP : P.IsProductTerm S R j ρ)
  {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} (hD : IsLinearization he P A₀ D)
  {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 80) (hK : IsSmallNegative κ (S.formOperator hB))
  {Φ Ψ : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) ≃ₗᵢ[ℝ]
    Lp (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) 2 (volume : Measure ℝ)}
  (hΦ : IsSliceIsometry (fun y => formTurn (R y)) j Φ)
  (hΨ : IsSliceIsometry (fun y => formTurn (valueTurn (R y))) j Ψ)
include h ht ht' hA₀ hA₀0 hA₀B hm hρ hP hD hκ hκ1 hK hΦ hΨ

/-- The estimate for smooth forms with compact support. -/
private theorem inner_timeOperator_le {Y : TwistedJets (twistForm q) imaginaryForms he}
    {z : M → FormSpace} (hY : IsSmoothJet Y z) (hz : HasCompactSupport z)
    {x₀ : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)}
    (hx₀ : x₀.1 =ᵐ[frameVolume f] fun y => formTurn (R y) (z (j (0, y))))
    (h0 : -⟪S.formOperator hB x₀, x₀⟫ ≤ 1 / 16 * ∫ t in (-1 / 4)..(1 / 4),
      ∫ y, ‖deriv (fun s => formTurn (R y) (z (j (s, y)))) t‖ ^ 2 ∂frameVolume f) :
    ⟪timeOperator hρ.memLp_deriv (S.formOperator hB) (Φ (twistedValue _ _ he Y)),
      Φ (twistedValue _ _ he Y)⟫ ≤ 1 / 2 * (‖Ψ (D Y)‖ ^ 2 +
        ⟪timeOperator hρ.memLp_deriv (S.formOperator hB) (Φ (twistedValue _ _ he Y)),
          Φ (twistedValue _ _ he Y)⟫) := by
  obtain ⟨u, u', v, hu, h1, h2⟩ := h.exists_isLinePath_deformation hf he ht ht' hB hA₀0 hA₀B hY hz
  have hu0 : u 0 = x₀ := Subtype.ext (Lp.ext ((h1 0).trans hx₀.symm))
  have hu1 : ∀ t, ‖u' t‖ ^ 2 =
      ∫ y, ‖deriv (fun s => formTurn (R y) (z (j (s, y)))) t‖ ^ 2 ∂frameVolume f := fun t => by
    obtain ⟨w, w', v', hw, h3, h4⟩ := h.exists_isLinePath hf ht' hB
      (h.isTurnField_line he ht ht').1 hY.contMDiff hY.isCarried hz
    have h5 : u = w := funext fun t => Subtype.ext (Lp.ext ((h1 t).trans (h3 t).symm))
    rw [(hu.hasDerivAt t).unique (h5 ▸ hw.hasDerivAt t)]
    exact norm_sq_eq_integral (f := (w' t).1) (h4 t).1
  have hE : ∫ t in (-1 / 4)..(1 / 4), ∫ y, ‖deriv (fun s => formTurn (R y) (z (j (s, y)))) t‖ ^ 2
      ∂frameVolume f ≤ ∫ t, ‖u' t‖ ^ 2 := by
    simp only [← hu1]
    rw [intervalIntegral.integral_of_le (by norm_num)]
    have hu'' := hu.continuous_deriv
    exact setIntegral_le_integral (hu.integrable (by fun_prop) fun t _ h1 _ => by simp [h1])
      (.of_forall fun t => sq_nonneg _)
  have h4 := hΦ _ _ _ hY.coeFn_twistedValue h1
    (hu.continuous.memLp_of_hasCompactSupport hu.hasCompactSupport)
  have h5 := hΨ (deformationOperator ht hA₀ hm Y) _ _ (by
    filter_upwards [coeFn_deformationOperator ht hA₀ hm Y, hY.ae_eq] with x h1 h2
    exact h1.trans (by rw [h2])) h2
      ((hu.continuous_deriv.add hu.continuous_image).memLp_of_hasCompactSupport
        (hu.hasCompactSupport_deriv.add hu.hasCompactSupport_image))
  rw [hD.apply_line hΦ hΨ h hf he ht ht' hB hA₀ hA₀0 hA₀B hm hρ hP]
  generalize S.formOperator hB = K at *
  have h6 : ↑(Ψ (deformationOperator ht hA₀ hm Y) + timeOperator hρ.memLp K
      (Φ (twistedValue _ _ he Y))) =ᵐ[volume] fun t => u' t + (v t + ρ t • K (u t)) := by
    filter_upwards [Lp.coeFn_add (Ψ (deformationOperator ht hA₀ hm Y)) (timeOperator hρ.memLp K
      (Φ (twistedValue _ _ he Y))), h5, coeFn_timeOperator hρ.memLp K h4] with t h6 h7 h8
    rw [h6, Pi.add_apply, h7, h8, add_assoc]
  have h7 : ∀ t, ⟪deriv ρ t • K (u t), u t⟫ = deriv ρ t * ⟪K (u t), u t⟫ := fun t =>
    real_inner_smul_left _ _ _
  rw [norm_sq_eq_integral h6, inner_eq_integral_of_ae_eq (coeFn_timeOperator hρ.memLp_deriv K h4)
    h4]
  simp only [h7]
  have h8 := hu.integral_deriv_mul_inner_le_mul hρ hκ hK (ε := 1 / 16) (by
    rw [hu0]
    exact h0.trans (mul_le_mul_of_nonneg_left hE (by norm_num))) (by norm_num)
  refine h8.trans (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg
    (integral_nonneg fun t => sq_nonneg _) (integral_nonneg fun t => ?_)))
  exact mul_nonneg_of_nonpos_of_nonpos hρ.antitone.deriv_nonpos (hK.inner_nonpos hκ (u t))

/-- The estimate for elements of the kernel. -/
private theorem inner_timeOperator_nonpos
    {L : TwistedJets (twistForm q) imaginaryForms he} (hL : D L = 0) {w : M → FormSpace}
    (hw : IsKernelValue he A₀ {x | |τ x| < 1 / 2} L w)
    {x₀ : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)}
    (hx₀ : x₀.1 =ᵐ[frameVolume f] fun y => formTurn (R y) (w (j (0, y))))
    (h0 : -⟪S.formOperator hB x₀, x₀⟫ ≤ 1 / 16 * ∫ t in (-1 / 4)..(1 / 4),
      ∫ y, ‖deriv (fun s => formTurn (R y) (w (j (s, y)))) t‖ ^ 2 ∂frameVolume f) :
    ⟪timeOperator hρ.memLp_deriv (S.formOperator hB) (Φ (twistedValue _ _ he L)),
      Φ (twistedValue _ _ he L)⟫ ≤ 0 := by
  have hτ := h.contMDiff_time
  -- a function which is one near the slice at the time zero
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 3, 2 / 5, by norm_num, by norm_num⟩
  have hθc : HasCompactSupport fun x => χ (τ x) := by
    refine HasCompactSupport.intro (K := j '' (tsupport χ ×ˢ univ))
      ((χ.hasCompactSupport.isCompact.prod isCompact_univ).image_of_continuousOn
        (j.continuousOn.mono fun p _ => h.mem_source (mem_univ p.1))) fun x hx => ?_
    obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
    exact image_eq_zero_of_notMem_tsupport fun h1 => hx ⟨_, ⟨h1, mem_univ y⟩, hy⟩
  have hθ : IsBoundedCutoff e fun x => χ (τ x) :=
    isBoundedCutoff_of_hasCompactSupport he (χ.contDiff.comp_contMDiff hτ) hθc
  have hθG : ∀ (g : G) (x : M), χ (τ (g • x)) = χ (τ x) := fun g x => by rw [h.time_smul_line]
  have hO : IsOpen {x | |τ x| < 1 / 2} := isOpen_lt hτ.continuous.abs continuous_const
  have hθO : tsupport (fun x => χ (τ x)) ⊆ {x | |τ x| < 1 / 2} := by
    refine (tsupport_comp_subset_preimage (g := χ) hτ.continuous).trans fun x hx => ?_
    have h1 : τ x ∈ tsupport χ := hx
    rw [χ.tsupport_eq, mem_closedBall_zero_iff] at h1
    exact h1.trans_lt (by norm_num)
  set T := twistedJetSmul ht ht.isIsometricAction_twistForm he hθ hθG
  have hTL : IsSmoothJet (T L) fun x => χ (τ x) • w x :=
    hw.isSmoothJet ht hO (fun g x hx => by rwa [mem_ofPred_eq, h.time_smul_line]) hθ hθG hθO
  -- the estimate for forms with the same values near this slice
  have hc := Φ.continuous.comp (twistedValue (twistForm q) imaginaryForms he).continuous
  have hF := ((timeOperator hρ.memLp_deriv (S.formOperator hB)).continuous.comp hc).inner
    (𝕜 := ℝ) hc
  have h1 := le_of_forall_smooth ht h.isExhaustion T (L := L)
    (F := fun Y => ⟪timeOperator hρ.memLp_deriv (S.formOperator hB) (Φ (twistedValue _ _ he Y)),
      Φ (twistedValue _ _ he Y)⟫)
    (F' := fun Y => 1 / 2 * (‖Ψ (D Y)‖ ^ 2 + ⟪timeOperator hρ.memLp_deriv (S.formOperator hB)
      (Φ (twistedValue _ _ he Y)), Φ (twistedValue _ _ he Y)⟫)) hF
      (continuous_const.mul (((Ψ.continuous.comp D.continuous).norm.pow 2).add hF))
    fun X v hX hv => by
      set z := v + ((fun x => χ (τ x) • w x) - fun x => χ (τ x) • v x)
      have hz : ∀ t y, |t| ≤ 1 / 3 → z (j (t, y)) = w (j (t, y)) := fun t y ht => by
        have h1 : χ (τ (j (t, y))) = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by
          rwa [h.height _ (mem_univ _)]))
        simp [z, h1]
      refine inner_timeOperator_le h ht ht' hB hA₀ hA₀0 hA₀B hm hρ hP hD hκ hκ1 hK hΦ hΨ (z := z)
        (hX.add (hTL.sub (hX.twistedJetSmul ht ht.isIsometricAction_twistForm hθ hθG)))
        (hv.add ((hθc.smul_right (f' := w)).sub (hθc.smul_right (f' := v)))) (x₀ := x₀) ?_ ?_
      · simpa only [hz 0 _ (by norm_num)] using hx₀
      · refine h0.trans_eq (congrArg (1 / 16 * ·) (intervalIntegral.integral_congr fun t ht => ?_))
        rw [uIcc_of_le (by norm_num)] at ht
        refine integral_congr_ae (.of_forall fun y => congrArg (‖·‖ ^ 2)
          (Filter.EventuallyEq.deriv_eq ?_))
        filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : -(1 / 3) < t)
          (by linarith [ht.2] : t < 1 / 3)] with s hs
        rw [hz s y (abs_lt.2 hs).le]
  simp only [hL, map_zero, norm_zero] at h1
  linarith

omit hΦ hΨ in
/-- **Elements of the kernel of the linearised equation vanish** if the second derivative of the
term is small at their slices at the time zero, compared with their derivatives in the time. -/
theorem IsLinearization.eq_zero_of_slice
    (hinj : ∀ (a : TwistedJets (twistForm q) imaginaryForms hf) (r : ℝ), r ^ 2 = 1 →
      connectionOperator ht' hf hB a = r • S.formOperator hB (twistedValue _ _ hf a) → a = 0)
    {L : TwistedJets (twistForm q) imaginaryForms he} (hL : D L = 0) {w : M → FormSpace}
    (hw : IsKernelValue he A₀ {x | |τ x| < 1 / 2} L w)
    {x₀ : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)}
    (hx₀ : x₀.1 =ᵐ[frameVolume f] fun y => formTurn (R y) (w (j (0, y))))
    (h0 : -⟪S.formOperator hB x₀, x₀⟫ ≤ 1 / 16 * ∫ t in (-1 / 4)..(1 / 4),
      ∫ y, ‖deriv (fun s => formTurn (R y) (w (j (s, y)))) t‖ ^ 2 ∂frameVolume f) : L = 0 := by
  obtain ⟨Φ, Ψ, hΦ, hΨ⟩ := h.exists_isSliceIsometry_line hf he ht ht'
  have h1 := inner_timeOperator_nonpos h ht ht' hB hA₀ hA₀0 hA₀B hm hρ hP hD hκ hκ1 hK hΦ hΨ hL hw
    hx₀ h0
  have := completeSpace_frameSobolevJets (V := FormSpace) hf
  have : CompleteSpace (TwistedJets (twistForm q) imaginaryForms hf) :=
    (isClosed_twistedJets hf imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  obtain ⟨c, hc, hc'⟩ := exists_forall_norm_le_apply (compactResolvent_connectionOperator ht' hf hB)
    hK.1 (fun a ha => hinj a (-1) (by norm_num) (by
      rw [neg_one_smul, eq_neg_of_add_eq_zero_left ha])) fun a ha => hinj a 1 (by norm_num) (by
        rw [one_smul, sub_eq_zero.1 ha])
  have h2 := (isLineOperator_deformationOperator hΦ hΨ h hf he ht ht' hB hA₀ hA₀0 hA₀B
    hm).norm_sq_le (one_pow 2) hρ hK.1 hc hc' L
  have h3 := hD.apply_line hΦ hΨ h hf he ht ht' hB hA₀ hA₀0 hA₀B hm hρ hP L
  rw [hL, map_zero] at h3
  have h4 : ‖Φ (twistedValue _ _ he L)‖ ^ 2 ≤ (104 ^ 2 + 2 * c ^ 2) * (‖(0 : Lp (TwistedLp
      (twistForm q) imaginaryForms 2 (frameVolume f)) 2 (volume : Measure ℝ))‖ ^ 2 + 1 *
        ⟪timeOperator hρ.memLp_deriv (S.formOperator hB) (Φ (twistedValue _ _ he L)),
          Φ (twistedValue _ _ he L)⟫) := by
    rw [h3]
    exact h2
  rw [norm_zero, Φ.norm_map, zero_pow two_ne_zero, zero_add, one_mul] at h4
  have h5 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (h4.trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) h1)) (sq_nonneg _)))
  exact Subtype.ext (injective_jetValue he (congrArg Subtype.val h5))

end FurtherProofs.PropertyP
