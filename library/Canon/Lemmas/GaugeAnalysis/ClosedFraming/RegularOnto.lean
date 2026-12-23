/-
Regularity of a trajectory is surjectivity of the shifted linearised operator.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FlowLineRegular
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.VelocityOperator
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.DampedAdjoint

/-!
# Regular trajectories and the shifted linearised operator

Along a trajectory between non-degenerate critical points let `D` be the linearised operator less
`p t` times the function, where the rate `p` does not increase and approaches its ends
exponentially, as `-2 r tanh t` and every constant do.  If the ends of `D` have no kernel, a
functional on bounded paths which kills all right hand sides of `D` is the pairing with a decaying
family of forms in the Coulomb gauge that solves the adjoint equation.  So the trajectory is
regular if and only if `D` reaches all bounded paths.

## Main results

* `FarTopology.InstantonClosed.exists_adjoint_of_annihilates_velocity`: the functionals.
* `FarTopology.InstantonClosed.isRegular_iff_forall_exists_isWeak`: regularity.
* `FarTopology.InstantonClosed.isRegular_of_forall_eq`: constant trajectories.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  (P : PerturbationFamily e) (π : P.Element)

variable {P π} {α β : Form M} {A : ℝ → Form M}

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The shifts approach their ends exponentially. -/
theorem exists_rate_tanh (r : ℝ) : ∃ κ > 0, ∃ C, 0 ≤ C ∧
    (∀ t, 0 ≤ t → |-2 * r * Real.tanh t - -2 * r| ≤ C * Real.exp (-κ * t)) ∧
    ∀ t, t ≤ 0 → |-2 * r * Real.tanh t - 2 * r| ≤ C * Real.exp (κ * t) := by
  refine ⟨2, two_pos, 4 * |r|, by positivity, fun t _ => ?_, fun t _ => ?_⟩
  · rw [show -2 * r * Real.tanh t - -2 * r = -(2 * r) * (Real.tanh t - 1) by ring, abs_mul,
      abs_neg, abs_mul, abs_two]
    exact (mul_le_mul_of_nonneg_left abs_tanh_sub_one_le (by positivity)).trans_eq (by ring)
  · rw [show -2 * r * Real.tanh t - 2 * r = -(2 * r) * (Real.tanh t + 1) by ring, abs_mul,
      abs_neg, abs_mul, abs_two]
    exact (mul_le_mul_of_nonneg_left abs_tanh_add_one_le (by positivity)).trans_eq (by ring)

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The shifts do not increase. -/
theorem exists_damping_tanh {r : ℝ} (hr : 0 ≤ r) : ∃ p' : ℝ → ℝ,
    ∀ t, HasDerivAt (fun s => -2 * r * Real.tanh s) (p' t) t ∧ p' t ≤ 0 := by
  refine ⟨_, fun t => ⟨(hasDerivAt_tanh t).const_mul _, ?_⟩⟩
  obtain ⟨h1, h2⟩ := abs_lt.1 (Real.abs_tanh_lt_one t)
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)

variable (h : IsFlowLine P π α β A) (hα : IsConnection α) (hβ : IsConnection β) {p : ℝ → ℝ}
  {pm pp : ℝ}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hB : IsZeroOrderPath hα (velocityTerm P π hα h.1 p 0) B)
  (hrate : ∃ κ > 0, ∃ C, 0 ≤ C ∧ (∀ t, 0 ≤ t → |p t - pp| ≤ C * Real.exp (-κ * t)) ∧
    ∀ t, t ≤ 0 → |p t - pm| ≤ C * Real.exp (κ * t))

include h hβ hB hrate in
/-- The term of the shifted operator converges exponentially to those of its ends. -/
theorem exists_velocityTerm_sub_le :
    ∃ κ > 0, ∃ C, (∀ Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
        (∀ u : PairFields e, Bc u = ((extendedHessianEnd hα u -
          shiftedHessianEnd P π hβ pp 0 u : PairFields e) : Completion (PairFields e))) →
        ∀ t, 0 ≤ t → ‖B t - Bc‖ ≤ C * Real.exp (-κ * t)) ∧
      ∀ Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
        (∀ u : PairFields e, Bc u = ((extendedHessianEnd hα u -
          shiftedHessianEnd P π hα pm 0 u : PairFields e) : Completion (PairFields e))) →
        ∀ t, t ≤ 0 → ‖B t - Bc‖ ≤ C * Real.exp (κ * t) := by
  obtain ⟨-, κ, hκ, C, hC, hp, hm⟩ := exists_hessianEnd_sub_le_of_isFlowLine hα h hα hβ
  obtain ⟨κ₁, hκ₁, C₁, hC₁, hp', hm'⟩ := hrate
  obtain ⟨L, hL0, hL⟩ : ∃ L, 0 ≤ L ∧ ∀ u : PairFields e, ‖functionEnd u‖ ≤ L * ‖u‖ := by
    refine ⟨‖(isJetBounded_functionEnd (e := e)).extension‖, norm_nonneg _, fun u => ?_⟩
    have h := (isJetBounded_functionEnd (e := e)).extension.le_opNorm
      (u : Completion (PairFields e))
    rwa [IsJetBounded.extension_coe, Completion.norm_coe, Completion.norm_coe] at h
  set κ' := min κ κ₁
  refine ⟨κ', lt_min hκ hκ₁, C + C₁ * L, fun Bc hBc t ht => ?_, fun Bc hBc t ht => ?_⟩
  all_goals
    refine norm_le_of_forall_coe (by positivity) fun u => ?_
    rw [sub_apply, hB.apply_coe, hBc, ← Completion.coe_sub, Completion.norm_coe, add_mul, add_mul]
  · rw [show velocityTerm P π hα h.1 p 0 t u -
        (extendedHessianEnd hα u - shiftedHessianEnd P π hβ pp 0 u) =
        -(hessianEnd P π (h.1 t) u - hessianEnd P π hβ u) - (p t - pp) • functionEnd u by
      simp only [velocityTerm, shiftedHessianEnd, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, Pi.zero_apply, zero_smul, sub_smul]
      abel]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg]
      refine (hp t ht u).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 ?_) hC) (norm_nonneg _))
      nlinarith [min_le_left κ κ₁]
    · rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul ((hp' t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (show -κ₁ * t ≤ -κ' * t by nlinarith [min_le_right κ κ₁])) hC₁)) (hL u) (norm_nonneg _)
          (by positivity)).trans_eq (by ring)
  · rw [show velocityTerm P π hα h.1 p 0 t u -
        (extendedHessianEnd hα u - shiftedHessianEnd P π hα pm 0 u) =
        -(hessianEnd P π (h.1 t) u - hessianEnd P π hα u) - (p t - pm) • functionEnd u by
      simp only [velocityTerm, shiftedHessianEnd, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, Pi.zero_apply, zero_smul, sub_smul]
      abel]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg]
      refine (hm t ht u).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 ?_) hC) (norm_nonneg _))
      nlinarith [min_le_left κ κ₁]
    · rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul ((hm' t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (show κ₁ * t ≤ κ' * t by nlinarith [min_le_right κ κ₁])) hC₁)) (hL u) (norm_nonneg _)
          (by positivity)).trans_eq (by ring)

variable (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P π β)
  (hdamp : ∃ p' : ℝ → ℝ, ∀ t, HasDerivAt p (p' t) t ∧ p' t ≤ 0)
  (hm : Function.Injective (shiftedHessianEnd P π hα pm 0))
  (hp : Function.Injective (shiftedHessianEnd P π hβ pp 0))

include h hβ hB hrate hαn hβn hm hp in
/-- The functionals which kill all right hand sides are pairings with decaying solutions of the
adjoint equation. -/
theorem exists_adjointSection :
    ∀ Λ : (ℝ →ᵇ Completion (PairFields e)) →ₗ[ℝ] ℝ,
      (∀ f v : ℝ →ᵇ Completion (PairFields e),
        IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hα)) B f v → Λ f = 0) →
      ∃ w : smoothPaths M, (w : PairPath M) ∈ sections e ∧
        (∀ t, timeDeriv (w : PairPath M) t = toPair
          (velocityTerm P π hα h.1 p 0 t (smoothField e w t) -
            extendedHessianEnd hα (smoothField e w t))) ∧
        ∀ f, Λ f = ∫ t, ⟪f t, (smoothField e w t : Completion (PairFields e))⟫ := by
  intro Λ hΛ
  obtain ⟨κ, hκ, C, hlp, hlm⟩ := exists_velocityTerm_sub_le h hα hβ hB hrate
  obtain ⟨Bp, hBp, hBps, ι, b, ev, lam, hb, hAe, hne, hfin⟩ :=
    exists_shiftedEnd P π hα hβ hβn _ _ hp
  obtain ⟨Bm, hBm, hBms, ι', b', ev', lam', hb', hAe', hne', hfin'⟩ :=
    exists_shiftedEnd P π hα hα hαn _ _ hm
  obtain ⟨κ', hκ', hrep⟩ := exists_adjoint_of_annihilates (B := B) (C := C)
    (fun φ ψ => by
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, inner_neg_left,
        inner_neg_right, Completion.inner_coe, isSymmetric_extendedHessianEnd hα φ ψ])
    (hB.inner_symm (isSymmetric_velocityTerm P π hα h.1 _ _))
    hBps hBms hb hAe hne hfin hb' hAe' hne' hfin' hκ
    (fun t ht => by simpa [abs_of_nonneg ht] using hlp Bp hBp t ht)
    (fun t ht => by simpa [abs_of_nonpos ht] using hlm Bm hBm t ht)
  obtain ⟨g, ⟨Cg, hCg⟩, hgw, hΛg⟩ := hrep Λ hΛ
  have hmem : (fun t => g (-t)) ∈ weightedBounded (weightExponent (-κ') κ') :=
    mem_weightedBounded_weightExponent_iff.2 ⟨g.continuous.comp continuous_neg,
      ⟨Cg, fun t ht => (hCg (-t)).trans_eq (by rw [abs_neg, abs_of_nonpos ht]; ring_nf)⟩,
      Cg, fun t ht => (hCg (-t)).trans_eq (by rw [abs_neg, abs_of_nonneg ht])⟩
  obtain ⟨w, hw, heq, hwg⟩ := hB.exists_adjointPath hmem hgw
  rw [neg_neg] at hw
  refine ⟨w, mem_sections_iff.2 ⟨κ', hκ', hw⟩, heq, fun f => ?_⟩
  simp only [hwg, neg_neg, hΛg]

include h hβ hB hrate hαn hβn hdamp hm hp in
/-- **The cokernel of the shifted operator** consists of decaying families of forms in the Coulomb
gauge which solve the adjoint equation. -/
theorem exists_adjoint_of_annihilates_velocity (Λ : (ℝ →ᵇ Completion (PairFields e)) →ₗ[ℝ] ℝ)
    (hΛ : ∀ f v : ℝ →ᵇ Completion (PairFields e),
      IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hα)) B f v → Λ f = 0) :
    ∃ c : smoothPaths M, (c : PairPath M) ∈ sections e ∧
      (∀ t, ((c : PairPath M) t).1 = 0) ∧
      (∀ t, covAdjoint e (A t) ((c : PairPath M) t).2 = 0) ∧
      (∀ t a x, formVelocity (fun s => ((c : PairPath M) s).2) t a x =
        -(starCovCurl e (A t) ((c : PairPath M) t).2 a x +
          P.gradientDeriv π (A t) ((c : PairPath M) t).2 a x)) ∧
      ∀ f, Λ f = ∫ t, ⟪f t, (smoothField e c t : Completion (PairFields e))⟫ := by
  obtain ⟨w, hw, heq, hpair⟩ := exists_adjointSection h hα hβ hB hrate hαn hβn hm hp Λ hΛ
  have heq' : ∀ t, timeDeriv (w : PairPath M) t = -hessian P π (A t) ((w : PairPath M) t) -
      (p t • ((w : PairPath M) t).1, 0) := fun t => by
    rw [heq, toPair_velocityTerm, toPair_smoothField, Pi.zero_apply, zero_smul, neg_add]
    exact (sub_eq_add_neg _ _).symm
  obtain ⟨p', hp'⟩ := hdamp
  obtain ⟨κ, hκ, C, hC, hpp, hpm⟩ := hrate
  have hz := eq_zero_of_damped_adjoint h (c := p) (c' := p') (fun t => (hp' t).1)
    (fun t => (hp' t).2) ⟨max |pp| |pm| + C, fun t => ?_⟩ hw heq'
  swap
  · rcases le_total 0 t with ht | ht
    · linarith [abs_sub_abs_le_abs_sub (p t) pp, le_max_left |pp| |pm|, hpp t ht,
        mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 (by nlinarith : -κ * t ≤ 0))]
    · linarith [abs_sub_abs_le_abs_sub (p t) pm, le_max_right |pp| |pm|, hpm t ht,
        mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 (by nlinarith : κ * t ≤ 0))]
  refine ⟨w, hw, fun t => (hz t).1, fun t => (hz t).2, fun t a x => ?_, hpair⟩
  have h1 := congrFun (congrFun (congrArg Prod.snd (heq' t)) a) x
  have h0 : covDeriv e (A t) 0 a x = 0 := by
    simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
      Ring.lie_def]
    exact add_zero _
  rw [show formVelocity (fun s => ((w : PairPath M) s).2) t a x =
    (timeDeriv (w : PairPath M) t).2 a x from rfl, h1]
  simp [hessian, extendedHessian, (hz t).1, h0]

include h hβ hB hrate hαn hβn hm hp in
/-- Where the shifted operator reaches all bounded paths it reaches all decaying sections. -/
theorem exists_section_velocity {D : PairPath M → PairPath M}
    (hD : ∀ (u : smoothPaths M) t, D u t = timeDeriv (u : PairPath M) t +
      toPair (velocityTerm P π hα h.1 p 0 t (smoothField e u t) -
        extendedHessianEnd hα (smoothField e u t)))
    (hsurj : ∀ f : ℝ →ᵇ Completion (PairFields e), ∃ v : ℝ →ᵇ Completion (PairFields e),
      IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hα)) B f v) :
    ∀ w ∈ sections e, ∃ u ∈ sections e, D u = w := fun w hw => by
  obtain ⟨κ, hκ, C, hlp, hlm⟩ := exists_velocityTerm_sub_le h hα hβ hB hrate
  obtain ⟨Bp, hBp, hBps, ι, b, ev, lam, hb, hAe, hne, hfin⟩ :=
    exists_shiftedEnd P π hα hβ hβn _ _ hp
  obtain ⟨Bm, hBm, hBms, ι', b', ev', lam', hb', hAe', hne', hfin'⟩ :=
    exists_shiftedEnd P π hα hα hαn _ _ hm
  have hsymm : ∀ φ ψ : PairFields e,
      ⟪(-(toCompletion ∘ₗ extendedHessianEnd (e := e) hα)) φ, toCompletion ψ⟫ =
        ⟪toCompletion φ, (-(toCompletion ∘ₗ extendedHessianEnd (e := e) hα)) ψ⟫ := fun φ ψ => by
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, inner_neg_left,
      inner_neg_right, Completion.inner_coe, isSymmetric_extendedHessianEnd hα φ ψ]
  obtain ⟨μ, hμ, hgap⟩ := exists_gap hne hfin
  obtain ⟨μ', hμ', hgap'⟩ := exists_gap hne' hfin'
  have hgp : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hα)) Bp μ := by
    simpa using isEndGap_of_eigenbasis hb hAe hsymm hBps hfin hμ 0 fun k => by
      simpa using hgap k
  have hgm : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hα)) Bm μ' := by
    simpa using isEndGap_of_eigenbasis hb' hAe' hsymm hBms hfin' hμ' 0 fun k => by
      simpa using hgap' k
  let g : sectionsSubmodule e := ⟨w, (Set.ext_iff.1 coe_sectionsSubmodule w).2 hw⟩
  obtain ⟨x, hx⟩ := hsurj (boundedFields hα g)
  obtain ⟨u, -, hu⟩ :=
    hB.exists_section_of_isWeak hα hD hκ (hlp Bp hBp) (hlm Bm hBm) hgp hgm g x hx
  exact ⟨u, mem_sections u, hu⟩

omit [T2Space M] [ConnectedSpace M] in
/-- The shifted operator on a smooth path of pairs. -/
theorem toPair_velocityTerm_smoothField (u : smoothPaths M) (t : ℝ) :
    timeDeriv (u : PairPath M) t +
      toPair (velocityTerm P π hα h.1 p 0 t (smoothField e u t) -
        extendedHessianEnd hα (smoothField e u t)) =
      linearizedOperator P π A u t - (p t • ((u : PairPath M) t).1, 0) := by
  rw [toPair_velocityTerm, toPair_smoothField, Pi.zero_apply, zero_smul, linearizedOperator,
    neg_add, ← sub_eq_add_neg, add_sub, ← sub_eq_add_neg]

include h hβ hB hrate hαn hβn hdamp hm hp in
/-- Where no decaying family of forms solves the adjoint equation the operator is onto. -/
theorem exists_isWeak_of_adjoint_eq_zero
    (h0 : ∀ c : smoothPaths M, (c : PairPath M) ∈ sections e →
      (∀ t, ((c : PairPath M) t).1 = 0) → (∀ t, covAdjoint e (A t) ((c : PairPath M) t).2 = 0) →
      (∀ t a x, formVelocity (fun s => ((c : PairPath M) s).2) t a x =
        -(starCovCurl e (A t) ((c : PairPath M) t).2 a x +
          P.gradientDeriv π (A t) ((c : PairPath M) t).2 a x)) →
      (∀ f v : ℝ →ᵇ Completion (PairFields e),
        IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd (e := e) hα)) B f v →
        ∫ t, ⟪f t, (smoothField e c t : Completion (PairFields e))⟫ = 0) →
      ∀ t, smoothField e c t = 0) (f : ℝ →ᵇ Completion (PairFields e)) :
    ∃ v : ℝ →ᵇ Completion (PairFields e),
      IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd (e := e) hα)) B f v := by
  let R : Submodule ℝ (ℝ →ᵇ Completion (PairFields e)) :=
    rightHandSides toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hα)) B
  by_contra hne0
  obtain ⟨Λ, hΛf, hΛ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := R)
    (fun hf : f ∈ R => hne0 hf) inferInstance
  have hkill : ∀ g v : ℝ →ᵇ Completion (PairFields e),
      IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hα)) B g v → Λ g = 0 :=
    fun g v hgv => (Submodule.mem_bot ℝ).1 (hΛ ▸ Submodule.mem_map_of_mem ⟨v, hgv⟩)
  obtain ⟨c, hc, hc1, hcd, hcv, hΛc⟩ :=
    exists_adjoint_of_annihilates_velocity h hα hβ hB hrate hαn hβn hdamp hm hp Λ hkill
  refine hΛf ?_
  rw [hΛc]
  simp [h0 c hc hc1 hcd hcv fun g v hgv => (hΛc g).symm.trans (hkill g v hgv),
    Completion.coe_zero]

include h hβ hB hrate hαn hβn hdamp hm hp in
/-- **Regularity** is surjectivity of the shifted operator on bounded paths. -/
theorem isRegular_iff_forall_exists_isWeak :
    IsRegular P π A ↔ ∀ f : ℝ →ᵇ Completion (PairFields e),
      ∃ v : ℝ →ᵇ Completion (PairFields e),
        IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hα)) B f v := by
  set D : PairPath M → PairPath M := fun u t =>
    linearizedOperator P π A u t - (p t • (u t).1, 0)
  have hD : ∀ (u : smoothPaths M) t, D u t = timeDeriv (u : PairPath M) t +
      toPair (velocityTerm P π hα h.1 p 0 t (smoothField e u t) -
        extendedHessianEnd hα (smoothField e u t)) :=
    fun u t => (toPair_velocityTerm_smoothField h hα u t).symm
  have hrow : ∀ (u : PairPath M) t, (D u t).2 = (linearizedOperator P π A u t).2 :=
    fun u t => sub_zero _
  refine ⟨fun hreg f => exists_isWeak_of_adjoint_eq_zero h hα hβ hB hrate hαn hβn hdamp hm hp
    (fun c hc hc1 _ _ hkill t => ?_) f, fun hsurj w hw => ?_⟩
  · obtain ⟨u, hu, huc⟩ := hreg c hc
    have hus : u ∈ sectionsSubmodule e := (Set.ext_iff.1 coe_sectionsSubmodule u).2 hu
    have hws := hB.maps_sections hα hD u hus
    have h0 := hkill _ _ (hB.isWeak_boundedFields hα hD (u := ⟨u, hus⟩) (f := ⟨_, hws⟩) rfl)
    have hc0 : (c : PairPath M) = 0 := eq_zero_of_row (fun t => congrFun (hc1 t)) hc.2.1
      hc.2.2.2 (v := D u) (fun t => (hrow u t).trans (huc t))
      ((integral_congr_ae (Eventually.of_forall fun t => by
        show _ = ⟪(smoothField e ⟨_, sectionsSubmodule_le_smoothPaths hws⟩ t :
          Completion (PairFields e)), _⟫
        rw [Completion.inner_coe, inner_eq_integral_pairInner, toPair_smoothField,
          toPair_smoothField])).trans h0)
    exact toPair_injective (by rw [toPair_smoothField, hc0, map_zero]; rfl)
  · obtain ⟨u, hu, hDu⟩ :=
      exists_section_velocity h hα hβ hB hrate hαn hβn hm hp hD hsurj w hw
    exact ⟨u, hu, fun t => (hrow u t).symm.trans (congrArg Prod.snd (congrFun hDu t))⟩

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- Pairs without functions pair as their forms. -/
theorem integral_pairInner_zero_fst {u v : Pair M} (hv : v.1 = 0) :
    ∫ x, pairInner u v x ∂Manifold.frameVolume e.toFun = l2Inner e u.2 v.2 := by
  simp [pairInner, l2Inner, hv]

omit [ConnectedSpace M] in
/-- A decaying solution of the adjoint equation of a constant trajectory is zero. -/
theorem eq_zero_of_constant_adjoint {a : Form M} (ha : IsConnection a) {c : smoothPaths M}
    (hc : (c : PairPath M) ∈ sections e) (hc1 : ∀ t, ((c : PairPath M) t).1 = 0)
    (hcd : ∀ t, covAdjoint e a ((c : PairPath M) t).2 = 0)
    (hcv : ∀ t i x, formVelocity (fun s => ((c : PairPath M) s).2) t i x =
      -(starCovCurl e a ((c : PairPath M) t).2 i x +
        P.gradientDeriv π a ((c : PairPath M) t).2 i x)) :
    ∀ t, smoothField e c t = 0 := by
  obtain ⟨ι, b, ev, lam, hb, heig, -⟩ :=
    exists_eigenBasis (solvableOperator_hessianEnd P π ha).toRegularOperator
  obtain ⟨δ, hδ, hbd⟩ := mem_sections_iff.1 hc
  obtain ⟨-, ⟨Cm, hCm⟩, Cp, hCp⟩ :=
    mem_weightedBounded_weightExponent_iff.1 (coe_smoothField_mem_weightedBounded ha hbd)
  set z : ℝ → Form M := fun s => ((c : PairPath M) s).2
  have hz : IsSmoothPath z := c.2.1.2
  have hq0 : ∀ k t, ⟪ev k, smoothField e c t⟫ = 0 := fun k => by
    set v : Form M := (toPair (ev k)).2
    set q : ℝ → ℝ := fun t => ⟪ev k, smoothField e c t⟫
    have hqz : ∀ t, q t = l2Inner e v (z t) := fun t => by
      simp only [q, inner_eq_integral_pairInner, toPair_smoothField]
      exact integral_pairInner_zero_fst (hc1 t)
    have hv : IsSmoothPath fun _ : ℝ => v := fun i =>
      ((isSmoothPair_toPair (ev k)).2.2 i).1.comp contMDiff_snd
    have hvel : ∀ t, l2Inner e v (formVelocity z t) = -lam k * q t := fun t => by
      have hsym := integral_pairInner_hessian_comm P π ha (isSmoothPair_toPair (ev k))
        (isSmoothPair_slice c.2 t)
      rw [← toPair_hessianEnd P π ha (ev k), heig, map_smul] at hsym
      have h1 : ∫ x, pairInner (lam k • toPair (ev k)) ((c : PairPath M) t) x
          ∂Manifold.frameVolume e.toFun = lam k * q t := by
        rw [hqz, integral_pairInner_zero_fst (hc1 t)]
        simp only [l2Inner, ← integral_const_mul, Finset.mul_sum]
        refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun i _ => ?_)
        exact real_inner_smul_left _ _ _
      have h2 : hessian P π a ((c : PairPath M) t) = (0, -formVelocity z t) := by
        refine Prod.ext ?_ (funext fun i => funext fun x => ?_)
        · simp [hessian, extendedHessian, hcd]
        · have h0 : covDeriv e a 0 i x = 0 := by
            simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
              Ring.lie_def]
            exact add_zero _
          simp [hessian, extendedHessian, hc1, h0, hcv, z]
      rw [h1, h2, integral_pairInner_zero_fst rfl] at hsym
      simp only [neg_mul, hsym, l2Inner, Pi.neg_apply, inner_neg_right, Finset.sum_neg_distrib,
        integral_neg, neg_neg]
      rfl
    have hd : ∀ t, HasDerivAt (fun s => Real.exp (lam k * s) * q s) 0 t := fun t => by
      have h2 := hasDerivAt_l2Inner e hv hz t
      rw [show formVelocity (fun _ : ℝ => v) t = 0 from funext fun i => funext fun x =>
        deriv_const t (v i x), hvel,
        show l2Inner e 0 (z t) = 0 by simp [l2Inner], zero_add] at h2
      simp only [← hqz] at h2
      exact ((((hasDerivAt_id t).const_mul (lam k)).exp).fun_mul h2).congr_deriv (by
        simp only [id_eq]
        ring)
    have hconst : ∀ s t, Real.exp (lam k * s) * q s = Real.exp (lam k * t) * q t :=
      is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) fun t => (hd t).deriv
    have hle : ∀ s {C : ℝ}, ‖(smoothField e c s : Completion (PairFields e))‖ ≤
        C * Real.exp (-δ * |s|) → lam k * s ≤ 0 →
        ∀ t, ‖Real.exp (lam k * t) * q t‖ ≤ ‖ev k‖ * C * Real.exp (-δ * |s|) :=
      fun s {C} hs hls t => by
      rw [hconst t s, norm_mul, Real.norm_eq_abs, Real.abs_exp, mul_assoc]
      refine (mul_le_mul (Real.exp_le_one_iff.2 hls) (norm_inner_le_norm _ _) (norm_nonneg _)
        zero_le_one).trans ?_
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left (by rwa [Completion.norm_coe] at hs) (norm_nonneg _)
    intro t
    refine (mul_eq_zero.1 (norm_le_zero_iff.1 ?_)).resolve_left (Real.exp_ne_zero (lam k * t))
    rcases le_total (lam k) 0 with hl | hl
    · refine ge_of_tendsto (f := fun s => ‖ev k‖ * Cp * Real.exp (-δ * |s|)) ?_
        ((eventually_ge_atTop 0).mono fun s hs => hle s
          (by simpa [abs_of_nonneg hs] using hCp s hs) (mul_nonpos_of_nonpos_of_nonneg hl hs) t)
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_abs_atTop_atTop.const_mul_atTop_of_neg
        (neg_lt_zero.2 hδ))).const_mul _
    · refine ge_of_tendsto (f := fun s => ‖ev k‖ * Cm * Real.exp (-δ * |s|)) ?_
        ((eventually_le_atBot 0).mono fun s hs => hle s
          (by simpa [abs_of_nonpos hs] using hCm s hs) (mul_nonpos_of_nonneg_of_nonpos hl hs) t)
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_abs_atBot_atTop.const_mul_atTop_of_neg
        (neg_lt_zero.2 hδ))).const_mul _
  intro t
  refine Completion.coe_injective _ ?_
  rw [Completion.coe_zero]
  refine b.repr.map_eq_zero_iff.1 ?_
  ext k
  rw [HilbertBasis.repr_apply_apply, ← hb, Completion.inner_coe, hq0]
  rfl

include h hβ hB hrate hαn hβn hdamp hm hp in
/-- **A constant trajectory is regular.** -/
theorem isRegular_of_forall_eq (hconst : ∀ t, A t = α) : IsRegular P π A := by
  refine (isRegular_iff_forall_exists_isWeak h hα hβ hB hrate hαn hβn hdamp hm hp).2 fun f =>
    exists_isWeak_of_adjoint_eq_zero h hα hβ hB hrate hαn hβn hdamp hm hp
      (fun c hc hc1 hcd hcv _ => ?_) f
  simp only [hconst] at hcd hcv
  exact eq_zero_of_constant_adjoint hα hc hc1 hcd hcv

end FarTopology.InstantonClosed
