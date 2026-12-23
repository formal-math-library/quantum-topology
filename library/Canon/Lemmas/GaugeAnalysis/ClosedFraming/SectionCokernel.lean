/-
The cokernel of an operator of the cylinder on weighted smooth paths of pairs.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SectionTransfer
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.AdjointKernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.OrientationDecay

/-!
# The cokernel on weighted paths of pairs

Let `D u = u' + K(t) u - T u` with symmetric `K(t)` of order zero which converges exponentially at
both ends, `T` the extended Hessian of a fixed connection, and let the rates `a`, `b` of a weight
avoid the eigenvalues of the two ends.  A functional which kills the values of `D` on paths with
this weight is the pairing with a smooth path of pairs `w` with `w' = K(t) w - T w` that grows
more slowly than the weight.  So a weighted smooth path orthogonal to all these `w` is a value of
`D` on a weighted smooth path.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsZeroOrderPath.exists_adjointPath_of_annihilates`: the
  functionals.
* `FarTopology.InstantonClosed.Cylinder.IsZeroOrderPath.exists_solution_of_orthogonal`: the values.
-/

open Set Module Filter Topology UniformSpace MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

/-- Reversal of time keeps bounded smooth functions. -/
theorem IsBddSmooth.comp_neg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {j : ℕ}
    {u : ℝ → X} (h : IsBddSmooth j u) : IsBddSmooth j fun t => u (-t) := by
  induction j generalizing u with
  | zero => exact ⟨h.continuous.comp continuous_neg, h.exists_bound.imp fun _ hC t => hC (-t)⟩
  | succ j ih =>
    obtain ⟨hb, u', hd, hu'⟩ := id h
    refine ⟨hb.imp fun _ hC t => hC (-t), fun t => -u' (-t), fun t => ?_, ?_⟩
    · simpa [Function.comp_def] using (hd (-t)).scomp t (hasDerivAt_neg t)
    · simpa using (ih hu').map (-ContinuousLinearMap.id ℝ X)

/-- The exponent in reversed time. -/
theorem weightExponent_apply_neg (a b t : ℝ) :
    weightExponent a b (-t) = weightExponent (-b) (-a) t := by
  simp only [weightExponent, neg_neg]
  ring

section Abstract

variable {ι ι' S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {i A : S →ₗ[ℝ] H}
  {B : ℝ →ᵇ (H →L[ℝ] H)} {Bp Bm : H →L[ℝ] H}
  {bp : HilbertBasis ι ℝ H} {ep : ι → S} {lam : ι → ℝ}
  {bm : HilbertBasis ι' ℝ H} {em : ι' → S} {lam' : ι' → ℝ} {a b C κ₀ : ℝ}
  (hsymm : ∀ p q, ⟪A p, i q⟫ = ⟪i p, A q⟫) (hB : ∀ t x y, ⟪B t x, y⟫ = ⟪x, B t y⟫)
  (hBp : ∀ x y, ⟪Bp x, y⟫ = ⟪x, Bp y⟫) (hBm : ∀ x y, ⟪Bm x, y⟫ = ⟪x, Bm y⟫)
  (hie : ∀ k, i (ep k) = bp k) (hAe : ∀ k, A (ep k) + Bp (bp k) = lam k • bp k)
  (hne : ∀ k, lam k ≠ b) (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|)
  (hie' : ∀ k, i (em k) = bm k) (hAe' : ∀ k, A (em k) + Bm (bm k) = lam' k • bm k)
  (hne' : ∀ k, lam' k ≠ a) (hfin' : ∀ N, ∃ F : Finset ι', ∀ k ∉ F, N ≤ |lam' k|)
  (hκ₀ : 0 < κ₀) (hlimp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ₀ * |t|))
  (hlimm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (-κ₀ * |t|))

include hsymm hB hBp hBm hie hAe hne hfin hie' hAe' hne' hfin' hκ₀ hlimp hlimm

/-- **The weighted cokernel.**  A functional on bounded paths which kills all right hand sides of
the weighted equation is the weighted pairing with a weak solution of the reversed equation which
grows more slowly than the weight. -/
theorem exists_weightedAdjoint_of_annihilates :
    ∃ κ > 0, ∀ Λ : (ℝ →ᵇ H) →ₗ[ℝ] ℝ,
      (∀ f v : ℝ →ᵇ H, IsWeak i A
        (fun t => B t - deriv (weightExponent a b) t • ContinuousLinearMap.id ℝ H) f v → Λ f = 0) →
      ∃ x ∈ weightedBounded (H := H) (weightExponent (b - κ) (a + κ)),
        IsWeak i A (B.compContinuous ⟨fun t => -t, continuous_neg⟩) 0 x ∧
        ∀ f, Λ f = ∫ t, ⟪f t, Real.exp (-weightExponent a b t) • x (-t)⟫ := by
  set φ := weightExponent a b
  set d := deriv φ
  have hd : Continuous d := (contDiff_weightExponent a b).continuous_deriv (by simp)
  obtain ⟨Cd, hCd⟩ := (isBddSmooth_deriv_weightExponent a b 0).exists_bound
  set B₁ : ℝ →ᵇ (H →L[ℝ] H) :=
    B - scalePath d hd (C := Cd) hCd
      (BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ _))
  have hB₁coe : (B₁ : ℝ → _) = fun t => B t - d t • ContinuousLinearMap.id ℝ _ :=
    funext fun t => by simp [B₁]
  have hlim : ∀ {B₀ : H →L[ℝ] H} {c : ℝ} {t : ℝ},
      ‖B t - B₀‖ ≤ C * Real.exp (-κ₀ * |t|) → (1 < |t| → d t = c) →
      ‖B₁ t - (B₀ - c • ContinuousLinearMap.id ℝ _)‖ ≤
        (C + (Cd + |c|) * Real.exp κ₀) * Real.exp (-κ₀ * |t|) := fun {B₀ c t} h hc => by
    rw [hB₁coe, show B t - d t • ContinuousLinearMap.id ℝ _ -
      (B₀ - c • ContinuousLinearMap.id ℝ _) = (B t - B₀) + (c - d t) • ContinuousLinearMap.id ℝ _ by
        module, add_mul]
    refine (norm_add_le _ _).trans (add_le_add h ?_)
    have hCd0 : 0 ≤ Cd := (norm_nonneg _).trans (hCd t)
    rcases le_or_gt |t| 1 with ht | ht
    · refine (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        ContinuousLinearMap.norm_id_le).trans ?_)
      rw [mul_assoc, ← Real.exp_add]
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp (by nlinarith)))
      have := hCd t
      simp only [Real.norm_eq_abs] at this ⊢
      linarith [abs_sub c (d t)]
    · simp only [hc ht, sub_self, zero_smul, norm_zero]
      positivity
  have hdp : ∀ t, 0 ≤ t → 1 < |t| → d t = b := fun t ht h1 => by
    rw [abs_of_nonneg ht] at h1
    simp [d, φ, (weightExponent_eventuallyEq_atTop a b t h1).deriv_eq]
  have hdm : ∀ t, t ≤ 0 → 1 < |t| → d t = a := fun t ht h1 => by
    rw [abs_of_nonpos ht] at h1
    simp [d, φ, (weightExponent_eventuallyEq_atBot a b t (by linarith)).deriv_eq]
  obtain ⟨κ, hκ, hrep⟩ := exists_adjoint_of_annihilates (B := B₁)
    (Bp := Bp - b • ContinuousLinearMap.id ℝ _) (Bm := Bm - a • ContinuousLinearMap.id ℝ _)
    (lam := fun k => lam k - b) (lam' := fun k => lam' k - a) hsymm
    (fun t x y => by
      simp [hB₁coe, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hB])
    (fun x y => by
      simp [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hBp])
    (fun x y => by
      simp [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hBm])
    hie (fun k => by
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, sub_smul]
      rw [← hAe k]
      abel)
    (fun k => sub_ne_zero.2 (hne k))
    (fun N => (hfin (N + |b|)).imp fun F hF k hk => by
      linarith [hF k hk, abs_sub_abs_le_abs_sub (lam k) b])
    hie' (fun k => by
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, sub_smul]
      rw [← hAe' k]
      abel)
    (fun k => sub_ne_zero.2 (hne' k))
    (fun N => (hfin' (N + |a|)).imp fun F hF k hk => by
      linarith [hF k hk, abs_sub_abs_le_abs_sub (lam' k) a])
    hκ₀ (C := C + (Cd + (|a| + |b|)) * Real.exp κ₀)
    (fun t ht => (hlim (hlimp t ht) (hdp t ht)).trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (le_add_of_nonneg_left (abs_nonneg a))) (Real.exp_pos _).le))
      (Real.exp_pos _).le))
    (fun t ht => (hlim (hlimm t ht) (hdm t ht)).trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (le_add_of_nonneg_right (abs_nonneg b))) (Real.exp_pos _).le))
      (Real.exp_pos _).le))
  refine ⟨κ, hκ, fun Λ hΛ => ?_⟩
  obtain ⟨g, hg, hgw, hgΛ⟩ := hrep Λ fun f v hv => hΛ f v (by rwa [hB₁coe] at hv)
  obtain ⟨Cg, hCg⟩ := hg
  set ψ := weightExponent b a with hψ
  have hψneg : ∀ t, φ (-t) = -ψ t := fun t => by
    simp only [φ, hψ, weightExponent_apply_neg, ← weightExponent_neg]
  have hdψ : ∀ t, HasDerivAt ψ (d (-t)) t := fun t => by
    refine ((((((contDiff_weightExponent a b).differentiable (by simp)) (-t)).hasDerivAt.comp t
      (hasDerivAt_neg t)).neg).congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
    · have h := hψneg s
      simp only [Pi.neg_apply, Function.comp_apply]
      linarith
    · simp [d, φ]
  set x : ℝ → H := fun t => Real.exp (-ψ t) • g (-t) with hx
  have hxw : IsWeak i A
      (B.compContinuous ⟨fun t => -t, continuous_neg⟩) 0 x := by
    refine IsWeak.of_expSmul hdψ ?_
    have h0 : (fun t => Real.exp (ψ t) • (0 : ℝ → H) t) = 0 :=
      funext fun t => smul_zero _
    have h1 : (fun t => Real.exp (ψ t) • x t) = reverseTime H g := funext fun t => by
      simp [hx, smul_smul, ← Real.exp_add]
    rw [h0, h1]
    simpa [hB₁coe] using hgw
  have hxc : Continuous x :=
    ((contDiff_weightExponent b a).continuous.neg.rexp).smul (g.continuous.comp continuous_neg)
  have hCg0 : 0 ≤ Cg := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hCg 0)) (Real.exp_pos _)
  have hxmem : x ∈ weightedBounded (weightExponent (b - κ) (a + κ)) := by
    refine mem_weightedBounded_weightExponent_iff.2 ⟨hxc, ⟨Cg * Real.exp |b|, fun t ht => ?_⟩,
      Cg * Real.exp |a|, fun t ht => ?_⟩
    all_goals
      rw [hx, norm_smul, Real.norm_eq_abs, Real.abs_exp]
      refine (mul_le_mul_of_nonneg_left (hCg (-t)) (Real.exp_pos _).le).trans ?_
      rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCg0
    · have := abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := b) (b := a) ht)
      rw [abs_neg, abs_of_nonpos ht, hψ]
      nlinarith
    · have := abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := b) (b := a) ht)
      rw [abs_neg, abs_of_nonneg ht, hψ]
      nlinarith
  refine ⟨x, hxmem, hxw, fun f => ?_⟩
  rw [hgΛ f]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [hx, smul_smul, ← Real.exp_add, neg_neg]
  rw [show φ t = -ψ (-t) by rw [← hψneg, neg_neg]]
  simp

/-- **The weighted right hand sides.**  A weighted path orthogonal to the solutions of the adjoint
equation which grow more slowly than the weight has a weighted solution. -/
theorem exists_weightedSolution_of_orthogonal :
    ∃ κ > 0, ∀ f ∈ weightedBounded (H := H) (weightExponent a b),
      (∀ x ∈ weightedBounded (H := H) (weightExponent (b - κ) (a + κ)),
        IsWeak i A (B.compContinuous ⟨fun t => -t, continuous_neg⟩) 0 x →
        ∫ t, ⟪f t, x (-t)⟫ = 0) →
      ∃ v ∈ weightedBounded (H := H) (weightExponent a b), IsWeak i A B f v := by
  obtain ⟨κ, hκ, hrep⟩ := exists_weightedAdjoint_of_annihilates hsymm hB hBp hBm hie hAe hne hfin
    hie' hAe' hne' hfin' hκ₀ hlimp hlimm
  refine ⟨κ, hκ, fun f ⟨hfc, Cf, hCf⟩ horth => ?_⟩
  set φ := weightExponent a b
  have hφc : Continuous φ := (contDiff_weightExponent a b).continuous
  let F : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => Real.exp (φ t) • f t) (hφc.rexp.smul hfc) Cf hCf
  let R₀ : Submodule ℝ (ℝ →ᵇ H) :=
    { carrier := {y | ∃ v : ℝ →ᵇ H, IsWeak i A
        (fun t => B t - deriv φ t • ContinuousLinearMap.id ℝ H) y v}
      zero_mem' := ⟨0, fun ξ t => by simpa using hasDerivAt_const t (0 : ℝ)⟩
      add_mem' := fun ⟨v, hv⟩ ⟨v', hv'⟩ => ⟨v + v', hv.add hv'⟩
      smul_mem' := fun c y ⟨v, hv⟩ => ⟨c • v, hv.smul c⟩ }
  have hF : F ∈ R₀ := by
    by_contra hF
    obtain ⟨Λ, hΛF, hΛ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := R₀) hF inferInstance
    obtain ⟨x, hx, hxw, hpair⟩ := hrep Λ fun y v hv =>
      LinearMap.mem_ker.1 (LinearMap.le_ker_iff_map.2 hΛ ⟨v, hv⟩)
    refine hΛF ((hpair F).trans (Eq.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
      (horth x hx hxw)))
    simp [F, φ, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← Real.exp_add]
  obtain ⟨v, hv⟩ := hF
  have hφ : ∀ t, HasDerivAt φ (deriv φ t) t := fun t =>
    ((contDiff_weightExponent a b).differentiable (by simp) t).hasDerivAt
  refine ⟨fun t => Real.exp (-φ t) • v t, ⟨hφc.neg.rexp.smul v.continuous, ‖v‖, fun t => ?_⟩, ?_⟩
  · simpa [smul_smul, ← Real.exp_add] using v.norm_coe_le_norm t
  · refine IsWeak.of_expSmul hφ ?_
    have h1 : (fun t => Real.exp (φ t) • Real.exp (-φ t) • v t) = v := funext fun t => by
      simp [smul_smul, ← Real.exp_add]
    rwa [h1]

end Abstract

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The derivatives in time of a reversed path. -/
theorem iterate_timeDeriv_neg (u : PairPath M) (j : ℕ) :
    timeDeriv^[j] (fun t => u (-t)) = (-1 : ℝ) ^ j • fun t => timeDeriv^[j] u (-t) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, timeDeriv_smul, pow_succ, mul_smul,
      Function.iterate_succ_apply']
    congr 1
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · show deriv (fun s => (timeDeriv^[j] u (-s)).1 x) t = _
      rw [deriv_comp_neg (fun s => (timeDeriv^[j] u s).1 x) t]
      simp [timeDeriv]
    · show deriv (fun s => (timeDeriv^[j] u (-s)).2 a x) t = _
      rw [deriv_comp_neg (fun s => (timeDeriv^[j] u s).2 a x) t]
      simp [timeDeriv]

/-- Reversal of time keeps bounded paths of pairs. -/
theorem IsBddPairPath.reverse {u : PairPath M} (h : IsBddPairPath e u) :
    IsBddPairPath e fun t => u (-t) := by
  have hneg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × M => (-p.1, p.2) :=
    (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine ⟨h.smooth_fst.comp hneg, fun a => (h.smooth_snd a).comp hneg,
    fun t x => h.re_eq_zero (-t) x, fun j w => ?_⟩
  obtain ⟨C, hC⟩ := h.exists_bound j w
  refine ⟨C, fun t x => ?_⟩
  have hsm : ∀ i, IsSmoothPairPath (InstantonFloer.Closed.timeDeriv^[i] u) := fun i => by
    induction i with
    | zero => exact ⟨h.smooth_fst, h.smooth_snd⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨contMDiff_timeDeriv ih.1, fun a =>
        contMDiff_timeDeriv (F := fun t x => (InstantonFloer.Closed.timeDeriv^[i] u t).2 a x)
          (ih.2 a)⟩
  rw [iterate_timeDeriv_neg]
  simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd]
  refine ⟨?_, fun a => ?_⟩
  · rw [iteratedDeriv_smul e w _ (contMDiff_slice (hsm j).1 (-t))]
    simpa [norm_smul] using (hC (-t) x).1
  · rw [iteratedDeriv_smul e w _ (contMDiff_slice ((hsm j).2 a) (-t))]
    simpa [norm_smul] using (hC (-t) x).2 a

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] {A : Form M}
  {hA : IsConnection A} {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}

/-- The path of order zero in reversed time. -/
theorem IsZeroOrderPath.reverse (hK : IsZeroOrderPath hA K B) :
    IsZeroOrderPath hA (fun t => K (-t)) (B.compContinuous ⟨fun t => -t, continuous_neg⟩) := by
  obtain ⟨Bs, hBs, hB⟩ := hK.exists_lifts
  exact ⟨fun t u => hK.apply_coe (-t) u, fun n t => Bs n (-t),
    fun n hn j => (hBs n hn j).comp_neg, fun n hn t x => hB n hn (-t) x⟩

namespace IsZeroOrderPath

variable [ConnectedSpace M] {D : PairPath M → PairPath M}
  {ι ι' : Type*} {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
  {bp : HilbertBasis ι ℝ (Completion (PairFields e))} {ep : ι → PairFields e} {lam : ι → ℝ}
  {bm : HilbertBasis ι' ℝ (Completion (PairFields e))} {em : ι' → PairFields e} {lam' : ι' → ℝ}
  {a b C κ₀ : ℝ} (hK : IsZeroOrderPath hA K B)
  (hKsymm : ∀ t u v, ⟪K t u, v⟫ = ⟪u, K t v⟫)
  (hBp : ∀ x y, ⟪Bp x, y⟫ = ⟪x, Bp y⟫) (hBm : ∀ x y, ⟪Bm x, y⟫ = ⟪x, Bm y⟫)
  (hie : ∀ k, toCompletion (ep k) = bp k)
  (hAe : ∀ k, (-(toCompletion ∘ₗ extendedHessianEnd hA)) (ep k) + Bp (bp k) = lam k • bp k)
  (hne : ∀ k, lam k ≠ b) (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|)
  (hie' : ∀ k, toCompletion (em k) = bm k)
  (hAe' : ∀ k, (-(toCompletion ∘ₗ extendedHessianEnd hA)) (em k) + Bm (bm k) = lam' k • bm k)
  (hne' : ∀ k, lam' k ≠ a) (hfin' : ∀ N, ∃ F : Finset ι', ∀ k ∉ F, N ≤ |lam' k|)
  (hκ₀ : 0 < κ₀) (hlimp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ₀ * |t|))
  (hlimm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (-κ₀ * |t|))

include hK hKsymm hBp hBm hie hAe hne hfin hie' hAe' hne' hfin' hκ₀ hlimp hlimm

omit hKsymm hBp hBm hie hAe hne hfin hie' hAe' hne' hfin' hκ₀ hlimp hlimm in
/-- A weighted weak solution of the reversed equation is the reversal of a smooth solution of the
adjoint equation. -/
theorem exists_adjointPath {p q : ℝ} {x : ℝ → Completion (PairFields e)}
    (hx : x ∈ weightedBounded (weightExponent p q))
    (hxw : IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA))
      (B.compContinuous ⟨fun t => -t, continuous_neg⟩) 0 x) :
    ∃ w : smoothPaths M,
      IsBddPairPath e (fun t => Real.exp (weightExponent (-q) (-p) t) • (w : PairPath M) t) ∧
      (∀ t, timeDeriv (w : PairPath M) t =
        toPair (K t (smoothField e w t) - extendedHessianEnd hA (smoothField e w t))) ∧
      ∀ t, (smoothField e w t : Completion (PairFields e)) = x (-t) := by
  classical
  set D' : PairPath M → PairPath M := fun u t => if h : u ∈ smoothPaths M then
    timeDeriv u t + toPair (K (-t) (smoothField e ⟨u, h⟩ t) -
      extendedHessianEnd hA (smoothField e ⟨u, h⟩ t)) else 0
  have hD' : ∀ (u : smoothPaths M) t, D' u t = timeDeriv (u : PairPath M) t +
      toPair (K (-t) (smoothField e u t) - extendedHessianEnd hA (smoothField e u t)) :=
    fun u t => dif_pos u.2
  have h0bdd : IsBddPairPath e fun t => Real.exp (weightExponent p q t) •
      ((0 : smoothPaths M) : PairPath M) t :=
    (isBddPairPath_exp_smul_iff _ _).2 ⟨(0 : smoothPaths M).2.1, (0 : smoothPaths M).2.2,
      isBoundedBy_zero⟩
  obtain ⟨u, hu, hDu, hux⟩ := hK.reverse.exists_weightedSolution hA hD'
    (f := 0) h0bdd hx (by
      convert hxw using 1
      funext t
      simp only [map_zero, Pi.zero_apply, Completion.coe_zero])
  have hw : IsBddPairPath e fun t => Real.exp (weightExponent (-q) (-p) t) •
      (u : PairPath M) (-t) := by
    convert hu.reverse using 3 with t
    rw [weightExponent_apply_neg]
  set w : smoothPaths M := ⟨fun t => (u : PairPath M) (-t), mem_smoothPaths_of_exp_smul hw⟩
  have hfield : ∀ t, smoothField e w t = smoothField e u (-t) := fun t =>
    toPair_injective (by simp [w])
  refine ⟨w, hw, fun t => ?_, fun t => by rw [hfield, hux]⟩
  have h1 := congrFun (iterate_timeDeriv_neg (u : PairPath M) 1) t
  simp only [Function.iterate_one, pow_one, Pi.smul_apply, neg_one_smul] at h1
  have h2 := congrFun hDu (-t)
  rw [hD', neg_neg] at h2
  rw [h1, hfield, neg_eq_iff_add_eq_zero]
  exact h2

omit [ConnectedSpace M] hBp hBm hie hAe hne hfin hie' hAe' hne' hfin' hκ₀ hlimp hlimm in
/-- The term of order zero is symmetric in the completion. -/
theorem inner_symm (t : ℝ) (x y : Completion (PairFields e)) : ⟪B t x, y⟫ = ⟪x, B t y⟫ := by
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u v => rw [hK.apply_coe, hK.apply_coe, Completion.inner_coe, Completion.inner_coe, hKsymm]

/-- **The cokernel on weighted paths.**  A functional on bounded paths which kills all right hand
sides of the weighted equation is the weighted pairing with a smooth solution of the adjoint
equation which grows more slowly than the weight. -/
theorem exists_adjointPath_of_annihilates :
    ∃ κ > 0, ∀ Λ : (ℝ →ᵇ Completion (PairFields e)) →ₗ[ℝ] ℝ,
      (∀ f v : ℝ →ᵇ Completion (PairFields e),
        IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA))
          (fun t => B t - deriv (weightExponent a b) t • ContinuousLinearMap.id ℝ _) f v →
        Λ f = 0) →
      ∃ w : smoothPaths M,
        IsBddPairPath e (fun t => Real.exp (weightExponent (-a - κ) (-b + κ) t) •
          (w : PairPath M) t) ∧
        (∀ t, timeDeriv (w : PairPath M) t =
          toPair (K t (smoothField e w t) - extendedHessianEnd hA (smoothField e w t))) ∧
        ∀ f : ℝ →ᵇ Completion (PairFields e), Λ f = ∫ t, ⟪f t,
          Real.exp (-weightExponent a b t) • (smoothField e w t : Completion (PairFields e))⟫ := by
  obtain ⟨κ, hκ, hrep⟩ := exists_weightedAdjoint_of_annihilates
    (fun p q => by simp [Completion.inner_coe, isSymmetric_extendedHessianEnd hA p q])
    (hK.inner_symm hKsymm) hBp hBm hie hAe hne hfin hie' hAe' hne' hfin' hκ₀ hlimp hlimm
  refine ⟨κ, hκ, fun Λ hΛ => ?_⟩
  obtain ⟨x, hx, hxw, hΛx⟩ := hrep Λ hΛ
  obtain ⟨w, hw, heq, hwx⟩ := hK.exists_adjointPath hx hxw
  refine ⟨w, ?_, heq, fun f => by simp only [hwx, hΛx f]⟩
  rwa [neg_add', neg_sub, sub_eq_neg_add κ b] at hw

variable (hD : ∀ (u : smoothPaths M) t, D u t = timeDeriv (u : PairPath M) t +
  toPair (K t (smoothField e u t) - extendedHessianEnd hA (smoothField e u t)))

include hD

/-- **The values on weighted paths.**  A weighted smooth path orthogonal to the smooth solutions
of the adjoint equation which grow more slowly than the weight is a value of the operator on a
weighted smooth path. -/
theorem exists_solution_of_orthogonal :
    ∃ κ > 0, ∀ f : smoothPaths M,
      IsBddPairPath e (fun t => Real.exp (weightExponent a b t) • (f : PairPath M) t) →
      (∀ w : smoothPaths M,
        IsBddPairPath e (fun t => Real.exp (weightExponent (-a - κ) (-b + κ) t) •
          (w : PairPath M) t) →
        (∀ t, timeDeriv (w : PairPath M) t =
          toPair (K t (smoothField e w t) - extendedHessianEnd hA (smoothField e w t))) →
        ∫ t, ⟪smoothField e f t, smoothField e w t⟫ = 0) →
      ∃ u : smoothPaths M,
        IsBddPairPath e (fun t => Real.exp (weightExponent a b t) • (u : PairPath M) t) ∧
          D u = f := by
  obtain ⟨κ, hκ, hsol⟩ := exists_weightedSolution_of_orthogonal
    (fun p q => by simp [Completion.inner_coe, isSymmetric_extendedHessianEnd hA p q])
    (hK.inner_symm hKsymm) hBp hBm hie hAe hne hfin hie' hAe' hne' hfin' hκ₀ hlimp hlimm
  refine ⟨κ, hκ, fun f hf horth => ?_⟩
  obtain ⟨v, hv, hvw⟩ := hsol _ (coe_smoothField_mem_weightedBounded hA hf) fun x hx hxw => by
    obtain ⟨w, hw, heq, hwx⟩ := hK.exists_adjointPath hx hxw
    rw [neg_add', neg_sub, sub_eq_neg_add κ b] at hw
    simpa [← hwx, Completion.inner_coe] using horth w hw heq
  obtain ⟨u, hu, hDu, -⟩ := hK.exists_weightedSolution hA hD hf hv hvw
  exact ⟨u, hu, hDu⟩

end IsZeroOrderPath

end FarTopology.InstantonClosed.Cylinder
