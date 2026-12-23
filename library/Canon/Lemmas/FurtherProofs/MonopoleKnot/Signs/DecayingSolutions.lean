/-
Slow solutions of the operators which orient trajectories of monopoles.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.EndGap

/-!
# Slow solutions decay

Let the operators along a path in the blow-up converge at both ends to operators without an
imaginary eigenvalue.  A solution which grows less than every exponential at both ends decays
exponentially at both ends, in every order.

## Main results

* `FurtherProofs.MonopoleKnot.exists_mem_weightedPaths_of_forall_mem_slowPaths`: the decay.
* `FurtherProofs.MonopoleKnot.exists_norm_apply_le`: the values at the points.
-/

open Asymptotics Filter Manifold MeasureTheory Module Set UniformSpace MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot
open SeibergWitten (direction)
open SpectralFlow (RegularOperator SolvableOperator)
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

/-- **Late**, slow solutions decay if the limit of the operators has no imaginary eigenvalue. -/
private theorem exists_norm_le_exp_atTop {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] {T Q' : End ℝ S} (hT : RegularOperator T)
    {B₀ : Completion S →L[ℝ] Completion S}
    (hB₀ : ∀ (x : Completion S) (v : S), ⟪B₀ x, (v : Completion S)⟫ = ⟪x, (Q' v : Completion S)⟫)
    (hgap : ∀ τ x y, IsWeakEigenvector (-T + Q') 0 τ x y → x = 0 ∧ y = 0)
    {B : ℝ → Completion S →L[ℝ] Completion S} {x : ℝ → Completion S}
    (hw : IsWeak toCompletion (-(toCompletion ∘ₗ T)) B 0 x) (hB : Continuous B)
    (hx : Continuous x) (hl : Tendsto B atTop (𝓝 B₀))
    (h : ∀ η > 0, ∃ C, ∀ t ≥ 0, ‖x t‖ ≤ C * Real.exp (η * t)) :
    ∃ r > 0, ∃ C, ∀ t ≥ 0, ‖x t‖ ≤ C * Real.exp (-r * t) := by
  obtain ⟨γ, hγ, h1⟩ := hT.exists_isBigO_atTop hB₀ hgap
  obtain ⟨C, hC⟩ := h γ hγ
  have h3 : x =O[atTop] fun t => Real.exp (γ * t) :=
    .of_bound C ((eventually_ge_atTop 0).mono fun t ht => by simpa using hC t ht)
  obtain ⟨c, hc⟩ := (h1 hw hB continuous_const hx hl h3 γ le_rfl (isBigO_zero _ _) (γ / 2)
    (half_lt_self hγ)).bound
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := 0) (b := N)).exists_bound_of_continuousOn
    (by fun_prop : Continuous fun t => Real.exp (γ / 2 * t) • x t).continuousOn
  refine ⟨γ / 2, half_pos hγ, max c D, fun t ht => ?_⟩
  rcases le_total N t with h5 | h5
  · have h6 := hN t h5
    rw [Real.norm_eq_abs, Real.abs_exp] at h6
    exact h6.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have h6 := (hD t ⟨ht, h5⟩).trans (le_max_right c D)
    rwa [norm_smul, Real.norm_eq_abs, Real.abs_exp, ← neg_neg (γ / 2 * t), Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos _), mul_comm, ← neg_mul] at h6

/-- **Early**, slow solutions decay if the limit of the operators has no imaginary eigenvalue. -/
private theorem exists_norm_le_exp_atBot {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] {T Q' : End ℝ S} (hT : RegularOperator T)
    {B₀ : Completion S →L[ℝ] Completion S}
    (hB₀ : ∀ (x : Completion S) (v : S), ⟪B₀ x, (v : Completion S)⟫ = ⟪x, (Q' v : Completion S)⟫)
    (hgap : ∀ τ x y, IsWeakEigenvector (-T + Q') 0 τ x y → x = 0 ∧ y = 0)
    {B : ℝ → Completion S →L[ℝ] Completion S} {x : ℝ → Completion S}
    (hw : IsWeak toCompletion (-(toCompletion ∘ₗ T)) B 0 x) (hB : Continuous B)
    (hx : Continuous x) (hl : Tendsto B atBot (𝓝 B₀))
    (h : ∀ η > 0, ∃ C, ∀ t ≤ 0, ‖x t‖ ≤ C * Real.exp (-η * t)) :
    ∃ r > 0, ∃ C, ∀ t ≤ 0, ‖x t‖ ≤ C * Real.exp (r * t) := by
  have h2 : IsWeak toCompletion (-(toCompletion ∘ₗ (-T))) (fun t => -B (-t)) 0 fun t => x (-t) :=
    fun φ t => by
      refine ((hw φ (-t)).comp t (hasDerivAt_neg t)).congr_deriv ?_
      simp only [LinearMap.neg_apply, LinearMap.comp_neg, _root_.neg_apply, inner_neg_left,
        inner_neg_right, Pi.zero_apply, inner_zero_left]
      ring
  obtain ⟨r, hr, C, hC⟩ := exists_norm_le_exp_atTop hT.neg (B₀ := -B₀) (Q' := -Q')
    (fun x v => by simp [hB₀, Completion.coe_neg]) (fun τ x y hxy => hgap (-τ) x y fun v => by
      have h2 := hxy v
      simp only [LinearMap.add_apply, LinearMap.neg_apply, Completion.coe_add, Completion.coe_neg,
        inner_add_right, inner_neg_right] at h2 ⊢
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩) h2 (by fun_prop) (by fun_prop)
    (hl.comp tendsto_neg_atTop_atBot).neg fun η hη => (h η hη).imp fun C hC t ht => by
      simpa using hC (-t) (neg_nonpos.2 ht)
  exact ⟨r, hr, C, fun t ht => by simpa using hC (-t) (neg_nonneg.2 ht)⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- The values of sections which decay exponentially in every order. -/
theorem exists_norm_apply_le [ConnectedSpace Y]
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
    {hT : SolvableOperator (freeOperator hn)} {r : ℝ} (hr : 0 < r)
    {p : ℝ → FrameFields he SpinorPair} (hp : p ∈ InstantonKnot.weightedPaths hT (-r) r) :
    ∃ C : ℝ, ∀ t y, ‖p t y‖ ≤ C * Real.exp (-r * |t|) := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  obtain ⟨A, hA, hA'⟩ := FarTopology.InstantonClosed.exists_norm_le_jetNorm (V := SpinorPair)
    e.isFrame finrank_euclideanSpace_fin
  obtain ⟨D, hD⟩ := (isJetScale_freeOperator hu hu0 hn hT).exists_jetNorm_le 2
  obtain ⟨C, hC, h⟩ := exists_norm_embed_le_exp hr hp 2
  refine ⟨A * (|D| * C), fun t y => (hA' _ (p t).contMDiff y).trans ?_⟩
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hD _).trans (mul_le_mul (le_abs_self D) (h t) (norm_nonneg _)
    (abs_nonneg D))) hA

/-- **Slow solutions decay exponentially in every order** if the operators have a gap at both
ends. -/
theorem exists_mem_weightedPaths_of_forall_mem_slowPaths
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
    {hT : SolvableOperator (freeOperator hn)} {γ : ℝ → BlownUp Y}
    {B₀ : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
    {K : ℝ → End ℝ (FrameFields he SpinorPair)}
    {B : ℝ →ᵇ Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
    {K₀' : End ℝ (FrameFields he SpinorPair)} (hB : InstantonKnot.IsGappedTerm hT 0 B₀ K B)
    (hK : ∀ t (v : FrameFields he SpinorPair), extendedSection (deformedHessian he u q 0 (γ t)
      (extendedSection.symm ⇑v)) = ⇑(K t v - freeOperator hn v))
    (hK₀' : ∀ v : FrameFields he SpinorPair, ContinuousLinearMap.adjoint B₀ v = K₀' v)
    (hgap : ∀ τ x y, IsWeakEigenvector (-freeOperator hn + K₀') 0 τ x y → x = 0 ∧ y = 0)
    {w : ExtendedPath Y} (hw : ∀ δ < 0, w ∈ slowPaths Y δ)
    (h0 : pathOperator he u q γ (fun _ => 0) w = 0) :
    ∃ r > 0, ∃ p ∈ InstantonKnot.weightedPaths hT (-r) r,
      ∀ t, extendedSection.symm ⇑(p t) = w t := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have hJ := isJetScale_freeOperator hu hu0 hn hT
  have hcore := hasSmoothCore_freeOperator hu hu0 hn hT
  let v : slowPaths Y (-1) := ⟨w, hw (-1) neg_one_lt_zero⟩
  set p := slowSections e.isFrame (-1) v
  have hv := (pathOperator_eq_iff hu hu0 hK v 0).1 h0
  rw [map_zero] at hv
  have hp {δ : ℝ} (hδ : δ < 0) := (mem_range_slowSections_iff e.isFrame (p := p) δ).1
    ⟨⟨w, hw δ hδ⟩, rfl⟩
  have hx : Continuous fun t => (p t : Completion (FrameFields e.isFrame SpinorPair)) := by
    simpa only [hT.embed_zero] using hJ.continuous_embed (hp neg_one_lt_zero).1 0
  have hle {t a b C : ℝ} (hab : a ≤ b) (h : ∀ y, ‖p t y‖ ≤ C * Real.exp a) :
      ‖(p t : Completion (FrameFields e.isFrame SpinorPair))‖ ≤
        √((frameVolume e.toFun).real univ) * |C| * Real.exp b := by
    rw [Completion.norm_coe, mul_assoc]
    exact norm_le_of_forall_norm_le (by positivity) fun y => (h y).trans
      (mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 hab) (Real.exp_pos a).le (abs_nonneg C))
  have hw1 := hB.isOrderZero.isWeak hv
  simp only [Pi.zero_apply, Completion.coe_zero] at hw1
  obtain ⟨r₀, hr₀, C₀, hC₀⟩ := exists_norm_le_exp_atBot hT.toRegularOperator (B₀ := B₀)
    (Q' := K₀') (fun x v => by rw [← hK₀', ContinuousLinearMap.adjoint_inner_right]) hgap hw1
    B.continuous hx hB.tendsto_atBot fun η hη => ((hp neg_one_lt_zero).2.2 η hη).imp' _
      fun C hC t ht => hle le_rfl (hC t ht)
  obtain ⟨B₁, Q, Q', hB₁, -, hQ', hgap'⟩ := hB.exists_tendsto_atTop
  obtain ⟨r₁, hr₁, C₁, hC₁⟩ := exists_norm_le_exp_atTop hT.toRegularOperator (B₀ := B₁)
    (Q' := Q') (fun x v => by rw [← hQ', ContinuousLinearMap.adjoint_inner_right]) hgap' hw1
    B.continuous hx hB₁ fun η hη => by
      obtain ⟨r, hr, C, hC⟩ := (hp (neg_lt_zero.2 hη)).2.1
      exact ⟨_, fun t ht => hle (by nlinarith) (hC t ht)⟩
  have hmono {a b C x : ℝ} (hab : a ≤ b) (h : x ≤ C * Real.exp a) : x ≤ |C| * Real.exp b :=
    h.trans (mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 hab) (Real.exp_pos a).le (abs_nonneg C))
  obtain ⟨p', hp', -, hpv⟩ := hB.isOrderZero.exists_mem_weightedPaths hcore (f := 0)
    (zero_mem (InstantonKnot.weightedPaths hT (-min r₀ r₁) (min r₀ r₁)))
    (mem_weightedBounded_weightExponent_iff.2 ⟨hx,
      ⟨|C₀|, fun t ht => hmono (by nlinarith [min_le_left r₀ r₁]) (hC₀ t ht)⟩,
      ⟨|C₁|, fun t ht => hmono (by nlinarith [min_le_right r₀ r₁]) (hC₁ t ht)⟩⟩) hw1
  obtain rfl : p' = p := funext fun t => Completion.coe_injective _ (hpv t)
  exact ⟨_, lt_min hr₀ hr₁, _, hp', fun t => extendedSection.symm_apply_apply _⟩

end FurtherProofs.MonopoleKnot
