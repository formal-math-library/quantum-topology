/-
Equations over the cylinder near one with constant coefficients.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ConvergingFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FasterPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Onto

/-!
# Equations near one with constant coefficients

Let `T - Q` be symmetric and bounded from below by `μ`, and let the converging terms `K t` differ
from `Q` by less than `μ / 2`.  Then the equation `v' = f + T v - K t v` has exactly one slow
solution `v` for each slow path `f`.

## Main results

* `FurtherTheory.existsUnique_isWeak`: bounded solutions in a Hilbert space.
* `FurtherTheory.eq_of_solvesPath`: slow solutions are unique, even if the terms do not converge.
* `FurtherTheory.existsUnique_solvesPath`: slow solutions.
-/

open Set Module Filter Topology UniformSpace Manifold
open FarTopology.InstantonClosed
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs FurtherProofs.MonopoleKnot FurtherProofs.InstantonKnot
open SeibergWitten (direction)
open SpectralFlow (SolvableOperator)
open scoped RealInnerProductSpace BoundedContinuousFunction ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherTheory

section Completion

variable {ι S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ}
  {i A : S →ₗ[ℝ] H} {e : ι → S}

omit [CompleteSpace H] in
/-- The equation with a term on the right hand side. -/
theorem isWeak_iff_sub {B : ℝ → H →L[ℝ] H} {f v : ℝ → H} :
    IsWeak i A B f v ↔ IsWeak i A (fun _ => 0) (fun t => f t - B t (v t)) v := by
  refine forall₂_congr fun φ t => ?_
  simp only [inner_sub_left, zero_apply, inner_zero_left, sub_zero]
  constructor <;> refine fun h => h.congr_deriv ?_ <;> ring

/-- **A small term** keeps the unique bounded solutions of an equation with constant
coefficients. -/
theorem existsUnique_isWeak (hie : ∀ k, i (e k) = b k) (hAe : ∀ k, A (e k) = lam k • b k)
    (hsymm : ∀ φ ψ, ⟪A φ, i ψ⟫ = ⟪i φ, A ψ⟫) {μ : ℝ} (hμ : 0 < μ) (hlam : ∀ k, μ ≤ |lam k|)
    (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) {B : ℝ →ᵇ (H →L[ℝ] H)}
    {c : ℝ} (hc : 0 ≤ c) (hB : ∀ t, ‖B t‖ ≤ c) (hcμ : 2 * c < μ) (f : ℝ →ᵇ H) :
    ∃! v : ℝ →ᵇ H, IsWeak i A B f v := by
  set G := diagGreen (b := b) hμ hlam hfin with hG
  have hGn : ‖G‖ ≤ 2 / μ := LinearMap.mkContinuous_norm_le _ (by positivity) _
  have h1 : ‖G ∘L mulOp (-B)‖ < 1 := by
    have h2 : ‖mulOp (-B)‖ ≤ c := norm_mulOp_le_of_forall hc fun t =>
      (norm_neg (B t)).trans_le (hB t)
    refine (G.opNorm_comp_le _).trans_lt ((mul_le_mul hGn h2 (norm_nonneg (mulOp (-B)))
      (by positivity)).trans_lt ?_)
    rwa [div_mul_eq_mul_div, div_lt_one hμ]
  have h2 (v : ℝ →ᵇ H) : IsWeak i A B f v ↔ v + G (mulOp B v) = G f := by
    rw [isWeak_iff_sub, ← eq_sub_iff_add_eq, ← map_sub]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (h.isSolution hie hAe).ext hμ hlam (isSolution_diagGreen hμ hlam hfin (f - mulOp B v))
    · have h3 := isSolution_diagGreen (b := b) hμ hlam hfin (f - mulOp B v)
      rw [← hG, ← h] at h3
      exact h3.isWeak hie hAe hsymm
  simp only [h2]
  set U := Units.oneSub (G ∘L mulOp (-B)) h1 with hU
  have hUv (v : ℝ →ᵇ H) : v + G (mulOp B v) = (U : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) v := by
    have h3 : mulOp (-B) v = -mulOp B v := rfl
    simp [hU, h3]
  simp only [hUv]
  refine ⟨(↑U⁻¹ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) (G f), ?_, fun v hv => ?_⟩
  · show ((U : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) * ↑U⁻¹) (G f) = G f
    rw [Units.mul_inv]
    rfl
  · show v = (↑U⁻¹ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) (G f)
    rw [← hv]
    show v = ((↑U⁻¹ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) * U) v
    rw [Units.inv_mul]
    rfl

end Completion

section Scale

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T}

/-- Solutions are weak solutions in the completion. -/
private theorem isWeak_of_solvesPath (hT : SolvableOperator T) {K : ℝ → End ℝ S}
    {B : ℝ → Completion S →L[ℝ] Completion S}
    (hB : ∀ t (v : S), B t (v : Completion S) = (K t v : Completion S)) {f v : ℝ → S}
    (h : SolvesPath T K f v) : IsWeak toCompletion (-(toCompletion ∘ₗ T)) B
      (fun t => (f t : Completion S)) fun t => (v t : Completion S) := fun φ t => by
  refine ((h t).inner ℝ (hasDerivAt_const t (φ : Completion S))).congr_deriv ?_
  simp only [inner_zero_right, zero_add, LinearMap.neg_apply, LinearMap.comp_apply,
    toCompletion_apply, inner_neg_right, hB, Completion.inner_coe, inner_sub_left, inner_add_left,
    hT.isSymmetric (v t) φ]
  ring

/-- The bounded solutions after a small exponential weight. -/
private theorem existsUnique_isWeak_sub_smul (hcore : HasSmoothCore hT) {Q : End ℝ S}
    (hQ : IsBoundedTerm hT Q) (hs : Q.IsSymmetric) {μ c θ : ℝ} (hc : 0 ≤ c) (hθ : 0 ≤ θ)
    (hcμ : 2 * (c + θ) < μ) (hQμ : ∀ v, μ * ‖v‖ ≤ ‖T v - Q v‖) {K : ℝ → End ℝ S}
    {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)}
    (hB : ∀ t (v : S), B t (v : Completion S) = (K t v : Completion S))
    (hKQ : ∀ t v, ‖K t v - Q v‖ ≤ c * ‖v‖) (g : ℝ →ᵇ Completion S) :
    ∃! w : ℝ →ᵇ Completion S, IsWeak toCompletion (-(toCompletion ∘ₗ T))
      (fun t => B t - θ • ContinuousLinearMap.id ℝ (Completion S)) g w := by
  have hμ : 0 < μ := by linarith
  obtain ⟨ι, b, e, lam, hb, heig, -, hfin⟩ := exists_endBasis hcore hQ hs
    ((injective_iff_map_eq_zero (T - Q)).2 fun v hv => by
      have h1 := hQμ v
      rw [← LinearMap.sub_apply, hv, norm_zero] at h1
      exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 hμ))
  have hlam (k : ι) : μ ≤ |lam k| := by
    have h1 := congrArg norm (heig k)
    have h2 : ‖e k‖ = 1 := by
      rw [← Completion.norm_coe, ← toCompletion_apply, hb, b.orthonormal.norm_eq_one]
    rw [← hb, LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, toCompletion_apply,
      IsBoundedTerm.extension_coe, neg_add_eq_sub, ← Completion.coe_sub, Completion.norm_coe,
      norm_smul, Completion.norm_coe, norm_sub_rev, h2, mul_one] at h1
    simpa [h1, h2] using hQμ (e k)
  have hQs := hQ.inner_extension hs
  refine (existsUnique_congr fun w => isWeak_absorb hQs).2 ?_
  set C : ℝ →ᵇ (Completion S →L[ℝ] Completion S) :=
    B - .const ℝ (θ • ContinuousLinearMap.id ℝ (Completion S)) - .const ℝ hQ.extension
  have hC (t : ℝ) : ‖C t‖ ≤ c + θ := by
    have h1 : ‖B t - hQ.extension‖ ≤ c := by
      refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
      induction x using Completion.induction_on with
      | hp => exact isClosed_le (by fun_prop) (by fun_prop)
      | ih v =>
        rw [sub_apply, hB, IsBoundedTerm.extension_coe, ← Completion.coe_sub,
          Completion.norm_coe, Completion.norm_coe]
        exact hKQ t v
    have h2 : ‖θ • ContinuousLinearMap.id ℝ (Completion S)‖ ≤ θ := by
      rw [norm_smul, Real.norm_of_nonneg hθ]
      exact mul_le_of_le_one_right hθ ContinuousLinearMap.norm_id_le
    show ‖B t - θ • ContinuousLinearMap.id ℝ (Completion S) - hQ.extension‖ ≤ c + θ
    rw [sub_right_comm]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  exact existsUnique_isWeak (e := e) (B := C) hb
    (fun k => by rw [← heig, ← hb]; rfl) (fun φ ψ => by
      simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply,
        ContinuousLinearMap.coe_coe, inner_add_left, inner_add_right, inner_neg_left,
        inner_neg_right, Completion.inner_coe, hT.isSymmetric φ ψ, hQs])
    hμ hlam hfin (add_nonneg hc hθ) hC hcμ g

end Scale

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  [T2Space Y] [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  {hT : SolvableOperator (freeOperator (he := he) hn)}

/-- This instance makes the search short. -/
local instance normedSections : NormedAddCommGroup (FrameFields he SpinorPair) := inferInstance

/-- This instance makes the search short. -/
local instance innerSections : InnerProductSpace ℝ (FrameFields he SpinorPair) := inferInstance

include hu hu0

omit [ConnectedSpace Y] in
/-- A slow path is bounded after a small exponential weight. -/
theorem exists_exp_smul_slowSections (v : slowPaths Y 0) : ∃ r > 0, ∀ θ, 0 < θ → θ < r →
    ∃ w : ℝ →ᵇ Completion (FrameFields he SpinorPair),
      ∀ t, w t = Real.exp (θ * t) • (slowSections he 0 v t : Completion _) := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  obtain ⟨hv, ⟨r, hr, C, hC⟩, h0⟩ := (mem_range_slowSections_iff e.isFrame 0).1 ⟨v, rfl⟩
  have hn := SeibergWitten.contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  have hc : Continuous fun t => (slowSections e.isFrame 0 v t :
      Completion (FrameFields e.isFrame SpinorPair)) := by
    simpa only [hT.embed_zero] using (isJetScale_freeOperator hu hu0 hn hT).continuous_embed hv 0
  refine ⟨r, hr, fun θ hθ hθr => ?_⟩
  obtain ⟨D, hD⟩ := h0 θ hθ
  set V := √((frameVolume e.toFun).real univ)
  have key {t s C : ℝ} (h : ∀ y, ‖slowSections e.isFrame 0 v t y‖ ≤ C * Real.exp (-s * t))
      (hs : θ * t ≤ s * t) : ‖Real.exp (θ * t) • (slowSections e.isFrame 0 v t :
        Completion (FrameFields e.isFrame SpinorPair))‖ ≤ V * |C| := by
    have h1 : ‖slowSections e.isFrame 0 v t‖ ≤ V * (|C| * Real.exp (-s * t)) :=
      norm_le_of_forall_norm_le (by positivity) fun y => (h y).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    rw [norm_smul, Completion.norm_coe, Real.norm_eq_abs, Real.abs_exp]
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
    have h2 : Real.exp (θ * t) * Real.exp (-s * t) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.2 (by linarith)
    have h3 : 0 ≤ V * |C| := by positivity
    nlinarith
  refine ⟨.ofNormedAddCommGroup (fun t => Real.exp (θ * t) • (slowSections e.isFrame 0 v t :
    Completion (FrameFields e.isFrame SpinorPair))) ((by fun_prop : Continuous fun t : ℝ =>
      Real.exp (θ * t)).smul hc) (V * (|C| + |D|)) fun t => ?_, fun t => rfl⟩
  rcases le_total 0 t with ht | ht
  · exact (key (hC t ht) (mul_le_mul_of_nonneg_right hθr.le ht)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg D)) (Real.sqrt_nonneg _))
  · exact (key (hD t ht) le_rfl).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg C)) (Real.sqrt_nonneg _))

variable {Q : End ℝ (FrameFields he SpinorPair)} (hQ : IsBoundedTerm hT Q) (hs : Q.IsSymmetric)
  {μ c : ℝ} (hc : 0 ≤ c) (hcμ : 2 * c < μ) (hQμ : ∀ v, μ * ‖v‖ ≤ ‖freeOperator hn v - Q v‖)
include hQ hs hc hcμ hQμ

omit [ConnectedSpace Y] in
/-- **Slow solutions are unique**, even if the terms do not converge. -/
theorem eq_of_solvesPath {K : ℝ → End ℝ (FrameFields he SpinorPair)}
    {B : ℝ →ᵇ (Completion (FrameFields he SpinorPair) →L[ℝ]
      Completion (FrameFields he SpinorPair))}
    (hB : ∀ t (v : FrameFields he SpinorPair),
      B t (v : Completion (FrameFields he SpinorPair)) = (K t v : Completion _))
    (hKQ : ∀ t v, ‖K t v - Q v‖ ≤ c * ‖v‖) {f v v' : slowPaths Y 0}
    (hv : SolvesPath (freeOperator hn) K (slowSections he 0 f) (slowSections he 0 v))
    (hv' : SolvesPath (freeOperator hn) K (slowSections he 0 f) (slowSections he 0 v')) :
    v = v' := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have hcore := hasSmoothCore_freeOperator hu hu0 hn hT
  have hd (θ t : ℝ) : HasDerivAt (fun t => θ * t) θ t := by
    simpa using (hasDerivAt_id t).const_mul θ
  obtain ⟨r, hr, hf⟩ := exists_exp_smul_slowSections (he := e.isFrame) hu hu0 f
  obtain ⟨s, hs0, h1⟩ := exists_exp_smul_slowSections (he := e.isFrame) hu hu0 v
  obtain ⟨s', hs0', h2⟩ := exists_exp_smul_slowSections (he := e.isFrame) hu hu0 v'
  obtain ⟨θ, hθ, hθ'⟩ : ∃ θ > 0, θ < min (min r s) (min s' ((μ - 2 * c) / 2)) :=
    exists_between (lt_min (lt_min hr hs0) (lt_min hs0' (by linarith)))
  simp only [lt_min_iff] at hθ'
  obtain ⟨⟨hθr, hθs⟩, hθs', hθμ⟩ := hθ'
  obtain ⟨g, hg⟩ := hf θ hθ hθr
  obtain ⟨w, hw⟩ := h1 θ hθ hθs
  obtain ⟨w', hw'⟩ := h2 θ hθ hθs'
  have h3 := (existsUnique_isWeak_sub_smul hcore hQ hs hc hθ.le (by linarith) hQμ hB hKQ g).unique
    (y₁ := w) (y₂ := w') (by
      convert (isWeak_of_solvesPath hT hB hv).expSmul (hd θ) using 1
      · exact funext hg
      · exact funext hw) (by
      convert (isWeak_of_solvesPath hT hB hv').expSmul (hd θ) using 1
      · exact funext hg
      · exact funext hw')
  refine injective_slowSections e.isFrame 0 (funext fun t => Completion.coe_injective _ ?_)
  have h4 := congrArg (fun w : ℝ →ᵇ _ => Real.exp (-(θ * t)) • w t) h3
  simpa only [hw, hw', smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    using h4

/-- **An equation near one with constant coefficients** has unique slow solutions. -/
theorem existsUnique_solvesPath {K : EReal → End ℝ (FrameFields he SpinorPair)}
    (hK : K ∈ convergingTerms hT) (hKQ : ∀ (t : ℝ) v, ‖K t v - Q v‖ ≤ c * ‖v‖)
    (f : slowPaths Y 0) : ∃! v : slowPaths Y 0, SolvesPath (freeOperator hn) (fun t => K t)
      (slowSections he 0 f) (slowSections he 0 v) := by
  obtain ⟨K', h⟩ := hK
  obtain ⟨B, B₀, B₁, hB, hB₀, hB₁, -, -, hK₁'⟩ := h.exists_isOrderZero
  refine existsUnique_of_exists_of_unique ?_ fun v v' =>
    eq_of_solvesPath hu hu0 hQ hs hc hcμ hQμ hB.apply_coe hKQ
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have hcore := hasSmoothCore_freeOperator hu hu0 hn hT
  have hd (θ t : ℝ) : HasDerivAt (fun t => θ * t) θ t := by
    simpa using (hasDerivAt_id t).const_mul θ
  obtain ⟨r, hr, hf⟩ := exists_exp_smul_slowSections (he := e.isFrame) hu hu0 f
  obtain ⟨δ₀, hδ₀, hgap⟩ := exists_gains hu hu0 hT (B₁ := B₁) (Q' := K' ⊤) fun v =>
    ext_inner_left ℝ fun x => by rw [ContinuousLinearMap.adjoint_inner_right, hK₁']
  obtain ⟨η₀, hη₀, hslow⟩ := exists_slowSections_eq hu hu0 hT B₀
  obtain ⟨s, hs0, C, hC⟩ := f.2.2.2.1
  obtain ⟨θ, hθ, hθ'⟩ : ∃ θ > 0, θ < min (min r s) (min (min δ₀ η₀) ((μ - 2 * c) / 2)) :=
    exists_between (lt_min (lt_min hr hs0) (lt_min (lt_min hδ₀ hη₀) (by linarith)))
  simp only [lt_min_iff] at hθ'
  obtain ⟨⟨hθr, hθs⟩, ⟨hθδ, hθη⟩, hθμ⟩ := hθ'
  obtain ⟨g, hg⟩ := hf θ hθ hθr
  obtain ⟨w, hw, -⟩ :=
    existsUnique_isWeak_sub_smul hcore hQ hs hc hθ.le (by linarith) hQμ hB.apply_coe hKQ g
  set x : ℝ → Completion (FrameFields e.isFrame SpinorPair) := fun t => Real.exp (-(θ * t)) • w t
  have hx (t : ℝ) : Real.exp (θ * t) • x t = w t := by
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have hxc : Continuous x := (by fun_prop : Continuous fun t : ℝ => Real.exp (-(θ * t))).smul
    w.continuous
  have hxw : x ∈ weightedBounded (weightExponent θ θ) := by
    refine ⟨hxc, Real.exp θ * ‖w‖, fun t => ?_⟩
    have h1 : weightExponent θ θ t - θ * t ≤ θ := by
      rcases le_total 0 t with ht | ht
      · simpa [abs_of_pos hθ] using
          (abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := θ) (b := θ) ht)).2
      · simpa [abs_of_pos hθ] using
          (abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := θ) (b := θ) ht)).2
    rw [smul_smul, ← Real.exp_add, ← sub_eq_add_neg, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    exact mul_le_mul (Real.exp_le_exp.2 h1) (w.norm_coe_le_norm t) (norm_nonneg _)
      (Real.exp_pos _).le
  set f' : slowPaths Y θ := ⟨f, f.2.1, f.2.2.1, ⟨s, hθs, C, hC⟩, f.2.2.2.2⟩
  have hf' : slowSections e.isFrame θ f' = slowSections e.isFrame 0 f := rfl
  rw [show ⇑g = _ from funext hg, show ⇑w = _ from funext fun t => (hx t).symm] at hw
  obtain ⟨v, -, hv⟩ := hslow hB hB₀ hB₁ hK₁' (hgap θ hθ hθδ).1 hθ hθη.le f' x hxw
    (by rw [hf']; exact .of_expSmul (hd θ) hw)
  rw [hf'] at hv
  exact ⟨⟨v, v.2.1, v.2.2.1, v.2.2.2.1.imp fun r hr => ⟨hθ.trans hr.1, hr.2⟩, v.2.2.2.2⟩, hv⟩

end FurtherTheory
