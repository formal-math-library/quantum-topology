/-
The Green operators of symmetric terms over a cylinder.
-/
import Canon.Lemmas.Analysis.CompactPerturbation
import Canon.Lemmas.MonopoleFloer.Signs.GreenLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.BackwardTerms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FlowTerm
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantPath
import Canon.Lemmas.SpectralFlow.RegularScale.Fredholm
import Canon.Lemmas.SpectralFlow.RegularScale.Summand
import Canon.Lemmas.SpectralFlow.RegularScale.WeakImages

/-!
# Green operators of symmetric terms

An operator `d/dt + A + β` over a cylinder, with a symmetric bounded term `β` which does not depend
on the time, is invertible only if `A + β` has a compact inverse over the slice.  So its inverse is
the one of a static operator.  The term `β` need not preserve the smooth sections.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_eq_timeGreen`: operators over a cylinder.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_green_eq_timeGreen`: **the linearised monopole
  equations.**
-/

open Function Manifold MeasureTheory Module Set UniformSpace
open SeibergWitten.VortexSurface (exists_slow_cutoff)
open SpectralFlow (SolvableOperator)
open scoped BoundedContinuousFunction ContDiff Manifold RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs

namespace InstantonKnot

/-- A solvable operator with a symmetric term has a compact inverse if it is bounded below. -/
private theorem exists_inverse {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} (hT : SolvableOperator T) {β : Completion S →L[ℝ] Completion S}
    (hβ : β.toLinearMap.IsSymmetric) {c : ℝ}
    (h : ∀ v : S, ‖v‖ ≤ c * ‖β v - (T v : Completion S)‖) :
    ∃ G : Completion S →L[ℝ] Completion S, G.toLinearMap.IsSymmetric ∧ IsCompactOperator G ∧
      Injective G ∧ ∀ v : S, G (β v - (T v : Completion S)) = v := by
  have hI (x y : Completion S) : ⟪hT.inclusion x, y⟫ = ⟪x, hT.inclusion y⟫ :=
    Completion.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun v => by
      rw [hT.inner_inclusion, hT.inclusion_coe]
  have hI0 : Injective hT.inclusion := (injective_iff_map_eq_zero _).2 fun x hx =>
    Completion.denseRange_coe.eq_zero_of_inner_left ℝ fun v => by
      rw [← hT.shiftEquiv.symm_apply_apply v, ← hT.inner_inclusion, hx, inner_zero_left]
  let γ : Completion S →L[ℝ] Completion S := hT.shiftConst • .id ℝ _ - β
  have hγ (x y : Completion S) : ⟪γ x, y⟫ = ⟪x, γ y⟫ := by
    change ⟪hT.shiftConst • x - β x, y⟫ = ⟪x, hT.shiftConst • y - β y⟫
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    exact congrArg (_ - ·) (hβ x y)
  have h1 (v : S) : (hT.shiftEquiv v : Completion S) + γ (hT.inclusion (hT.shiftEquiv v)) =
      -(β v - (T v : Completion S)) := by
    change _ + (hT.shiftConst • hT.inclusion (hT.shiftEquiv v) -
      β (hT.inclusion (hT.shiftEquiv v))) = _
    rw [hT.inclusion_coe, hT.shiftEquiv.symm_apply_apply, hT.shiftEquiv_apply, Completion.coe_sub,
      Completion.coe_smul]
    abel
  clear_value γ
  have h2 (x : Completion S) : ‖hT.inclusion x‖ ≤ c * ‖x + γ (hT.inclusion x)‖ :=
    Completion.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun v => by
      obtain ⟨v, rfl⟩ := hT.shiftEquiv.surjective v
      rw [h1, norm_neg, hT.inclusion_coe, hT.shiftEquiv.symm_apply_apply, Completion.norm_coe]
      exact h v
  have h3 := ContinuousLinearMap.bijective_add_of_isCompactOperator (.refl ℝ (Completion S))
    (K := γ ∘L hT.inclusion) (hT.isCompactOperator_inclusion.clm_comp γ) <|
      (injective_iff_map_eq_zero _).2 fun x hx => by
        change x + γ (hT.inclusion x) = 0 at hx
        have h4 := h2 x
        rw [hx, norm_zero, mul_zero, norm_le_zero_iff] at h4
        rwa [h4, map_zero, add_zero] at hx
  let e : Completion S ≃L[ℝ] Completion S :=
    .ofBijective _ (LinearMap.ker_eq_bot.2 h3.1) (LinearMap.range_eq_top.2 h3.2)
  have he (x : Completion S) : e x = x + γ (hT.inclusion x) := rfl
  refine ⟨-(hT.inclusion ∘L e.symm.toContinuousLinearMap), fun x y => ?_,
    (hT.isCompactOperator_inclusion.comp_clm _).neg, fun x y hxy => ?_, fun v => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    change ⟪-hT.inclusion (e.symm (e x)), e y⟫ = ⟪e x, -hT.inclusion (e.symm (e y))⟫
    rw [e.symm_apply_apply, e.symm_apply_apply, he, he, inner_neg_left, inner_neg_right,
      inner_add_right, inner_add_left, hI, hγ]
  · exact e.symm.injective (hI0 (neg_injective hxy))
  · change -hT.inclusion (e.symm (β v - (T v : Completion S))) = v
    rw [← neg_neg (β v - _), ← h1, ← he, map_neg, map_neg, neg_neg, e.symm_apply_apply,
      hT.inclusion_coe, hT.shiftEquiv.symm_apply_apply]

/-- Two vectors and the functions of the time. -/
private theorem norm_le_of_forall {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {v w : X}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ a : ℝ → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a →
      (∫ t, a t ^ 2) * ‖v‖ ^ 2 ≤ C ^ 2 * ∫ t, ‖deriv a t • v + a t • w‖ ^ 2) :
    ‖v‖ ≤ 2 * C * ‖w‖ := by
  obtain ⟨ε, hε, hεC⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * C ^ 2 * ε ^ 2 ≤ 1 / 2 := by
    refine ⟨1 / (2 * (C + 1)), by positivity, ?_⟩
    rw [div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨a, l, -, -, ha, hc, hl, -, -, h1, h2, -⟩ := exists_slow_cutoff hε
  have hsq {f : ℝ → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f) (c : ℝ) :
      Integrable fun t => c * f t ^ 2 := by
    have h3 : HasCompactSupport fun t => f t ^ 2 := hfs.comp_left (g := (· ^ 2)) (by simp)
    exact ((hf.pow 2).integrable_of_hasCompactSupport h3).const_mul c
  have hi := hsq ha.continuous hc (2 * ‖w‖ ^ 2)
  have hi' := hsq (ha.continuous_deriv (by simp)) hc.deriv (2 * ‖v‖ ^ 2)
  have h4 (t : ℝ) : ‖deriv a t • v + a t • w‖ ^ 2 ≤
      2 * ‖v‖ ^ 2 * deriv a t ^ 2 + 2 * ‖w‖ ^ 2 * a t ^ 2 := by
    have h4 := norm_add_le (deriv a t • v) (a t • w)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h4
    refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ?_
    rw [← sq_abs (deriv a t), ← sq_abs (a t)]
    nlinarith [sq_nonneg (|deriv a t| * ‖v‖ - |a t| * ‖w‖)]
  have h3 := integral_mono_of_nonneg (.of_forall fun t => sq_nonneg _) (hi'.add hi)
    (.of_forall h4)
  simp only [Pi.add_apply] at h3
  rw [integral_add hi' hi, integral_const_mul, integral_const_mul, h1] at h3
  have h5 := h a ha hc
  rw [h1] at h5
  have h6 := h5.trans (mul_le_mul_of_nonneg_left (h3.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left h2 (by positivity)) _)) (sq_nonneg C))
  have h7 : ‖v‖ ^ 2 ≤ 2 * C ^ 2 * ε ^ 2 * ‖v‖ ^ 2 + 2 * C ^ 2 * ‖w‖ ^ 2 :=
    le_of_mul_le_mul_left (h6.trans_eq (by ring)) (pow_pos hl 2)
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hεC (sq_nonneg ‖v‖)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V} (h : IsParallelSymbol F F β)
  (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
  (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
  {γ G : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {R : SquarePaths (Completion (SmoothSection F)) →L[ℝ] SquarePaths (Completion (SmoothSection F))}

include hs hcl

/-- The equation on smooth sections with compact support. -/
private theorem timeGreen_sliceEquiv (hG : G.toLinearMap.IsSymmetric)
    (hG' : ∀ v : SmoothSection F, G (γ v + (h.operator v : Completion (SmoothSection F))) = v)
    {J : F.cylinder.jets} {u : ℝ × N → V} (hJ : F.cylinder.IsJet J.1 u) (hu : HasCompactSupport u) :
    timeGreen G (F.sliceEquiv (F.evolution β (.const ℝ γ) J)) =
      F.sliceEquiv (F.cylinder.jetValue J) := by
  have h1 (t : ℝ) : HasDerivAt (fun t => (hJ.isSmooth.path t : Completion (SmoothSection F)))
      (hJ.isSmooth.cylinder_deriv_zero.path t : Completion (SmoothSection F)) t :=
    (Completion.toComplL (𝕜 := ℝ) (E := SmoothSection F)).hasFDerivAt.comp_hasDerivAt t
      (hJ.isSmooth.hasDerivAt_path t)
  have h2 : ContDiff ℝ 1 fun t => (hJ.isSmooth.path t : Completion (SmoothSection F)) := by
    refine contDiff_one_iff_deriv.2 ⟨fun t => (h1 t).differentiableAt, ?_⟩
    rw [funext fun t => (h1 t).deriv]
    exact (Completion.continuous_coe _).comp hJ.isSmooth.cylinder_deriv_zero.continuous_path
  have h3 : HasCompactSupport fun t => (hJ.isSmooth.path t : Completion (SmoothSection F)) :=
    (hJ.isSmooth.hasCompactSupport_path hu).comp_left Completion.coe_zero
  have hm := h2.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) h3
  have hm' := (h2.continuous_deriv le_rfl).memLp_of_hasCompactSupport (p := 2) (μ := volume)
    h3.deriv
  have h4 := isTimeDeriv_of_hasCompactSupport h2 h3 hm hm'
  have h5 : F.sliceEquiv (F.cylinder.jetValue J) =ᵐ[volume] fun t =>
      (hJ.isSmooth.path t : Completion (SmoothSection F)) :=
    hJ.isSmooth.coeFn_sliceEquiv hJ.fst_ae_eq
  rw [show hm.toLp _ = F.sliceEquiv (F.cylinder.jetValue J) from
    Lp.ext (hm.coeFn_toLp.trans h5.symm)] at h4
  rw [← add_sub_cancel (hm'.toLp _) (F.sliceEquiv (F.evolution β (.const ℝ γ) J))]
  refine h4.timeGreen_eq hG (Lp.ext ?_)
  filter_upwards [G.coeFn_compLpL (p := 2) (F.sliceEquiv (F.evolution β (.const ℝ γ) J) -
    hm'.toLp _), Lp.coeFn_sub (F.sliceEquiv (F.evolution β (.const ℝ γ) J)) (hm'.toLp _),
    h.coeFn_sliceEquiv_evolution hs hcl hJ (B := .const ℝ γ), hm'.coeFn_toLp, h5]
    with t h6 h7 h8 h9 h10
  rw [h6, h7, Pi.sub_apply, h8, h9, (h1 t).deriv, h10, Completion.coe_add, add_assoc,
    add_sub_cancel_left, add_comm]
  exact hG' _

/-- The operator over the slice is bounded below. -/
private theorem norm_le_mul_norm_add
    (hR : ∀ J, R (F.sliceEquiv (F.evolution β (.const ℝ γ) J)) =
      F.sliceEquiv (F.cylinder.jetValue J)) (v : SmoothSection F) :
    ‖v‖ ≤ 2 * ‖R‖ * ‖γ v + (h.operator v : Completion (SmoothSection F))‖ := by
  rw [← Completion.norm_coe]
  refine norm_le_of_forall (norm_nonneg R) fun a ha hc => ?_
  have hu : F.cylinder.IsSmooth fun p => a p.1 • v p.2 :=
    v.isSmooth.comp_snd.smul (ha.contMDiff.comp contMDiff_fst)
  obtain ⟨J, hJ⟩ := hu.exists_isJet <| .intro (hc.isCompact.prod isCompact_univ) fun p hp => by
    rw [image_eq_zero_of_notMem_tsupport (f := a) fun h => hp ⟨h, mem_univ _⟩, zero_smul]
  have h3 (t : ℝ) : hJ.isSmooth.path t = a t • v := DFunLike.ext _ _ fun y => rfl
  have h4 (t : ℝ) : hJ.isSmooth.cylinder_deriv_zero.path t = deriv a t • v := by
    refine (hJ.isSmooth.hasDerivAt_path t).unique ?_
    rw [funext h3]
    exact ((ha.differentiable (by simp) t).hasDerivAt).smul_const v
  have h5 : ‖F.sliceEquiv (F.cylinder.jetValue J)‖ ^ 2 =
      (∫ t, a t ^ 2) * ‖(v : Completion (SmoothSection F))‖ ^ 2 := by
    refine (PropertyP.norm_sq_eq_integral (hJ.isSmooth.coeFn_sliceEquiv hJ.fst_ae_eq)).trans ?_
    simp only [h3, Completion.norm_coe, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      integral_mul_const]
  have h6 := PropertyP.norm_sq_eq_integral
    (h.coeFn_sliceEquiv_evolution hs hcl hJ (B := .const ℝ γ))
  have h9 := pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm
    (F.sliceEquiv (F.evolution β (.const ℝ γ) J))) 2
  rw [hR, h5, mul_pow, h6] at h9
  refine h9.trans_eq (congrArg _ (integral_congr_ae (.of_forall fun t => congrArg (‖·‖ ^ 2) ?_)))
  rw [h3, h4, BoundedContinuousFunction.const_apply, map_smul, Completion.coe_add,
    Completion.coe_smul, Completion.coe_smul, Completion.coe_smul, map_smul]
  module

/-- **The Green operator of a symmetric term.** -/
theorem IsParallelSymbol.exists_eq_timeGreen (hT : SolvableOperator (-h.operator))
    (hγ : γ.toLinearMap.IsSymmetric) (hi : Surjective (F.evolution β (.const ℝ γ)))
    (hR : ∀ J, R (F.sliceEquiv (F.evolution β (.const ℝ γ) J)) =
      F.sliceEquiv (F.cylinder.jetValue J)) :
    ∃ G : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F),
      G.toLinearMap.IsSymmetric ∧ IsCompactOperator G ∧ Injective G ∧ R = timeGreen G := by
  have h1 (v : SmoothSection F) : γ v - ((-h.operator) v : Completion (SmoothSection F)) =
      γ v + (h.operator v : Completion (SmoothSection F)) := by
    rw [LinearMap.neg_apply, Completion.coe_neg, sub_neg_eq_add]
  obtain ⟨G, hG, hGc, hGi, h2⟩ := exists_inverse hT hγ (c := 2 * ‖R‖) fun v => by
    rw [h1]
    exact norm_le_mul_norm_add h hs hcl hR v
  refine ⟨G, hG, hGc, hGi, ContinuousLinearMap.ext fun f => ?_⟩
  obtain ⟨J, rfl⟩ := (F.sliceEquiv.surjective.comp hi) f
  refine MetricBundle.jets_induction (P := fun J =>
    R ((F.sliceEquiv ∘ F.evolution β (.const ℝ γ)) J) =
      timeGreen G ((F.sliceEquiv ∘ F.evolution β (.const ℝ γ)) J))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun J u hu hJ => ?_) J
  exact (hR J).trans (timeGreen_sliceEquiv h hs hcl hG (fun v => by rw [← h1, h2]) hJ hu).symm

end InstantonKnot

namespace MonopoleKnot.SliceDatum

open InstantonKnot

/-- The operator over the slice is solvable. -/
theorem solvableOperator_neg_operator (N : SliceDatum) :
    SolvableOperator (-N.isParallelSymbol_slicePairSymbol.operator) := by
  have hn := SeibergWitten.contMDiff_direction N.isLocalFrameOn _ N.contMDiff_field N.field_ne_zero
  refine (solvableOperator_of_isLocalFrameOn N.contMDiff_field N.field_ne_zero hn).of_isometry
    N.sectionEquiv.symm.toLinearIsometry N.sectionEquiv.toLinearEquiv.toLinearMap
    N.sectionEquiv.inner_map_eq_flip fun w => N.sectionEquiv.injective ?_
  refine (sectionEquiv_freeOperator _).trans ?_
  exact (congrArg _ (congrArg _ (N.sectionEquiv.apply_symm_apply w))).trans
    (N.sectionEquiv.apply_symm_apply _).symm

/-- **The Green operator of a symmetric term** is that of a static operator on pairs over the
slice. -/
theorem exists_green_eq_timeGreen (N : SliceDatum) {β : N.ZeroTerm}
    (hβ : β.toLinearMap.IsSymmetric) (hi : (N.line (.const ℝ β)).IsInvertible) :
    ∃ G : Completion (SmoothSection N.pairs) →L[ℝ] Completion (SmoothSection N.pairs),
      G.toLinearMap.IsSymmetric ∧ IsCompactOperator G ∧ Injective G ∧ N.green β = timeGreen G := by
  have h1 (J : N.spinc.pairs.jets) : N.green β (N.pairs.sliceEquiv (N.pairs.evolution
      slicePairSymbol (.const ℝ β) (N.pairJets J))) =
        N.pairs.sliceEquiv (N.pairs.cylinder.jetValue (N.pairJets J)) :=
    (congrArg (N.green β) ((congrArg N.pairs.sliceEquiv (evolution_pairJets (.const ℝ β) J)).trans
      (paths_apply _).symm)).trans ((green_paths hi J).trans
        ((paths_apply _).trans (congrArg N.pairs.sliceEquiv (jetValue_pairJets J).symm)))
  have h2 := ((isInvertible_line_iff _).1 hi).surjective
  have h3 := N.isParallelSymbol_slicePairSymbol.exists_eq_timeGreen inner_slicePairSymbol
    slicePairSymbol_slicePairSymbol (γ := β) (R := N.green β) N.solvableOperator_neg_operator hβ h2
  exact h3 fun J => (N.pairJets.surjective J).elim fun J' h => h ▸ h1 J'

/-- The Green operator of a symmetric term is static. -/
theorem isStatic_green (N : SliceDatum) {β : N.ZeroTerm} (hβ : β.toLinearMap.IsSymmetric)
    (hi : (N.line (.const ℝ β)).IsInvertible) : IsStatic 1 (N.green β) := by
  obtain ⟨G, hG, hc, hG', h⟩ := N.exists_green_eq_timeGreen hβ hi
  exact ⟨G, hG, hc, hG', h.trans (one_smul ℝ _).symm⟩

end MonopoleKnot.SliceDatum

end FurtherProofs
