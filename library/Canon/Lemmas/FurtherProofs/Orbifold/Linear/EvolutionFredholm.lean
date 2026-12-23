/-
Evolution operators over cylinders with limits are Fredholm.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EvolutionFredholm
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.BoundedBelow
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.CylinderSymbol
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Fredholm
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.PathEquation

/-!
# Fredholm evolution operators

The operator `d/dt + D + B(t)` on the sections over a cylinder is Fredholm if the operators `B(t)`
converge in both directions and the operators with the limits are bounded below on paths.  It is an
isomorphism if `B(t)` is constant.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.adjoint_sliceTerm`: the adjoint of a slice term.
* `FurtherProofs.Orbifold.IsParallelSymbol.coeFn_sliceEquiv_evolution`: the operator on
  smooth sections.
* `FurtherProofs.Orbifold.IsParallelSymbol.isFredholm_evolution`: the theorem.
* `FurtherProofs.Orbifold.IsParallelSymbol.isInvertible_evolution`: constant terms.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter Manifold MeasureTheory UniformSpace Module
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.InstantonKnot (IsHyperbolic cylinderSymbol cylinderSymbol_succ
  cylinderSymbol_zero exists_forall_norm_sub_le_of_tendsto isDiracSymbol_cylinderSymbol
  norm_neg_star_sub sq_mul_integral_le_of_isHyperbolic)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

section Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] {n : ℕ}
  {V : Type*} [NormedAddCommGroup V]

/-- A section whose support lies at large times vanishes at the other times. -/
private theorem eq_zero_of_tsupport_subset {u : ℝ × N → V} {R : ℝ}
    (hu : tsupport u ⊆ {p | √(1 + R ^ 2) < √(1 + p.1 ^ 2)}) (p : ℝ × N) (hp : |p.1| ≤ R) :
    u p = 0 := image_eq_zero_of_notMem_tsupport fun hp' => by
  have h1 : p.1 ^ 2 ≤ R ^ 2 := sq_le_sq' (abs_le.1 hp).1 (abs_le.1 hp).2
  exact (Real.sqrt_le_sqrt (by linarith)).not_gt (hu hp')

variable [FiniteDimensional ℝ E] [OrbifoldSpace I N] [CompactSpace N]

/-- The exhaustion of a cylinder by the times. -/
theorem isExhaustion_sqrt (T : MetricFrame I N n) :
    T.cylinder.IsExhaustion fun p : ℝ × N => √(1 + p.1 ^ 2) := by
  have h0 (t : ℝ) : 1 + t ^ 2 ≠ 0 := by positivity
  have h : ContDiff ℝ ∞ fun t : ℝ => √(1 + t ^ 2) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt h0
  have hm : IsSmoothFunction (𝓘(ℝ, ℝ).prod I) fun p : ℝ × N => √(1 + p.1 ^ 2) :=
    h.contMDiff.comp contMDiff_fst
  refine ⟨hm, fun R => ?_, 1, fun p i => ?_⟩
  · refine ((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ).of_isClosed_subset
      (isClosed_le hm.continuous continuous_const) fun p hp => ⟨abs_le.1 ?_, mem_univ _⟩
    exact (Real.abs_le_sqrt (by linarith)).trans hp
  · refine Fin.cases ?_ (fun i => ?_) i
    · have h1 : HasDerivAt (fun t : ℝ => √(1 + t ^ 2)) (2 * p.1 / (2 * √(1 + p.1 ^ 2))) p.1 :=
        HasDerivAt.sqrt (by simpa using ((hasDerivAt_id p.1).pow 2).const_add 1) (h0 _)
      have h2 : 0 < √(1 + p.1 ^ 2) := by positivity
      rw [T.frameDeriv_cylinder_zero (hm.isDiffFunctionAt p), h1.deriv,
        mul_div_mul_left _ _ two_ne_zero, abs_div, abs_of_pos h2, div_le_one h2]
      exact Real.abs_le_sqrt (by linarith)
    · rw [T.frameDeriv_cylinder_succ i (hm.isDiffFunctionAt p)]
      exact (congrArg abs (T.frameDeriv_fun_const i √(1 + p.1 ^ 2) p.2)).trans_le (by simp)

end Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V}
  {B : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

/-- **The adjoint of a slice term** is the one of the adjoint operators. -/
theorem MetricBundle.adjoint_sliceTerm :
    ContinuousLinearMap.adjoint (F.sliceTerm B) = F.sliceTerm (star B) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g => ?_).symm
  rw [← F.sliceEquiv.inner_map_map, ← F.sliceEquiv.inner_map_map f, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [F.coeFn_sliceEquiv_sliceTerm (star B) f, F.coeFn_sliceEquiv_sliceTerm B g]
    with t h1 h2
  rw [h1, h2]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

/-- Slice terms of commuting operators commute. -/
private theorem MetricBundle.sliceTerm_comm
    {C : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (h : ∀ t v, B t (C t v) = C t (B t v)) (f : Lp V 2 T.cylinder.volume) :
    F.sliceTerm B (F.sliceTerm C f) = F.sliceTerm C (F.sliceTerm B f) := by
  refine F.sliceEquiv.injective (Lp.ext ?_)
  filter_upwards [F.coeFn_sliceEquiv_sliceTerm B (F.sliceTerm C f),
    F.coeFn_sliceEquiv_sliceTerm C f, F.coeFn_sliceEquiv_sliceTerm C (F.sliceTerm B f),
    F.coeFn_sliceEquiv_sliceTerm B f] with t h2 h3 h4 h5
  rw [h2, h3, h4, h5, h]

/-- Functions of the time are slice terms. -/
private theorem exists_lpSmul_eq [Nonempty N] {θ : ℝ → ℝ}
    (hθ : T.cylinder.IsBoundedCutoff fun p : ℝ × N => θ p.1) :
    ∃ C : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F),
      (∀ t v, C t v = θ t • v) ∧
        ∀ f : Lp V 2 T.cylinder.volume, lpSmul V hθ f = F.sliceTerm C f := by
  obtain ⟨y₀⟩ := ‹Nonempty N›
  obtain ⟨K, hK⟩ := hθ.exists_bound
  have hc : Continuous θ :=
    hθ.contMDiff.continuous.comp (continuous_id.prodMk (continuous_const (y := y₀)))
  let C : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F) :=
    .ofNormedAddCommGroup (fun t => θ t • ContinuousLinearMap.id ℝ _)
      (hc.smul (continuous_const (y := ContinuousLinearMap.id ℝ (Completion (SmoothSection F))))) K
      fun t => (norm_smul_le _ _).trans ((mul_le_mul_of_nonneg_left
        ContinuousLinearMap.norm_id_le (norm_nonneg _)).trans (by simpa using (hK (t, y₀)).1))
  refine ⟨C, fun t v => rfl, fun f => ?_⟩
  refine ((F.cylinder.denseRange_jetValue).comp MetricBundle.denseRange_smoothJet
    F.cylinder.jetValue.continuous).induction_on f (isClosed_eq (lpSmul V hθ).continuous
      (F.sliceTerm C).continuous) fun w => ?_
  have hw := MetricBundle.isJet_smoothJet w
  have h1 : lpSmul V hθ (F.cylinder.jetValue (F.cylinder.smoothJet w)) =ᵐ[T.cylinder.volume]
      fun p => θ p.1 • w.1 p := by
    filter_upwards [coeFn_lpSmul hθ (F.cylinder.jetValue (F.cylinder.smoothJet w)), hw.fst_ae_eq]
      with p h1 h2
    exact h1.trans (congrArg _ h2)
  exact MetricBundle.eq_sliceTerm hw.isSmooth hw.fst_ae_eq (.smul hθ.contMDiff hw.isSmooth) h1
    fun t => (Completion.coe_smul (θ t) (hw.isSmooth.path t)).symm

/-- Slice terms commute with the functions of the time. -/
theorem isLayered_sliceTerm [Nonempty N] :
    IsLayered (fun p : ℝ × N => √(1 + p.1 ^ 2)) (F.sliceTerm B) := by
  refine ⟨0, fun ψ hψ _ f => ?_⟩
  obtain ⟨C, hC, h⟩ := exists_lpSmul_eq (F := F) (θ := fun t => ψ √(1 + t ^ 2)) hψ
  exact (congrArg (F.sliceTerm B) (h f)).trans ((MetricBundle.sliceTerm_comm (fun t v => by
    rw [hC, hC, map_smul]) f).trans (h _).symm)

/-- The lower bound far out. -/
private theorem mul_norm_jetValue_le_of_isHyperbolic {D : End ℝ (SmoothSection F)}
    {B₀ B₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {c R : ℝ} (hc : 0 ≤ c)
    (h₀ : IsHyperbolic D B₀ c) (h₁ : IsHyperbolic D B₁ c) (hR : 1 ≤ R)
    (hB₀ : ∀ t ≤ -R, ‖B t - B₀‖ ≤ c / 2) (hB₁ : ∀ t ≥ R, ‖B t - B₁‖ ≤ c / 2)
    {J : F.cylinder.jets} {u : ℝ × N → V} (hJ : F.cylinder.IsJet J.1 u) (hu : HasCompactSupport u)
    (h0 : ∀ p : ℝ × N, |p.1| ≤ R → u p = 0)
    (hD : Continuous fun t => D (hJ.isSmooth.path t)) {f : Lp V 2 T.cylinder.volume}
    (hf : F.sliceEquiv f =ᵐ[volume] fun t => ((hJ.isSmooth.cylinder_deriv_zero.path t +
      D (hJ.isSmooth.path t) : SmoothSection F) : Completion (SmoothSection F)) +
        B t (hJ.isSmooth.path t)) :
    c / 2 * ‖F.cylinder.jetValue J‖ ≤ ‖f‖ := by
  have h1 := sq_mul_integral_le_of_isHyperbolic B.continuous h₀ h₁ hR hB₀ hB₁
    hJ.isSmooth.hasDerivAt_path hJ.isSmooth.cylinder_deriv_zero.continuous_path hD
    (hJ.isSmooth.hasCompactSupport_path hu) fun t ht => DFunLike.ext _ _ fun y => h0 (t, y) ht
  rw [← PropertyP.norm_sq_eq_integral hf, F.sliceEquiv.norm_map] at h1
  have h2 := PropertyP.norm_sq_eq_integral (hJ.isSmooth.coeFn_sliceEquiv hJ.fst_ae_eq)
  rw [F.sliceEquiv.norm_map] at h2
  simp only [Completion.norm_coe] at h2
  refine (pow_le_pow_iff_left₀ (mul_nonneg (by positivity) (norm_nonneg _)) (norm_nonneg f)
    two_ne_zero).1 ?_
  rw [mul_pow]
  exact (congrArg ((c / 2) ^ 2 * ·) h2).trans_le h1

/-- The slices of the operator `d/dt + D`. -/
theorem coeFn_sliceEquiv_diracOperator (h : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {J : F.cylinder.jets} {u : ℝ × N → V} (hJ : F.cylinder.IsJet J.1 u) :
    F.sliceEquiv (F.cylinder.diracOperator (cylinderSymbol β) 0 J) =ᵐ[volume] fun t =>
      ((hJ.isSmooth.cylinder_deriv_zero.path t + h.operator (hJ.isSmooth.path t) :
        SmoothSection F) : Completion (SmoothSection F)) := by
  refine (hJ.isSmooth.cylinder_deriv_zero.add (h.isSmooth_operator_path hJ.isSmooth)
    ).coeFn_sliceEquiv (((h.isTimeOperator hs hcl).ae_eq hJ).trans (.of_forall fun p => ?_))
  exact sub_neg_eq_add _ _

/-- The slices of the sum with a slice term. -/
theorem coeFn_sliceEquiv_add {J : F.cylinder.jets} {u : ℝ × N → V}
    (hJ : F.cylinder.IsJet J.1 u) {f : Lp V 2 T.cylinder.volume}
    {g : ℝ → Completion (SmoothSection F)} (hf : F.sliceEquiv f =ᵐ[volume] g) :
    F.sliceEquiv (f + F.sliceTerm B (F.cylinder.jetValue J)) =ᵐ[volume] fun t =>
      g t + B t (hJ.isSmooth.path t) := by
  rw [map_add]
  filter_upwards [Lp.coeFn_add (F.sliceEquiv f)
      (F.sliceEquiv (F.sliceTerm B (F.cylinder.jetValue J))), hf,
    F.coeFn_sliceEquiv_sliceTerm B (F.cylinder.jetValue J),
    hJ.isSmooth.coeFn_sliceEquiv hJ.fst_ae_eq] with t h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, h3]
  exact congrArg (g t + B t ·) h4

/-- The slices of the formal adjoint of `d/dt + D`. -/
theorem coeFn_sliceEquiv_formalAdjoint (h : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    {J : F.cylinder.jets} {u : ℝ × N → V} (hJ : F.cylinder.IsJet J.1 u) :
    F.sliceEquiv (-F.cylinder.formalAdjoint (cylinderSymbol β) 0 J) =ᵐ[volume] fun t =>
      ((hJ.isSmooth.cylinder_deriv_zero.path t + (-h.operator) (hJ.isSmooth.path t) :
        SmoothSection F) : Completion (SmoothSection F)) := by
  have hβ (i : Fin n) (p : V) : ContinuousLinearMap.adjoint (β i) p = -β i p :=
    ext_inner_left ℝ fun q => by rw [ContinuousLinearMap.adjoint_inner_right, hs, inner_neg_right]
  refine (hJ.isSmooth.cylinder_deriv_zero.add (h.isSmooth_operator_path hJ.isSmooth).neg
    ).coeFn_sliceEquiv ?_
  rw [MetricBundle.formalAdjoint, map_zero]
  filter_upwards [Lp.coeFn_neg (F.cylinder.diracOperator
      (fun i => -ContinuousLinearMap.adjoint (cylinderSymbol β i)) 0 J), hJ.coeFn_diracOperator
        fun i => -ContinuousLinearMap.adjoint (cylinderSymbol β i)] with p h1 h2
  have h3 (i : Fin n) : F.cylinder.deriv i.succ u p = F.deriv i (hJ.isSmooth.path p.1) p.2 :=
    MetricBundle.cylinder_deriv_succ (hJ.isSmooth.isDiffAt p) i
  have h4 : ContinuousLinearMap.adjoint (.id ℝ V) = .id ℝ V := ContinuousLinearMap.adjoint_id
  rw [h1, Pi.neg_apply, h2, Fin.sum_univ_succ, h.operator_apply, neg_add, cylinderSymbol_zero, h4]
  simp only [cylinderSymbol_succ, neg_apply, hβ, neg_neg, h3, ContinuousLinearMap.id_apply]

/-- The lower bounds for an evolution operator far out. -/
private theorem mul_norm_jetValue_le (h : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {B₀ B₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {c R : ℝ} (hc : 0 < c)
    (h₀ : IsHyperbolic h.operator B₀ c) (h₁ : IsHyperbolic h.operator B₁ c) (hR : 1 ≤ R)
    (hB₀ : ∀ t ≤ -R, ‖B t - B₀‖ ≤ c / 2) (hB₁ : ∀ t ≥ R, ‖B t - B₁‖ ≤ c / 2)
    {J : F.cylinder.jets} {u : ℝ × N → V} (hJ : F.cylinder.IsJet J.1 u) (hu : HasCompactSupport u)
    (h0 : ∀ p : ℝ × N, |p.1| ≤ R → u p = 0) : c / 2 * ‖F.cylinder.jetValue J‖ ≤
      ‖F.cylinder.diracOperator (cylinderSymbol β) (F.sliceTerm B) J‖ := by
  rw [MetricBundle.diracOperator_eq_add]
  exact mul_norm_jetValue_le_of_isHyperbolic hc.le h₀ h₁ hR hB₀ hB₁ hJ hu h0
      (h.isSmooth_operator_path hJ.isSmooth).continuous_path
        (coeFn_sliceEquiv_add hJ (coeFn_sliceEquiv_diracOperator h hs hcl hJ))

/-- The slice term of a formal adjoint. -/
theorem neg_formalAdjoint_eq (J : F.cylinder.jets) :
    -F.cylinder.formalAdjoint (cylinderSymbol β) (F.sliceTerm B) J =
      -F.cylinder.formalAdjoint (cylinderSymbol β) 0 J +
        F.sliceTerm (-star B) (F.cylinder.jetValue J) := by
  have h1 : F.sliceTerm (-star B) = -ContinuousLinearMap.adjoint (F.sliceTerm B) :=
    (map_neg F.sliceTerm (star B)).trans (congrArg Neg.neg MetricBundle.adjoint_sliceTerm.symm)
  have h2 := MetricBundle.formalAdjoint_eq_add (F' := F.cylinder) (γ := cylinderSymbol β)
    (B := F.sliceTerm B) J
  refine (congrArg Neg.neg h2).trans ((neg_add _ _).trans (congrArg₂ (· + ·) rfl ?_))
  exact (DFunLike.congr_fun h1 (F.cylinder.jetValue J)).symm

/-- The lower bounds for the formal adjoint of an evolution operator far out. -/
private theorem mul_norm_jetValue_le_adjoint (h : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    {B₀ B₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {c R : ℝ} (hc : 0 < c)
    (h₀ : IsHyperbolic h.operator B₀ c) (h₁ : IsHyperbolic h.operator B₁ c) (hR : 1 ≤ R)
    (hB₀ : ∀ t ≤ -R, ‖B t - B₀‖ ≤ c / 2) (hB₁ : ∀ t ≥ R, ‖B t - B₁‖ ≤ c / 2)
    {J : F.cylinder.jets} {u : ℝ × N → V} (hJ : F.cylinder.IsJet J.1 u) (hu : HasCompactSupport u)
    (h0 : ∀ p : ℝ × N, |p.1| ≤ R → u p = 0) : c / 2 * ‖F.cylinder.jetValue J‖ ≤
      ‖F.cylinder.formalAdjoint (cylinderSymbol β) (F.sliceTerm B) J‖ := by
  rw [← norm_neg (F.cylinder.formalAdjoint (cylinderSymbol β) (F.sliceTerm B) J),
    neg_formalAdjoint_eq]
  exact mul_norm_jetValue_le_of_isHyperbolic hc.le h₀.neg_adjoint h₁.neg_adjoint hR
      (fun t ht => (norm_neg_star_sub B B₀ t).trans_le (hB₀ t ht))
      (fun t ht => (norm_neg_star_sub B B₁ t).trans_le (hB₁ t ht)) hJ hu
        h0 (h.isSmooth_operator_path hJ.isSmooth).neg.continuous_path
          (coeFn_sliceEquiv_add hJ (coeFn_sliceEquiv_formalAdjoint h hs hJ))

/-- The evolution operator as an operator of Dirac type. -/
theorem evolution_eq :
    F.evolution β B = F.cylinder.diracOperator (cylinderSymbol β) (F.sliceTerm B) := by
  ext1 J
  rw [MetricBundle.diracOperator_eq_add, MetricBundle.evolution, add_apply]
  rfl

/-- **Evolution operators on smooth sections.** -/
theorem IsParallelSymbol.coeFn_sliceEquiv_evolution (h : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {J : F.cylinder.jets} {u : ℝ × N → V} (hJ : F.cylinder.IsJet J.1 u) :
    F.sliceEquiv (F.evolution β B J) =ᵐ[volume] fun t =>
      ((hJ.isSmooth.cylinder_deriv_zero.path t + h.operator (hJ.isSmooth.path t) :
        SmoothSection F) : Completion (SmoothSection F)) + B t (hJ.isSmooth.path t) := by
  rw [evolution_eq, MetricBundle.diracOperator_eq_add]
  exact coeFn_sliceEquiv_add hJ (coeFn_sliceEquiv_diracOperator h hs hcl hJ)

/-- **Evolution operators are Fredholm** if the terms of order zero converge in both directions and
the operators with the limits are bounded below on paths. -/
theorem IsParallelSymbol.isFredholm_evolution [Nonempty N] (h : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {B₀ B₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hB₀ : Tendsto B atBot (𝓝 B₀)) (hB₁ : Tendsto B atTop (𝓝 B₁)) {c : ℝ} (hc : 0 < c)
    (h₀ : IsHyperbolic h.operator B₀ c) (h₁ : IsHyperbolic h.operator B₁ c) :
    IsFredholm (F.evolution β B) := by
  rw [evolution_eq]
  refine F.exists_isCurvatureBound_cylinder.elim fun K hK =>
    (exists_forall_norm_sub_le_of_tendsto hB₀ hB₁ (half_pos hc)).elim fun R hR => ?_
  exact (h.cylinder.isFredholm (isDiracSymbol_cylinderSymbol hs hcl) hK (isExhaustion_sqrt T) hK
    isLayered_sliceTerm (fun J u hJ hu hs' => (le_inv_mul_iff₀ (half_pos hc)).2
      (mul_norm_jetValue_le h hs hcl hc h₀ h₁ hR.1 hR.2.1 hR.2.2 hJ hu
        (eq_zero_of_tsupport_subset hs'))) fun J u hJ hu hs' => (le_inv_mul_iff₀ (half_pos hc)).2
          (mul_norm_jetValue_le_adjoint h hs hc h₀ h₁ hR.1 hR.2.1 hR.2.2 hJ hu
            (eq_zero_of_tsupport_subset hs'))).1

/-- The lower bound for a term which does not depend on the time. -/
private theorem mul_norm_jetValue_le_of_const {D : End ℝ (SmoothSection F)}
    {B₀ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {c : ℝ} (hc : 0 ≤ c)
    (h₀ : IsHyperbolic D B₀ c) {J : F.cylinder.jets} {u : ℝ × N → V} (hJ : F.cylinder.IsJet J.1 u)
    (hu : HasCompactSupport u) (hD : Continuous fun t => D (hJ.isSmooth.path t))
    {f : Lp V 2 T.cylinder.volume}
    (hf : F.sliceEquiv f =ᵐ[volume] fun t => ((hJ.isSmooth.cylinder_deriv_zero.path t +
      D (hJ.isSmooth.path t) : SmoothSection F) : Completion (SmoothSection F)) +
        B₀ (hJ.isSmooth.path t)) : c * ‖F.cylinder.jetValue J‖ ≤ ‖f‖ := by
  obtain ⟨Q, Q', a, b, h⟩ := h₀
  have hQ {Q : End ℝ (SmoothSection F)}
      {A : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
      (h : ∀ v : SmoothSection F, A v = Q v) :
      Continuous fun t => (D + Q) (hJ.isSmooth.path t) :=
    hD.add ((Completion.isUniformInducing_coe _).isInducing.continuous_iff.2
      ((A.continuous.comp ((Completion.continuous_coe _).comp hJ.isSmooth.continuous_path)).congr
        fun t => h _))
  have h1 := h.mul_integral_norm_sq_le hJ.isSmooth.hasDerivAt_path
    hJ.isSmooth.cylinder_deriv_zero.continuous_path (hQ a) (hQ b)
    (hJ.isSmooth.hasCompactSupport_path hu)
  have h2 := PropertyP.norm_sq_eq_integral (hJ.isSmooth.coeFn_sliceEquiv hJ.fst_ae_eq)
  have h3 := PropertyP.norm_sq_eq_integral hf
  rw [F.sliceEquiv.norm_map] at h2 h3
  simp only [Completion.norm_coe, a, ← Completion.coe_add, add_assoc] at h2 h3
  refine (pow_le_pow_iff_left₀ (mul_nonneg hc (norm_nonneg _)) (norm_nonneg f) two_ne_zero).1 ?_
  exact (mul_pow _ _ _).trans_le ((congrArg (c ^ 2 * ·) h2).trans_le (h1.trans_eq h3.symm))

/-- **Evolution operators which do not depend on the time** are isomorphisms if they are bounded
below on paths. -/
theorem IsParallelSymbol.isInvertible_evolution [Nonempty N] (h : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {B₀ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {c : ℝ} (hc : 0 < c)
    (h₀ : IsHyperbolic h.operator B₀ c) : (F.evolution β (.const ℝ B₀)).IsInvertible := by
  rw [evolution_eq]
  obtain ⟨K, hK⟩ := F.exists_isCurvatureBound_cylinder
  have h1 (J : F.cylinder.jets) (u : ℝ × N → V) (hJ : F.cylinder.IsJet J.1 u)
      (hu : HasCompactSupport u) : c * ‖F.cylinder.jetValue J‖ ≤
        ‖F.cylinder.diracOperator (cylinderSymbol β) (F.sliceTerm (.const ℝ B₀)) J‖ := by
    rw [MetricBundle.diracOperator_eq_add]
    exact mul_norm_jetValue_le_of_const hc.le h₀ hJ hu
      (h.isSmooth_operator_path hJ.isSmooth).continuous_path
        (coeFn_sliceEquiv_add hJ (coeFn_sliceEquiv_diracOperator h hs hcl hJ))
  have h2 (J : F.cylinder.jets) (u : ℝ × N → V) (hJ : F.cylinder.IsJet J.1 u)
      (hu : HasCompactSupport u) : c * ‖F.cylinder.jetValue J‖ ≤
        ‖F.cylinder.formalAdjoint (cylinderSymbol β) (F.sliceTerm (.const ℝ B₀)) J‖ := by
    rw [← norm_neg (F.cylinder.formalAdjoint _ _ J), neg_formalAdjoint_eq]
    exact mul_norm_jetValue_le_of_const hc.le h₀.neg_adjoint hJ hu
      (h.isSmooth_operator_path hJ.isSmooth).neg.continuous_path
        (coeFn_sliceEquiv_add hJ (coeFn_sliceEquiv_formalAdjoint h hs hJ))
  exact MetricBundle.isInvertible_diracOperator (h.cylinder.isFredholm
    (isDiracSymbol_cylinderSymbol hs hcl) hK (isExhaustion_sqrt T) hK isLayered_sliceTerm (R := 0)
    (fun J u hJ hu _ => (le_inv_mul_iff₀ hc).2 (h1 J u hJ hu)) fun J u hJ hu _ =>
      (le_inv_mul_iff₀ hc).2 (h2 J u hJ hu)) hc h1 h2

end FurtherProofs.Orbifold
