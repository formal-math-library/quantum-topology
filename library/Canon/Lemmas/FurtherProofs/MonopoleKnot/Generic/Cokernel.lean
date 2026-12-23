/-
The cokernel of the linearised Seiberg-Witten equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProdParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.AdjointPair
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.ParallelMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Detection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.GaugeDirection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.GaugePart

/-!
# Self-dual forms detect the cokernel

An element of the cokernel of the linearised Seiberg-Witten equations consists of a function, a
self-dual form and a negative spinor.  Its function is orthogonal to the gauge directions, its
spinor to the forms.  So it vanishes in an open set, where the spinor of the monopole is not zero,
if it is orthogonal to the self-dual forms with compact support there.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.IsLinearisedOn`: linearised equations with perturbations
  that vanish on a set.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.ae_fst_succ_eq_zero`: forms detect the self-dual form.
* `FurtherProofs.MonopoleKnot.SpincBundle.IsLinearisedOn.ae_fst_zero_eq_zero`: the function is
  zero.
* `FurtherProofs.MonopoleKnot.SpincBundle.IsLinearisedOn.ae_eq_zero`: self-dual forms detect the
  cokernel.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- The function of a triple of a function, a self-dual form and a spinor. -/
private def headPart : PairSpace →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 ∘L fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]

private theorem isParallel_headPart (S : SpincBundle T) :
    IsParallel S.targets (MetricBundle.trivial T ℝ) headPart :=
  (MetricBundle.trivial T ℝ).isParallel_values_proj.comp isParallel_fstL

/-- The self-dual form of a triple. -/
private def dualPart : PairSpace →L[ℝ] PairSpace :=
  ContinuousLinearMap.adjoint (fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]) ∘L fstL 2 ℝ _ _ -
    ContinuousLinearMap.adjoint headPart ∘L headPart

private theorem inner_dualPart (p q : PairSpace) :
    ⟪dualPart p, q⟫ = ∑ i : Fin 3, ⟪p.fst i.succ, q.fst i.succ⟫ := by
  have h : dualPart p = ContinuousLinearMap.adjoint (fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ])
    p.fst - ContinuousLinearMap.adjoint headPart (p.fst 0) := rfl
  rw [h, inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, Fin.sum_univ_succ]
  exact add_sub_cancel_left _ _

private theorem dualPart_apply (p : PairSpace) :
    dualPart p = toLp 2 (toLp 2 (Fin.cons 0 fun i => p.fst i.succ), 0) :=
  ext_inner_right ℝ fun q => by
    rw [inner_dualPart, WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_succ (n := 3)]
    simp

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The linearised equations at the solution `u` with perturbations which vanish on `U`: the part of
order zero is the product with `u` on `U`, and in gauge directions only the gauge fixing is left. -/
structure SpincBundle.IsLinearisedOn (S : SpincBundle T) (u : M → PairSpace)
    (B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume) (U : Set M) : Prop where
  coeFn_of_support (f : Lp PairSpace 2 T.volume) : (∀ᵐ x ∂T.volume, x ∉ U → f x = 0) →
    B f =ᵐ[T.volume] fun x => pairProduct (u x) (f x)
  coeFn_gaugeDirection (ξ : M → ℝ) (J : S.pairs.jets) : ContMDiff I 𝓘(ℝ) ∞ ξ →
    HasCompactSupport ξ → S.pairs.IsJet J.1 (gaugeDirection T ξ u) →
      S.pairs.diracOperator pairSymbol B J =ᵐ[T.volume] fun x => toLp 2 (toLp 2 (Fin.cons
        (‖(u x).snd‖ ^ 2 * ξ x - (MetricBundle.trivial T ℝ).divergence
          ((MetricBundle.trivial T ℝ).gradient ξ) x) 0), 0)

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {S : SpincBundle T}
  {u : M → PairSpace} {U : Set M} {B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume}

omit [SigmaCompactSpace M] in
/-- The function in the cokernel is orthogonal to the gauge directions. -/
private theorem exists_headPart (h : S.IsLinearisedOn u B U) (hu : S.pairs.IsSmooth u)
    {K : S.targets.jets}
    (hK : ∀ J, ⟪S.targets.jetValue K, S.pairs.diracOperator pairSymbol B J⟫ = 0) :
    ∃ J : (MetricBundle.trivial T ℝ).jets, ((MetricBundle.trivial T ℝ).jetValue J =ᵐ[T.volume]
      fun x => headPart (S.targets.jetValue K x)) ∧ ∀ ξ, (MetricBundle.trivial T ℝ).IsSmooth ξ →
        HasCompactSupport ξ → ∫ x, ⟪(MetricBundle.trivial T ℝ).jetValue J x,
          ‖(u x).snd‖ ^ 2 • ξ x - (MetricBundle.trivial T ℝ).divergence
            ((MetricBundle.trivial T ℝ).gradient ξ) x⟫ ∂T.volume = 0 := by
  obtain ⟨Φ, -, -, hΦ⟩ := (isParallel_headPart S).isJetField.exists_jetMap
  refine ⟨Φ K, hΦ K, fun ξ hξ hc => ?_⟩
  have hξ' := MetricBundle.isSmooth_trivial.1 hξ
  obtain ⟨J, hJ⟩ := (isSmooth_gaugeDirection (S := S) hξ' hu).exists_isJet
    (hasCompactSupport_gaugeDirection hc)
  rw [← hK J, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hΦ K, h.coeFn_gaugeDirection ξ J hξ' hc hJ] with x h2 h3
  rw [h2, h3, WithLp.prod_inner_apply, PiLp.inner_apply]
  simp [Fin.sum_univ_succ, headPart]

/-- **The gauge directions detect the function.** -/
private theorem ae_headPart_eq_zero (h : S.IsLinearisedOn u B U) (hu : S.pairs.IsSmooth u) {C : ℝ}
    (hC : ∀ x, ‖(u x).snd‖ ≤ C) {K : S.targets.jets}
    (hK : ∀ J, ⟪S.targets.jetValue K, S.pairs.diracOperator pairSymbol B J⟫ = 0) :
    ∀ᵐ x ∂T.volume, (u x).snd ≠ 0 → headPart (S.targets.jetValue K x) = 0 := by
  obtain ⟨J, hJ, hJ'⟩ := exists_headPart h hu hK
  filter_upwards [hJ, (MetricBundle.jetGradient_eq_zero_of_integral
    ((MetricBundle.isSmooth_prod.1 hu).2.continuous_norm.pow 2) (fun x => sq_nonneg _)
      (fun x => pow_le_pow_left₀ (norm_nonneg _) (hC x) 2) hJ').2] with x h2 h3 h4
  exact h2.symm.trans (h3 (pow_ne_zero 2 (norm_ne_zero_iff.2 h4)))

/-- **Self-dual forms with compact support detect the self-dual form.** -/
theorem SpincBundle.ae_fst_succ_eq_zero (hU : IsOpen U) {w : Lp PairSpace 2 T.volume}
    (hη : ∀ η : M → PairSpace, S.targets.IsSmooth η → HasCompactSupport η → tsupport η ⊆ U →
      (∀ x, (η x).fst 0 = 0 ∧ (η x).snd = 0) → ∫ x, ⟪w x, η x⟫ ∂T.volume = 0) :
    ∀ᵐ x ∂T.volume, x ∈ U → ∀ i : Fin 3, (w x).fst i.succ = 0 := by
  have h0 : IsParallel S.targets S.targets dualPart :=
    (isParallel_fstL.adjoint.comp isParallel_fstL).sub
      ((isParallel_headPart S).adjoint.comp (isParallel_headPart S))
  have h1 := MetricBundle.ae_eq_zero_of_integral_inner (F := S.targets)
    (f := fun x => dualPart (w x)) hU
    (((dualPart.comp_memLp' (Lp.memLp w)).locallyIntegrable one_le_two).locallyIntegrableOn _)
    fun b hb hc hbU => ?_
  · filter_upwards [h1] with x hx hxU i
    have h2 := hx hxU
    rw [dualPart_apply] at h2
    exact congrArg (fun p : PairSpace => p.fst i.succ) h2
  · refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (hη (fun x => dualPart (b x))
      (h0.isSmooth hb) (hc.comp_left (map_zero dualPart))
      ((tsupport_comp_subset (map_zero dualPart) b).trans hbU) fun x => ?_)
    · show ⟪dualPart (w x), b x⟫ = ⟪w x, dualPart (b x)⟫
      rw [inner_dualPart, real_inner_comm, inner_dualPart]
      exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _
    · rw [dualPart_apply]
      exact ⟨rfl, rfl⟩

/-- **Forms detect the spinor** where the first part vanishes. -/
private theorem ae_snd_eq_zero (h : S.IsLinearisedOn u B U) (hu : S.pairs.IsSmooth u)
    (hU : IsOpen U) {w : Lp PairSpace 2 T.volume}
    (hw : ∀ J, ⟪w, S.pairs.diracOperator pairSymbol B J⟫ = 0)
    (h0 : ∀ᵐ x ∂T.volume, x ∈ U → (u x).snd ≠ 0 → (w x).fst = 0) :
    ∀ᵐ x ∂T.volume, x ∈ U → (u x).snd ≠ 0 → (w x).snd = 0 := by
  have hφ := (MetricBundle.isSmooth_prod.1 hu).2
  set V := U ∩ {x | ‖(u x).snd‖ ≠ 0}
  have hV : IsOpen V := hU.inter (isOpen_ne_fun hφ.continuous_norm continuous_const)
  have hw2 : MemLp (fun x => (w x).snd) 2 T.volume :=
    (sndL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).comp_memLp' (Lp.memLp w)
  have h1 := SpincBundle.ae_eq_zero_of_integral_clifford (ψ := fun x => (w x).snd) hφ hV
    ((hw2.locallyIntegrable one_le_two).locallyIntegrableOn _) fun b hb hc hbV => ?_
  · filter_upwards [h1] with x h2 h3 h4
    exact h2 ⟨h3, norm_ne_zero_iff.2 h4⟩ h4
  · set v : M → PairSpace := fun x => toLp 2 (b x, 0)
    have hvs : S.pairs.IsSmooth v := MetricBundle.isSmooth_prod.2 ⟨hb, MetricBundle.isSmooth_zero⟩
    have hv0 (x : M) (hx : b x = 0) : v x = 0 := congrArg (fun p => toLp 2 (p, (0 : ℍ[ℝ]))) hx
    have hvc : HasCompactSupport v := hc.mono fun x hx h => hx (hv0 x h)
    obtain ⟨J, hJ⟩ := hvs.exists_isJet hvc
    rw [← hw J, L2.inner_def, MetricBundle.diracOperator_eq_add]
    have hB := h.coeFn_of_support (S.pairs.jetValue J) (hJ.fst_ae_eq.mono fun x hx hxU =>
      hx.trans (hv0 x (image_eq_zero_of_notMem_tsupport fun h => hxU (hbV h).1)))
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (S.pairs.diracOperator pairSymbol 0 J) (B (S.pairs.jetValue J)),
      hJ.coeFn_diracOperator pairSymbol, hB, hJ.fst_ae_eq, h0] with x h2 h3 h4 h5 h6
    have h7 : (S.pairs.diracOperator pairSymbol 0 J + B (S.pairs.jetValue J)) x =
        S.linearisation u v x := by
      rw [h2, Pi.add_apply, h3, h4]
      exact congrArg (fun p => _ + pairProduct (u x) p) h5
    have h8 (k : Fin 4) : S.plus.deriv k (fun _ => 0) x = 0 :=
      MetricBundle.deriv_eq_zero_of_notMem_tsupport k (by simp [tsupport])
    have h9 : ⟪(w x).fst, ∑ k, valueSymbol ℝ k ((MetricBundle.trivial T ℝ).forms.deriv k b x) +
        spinorPairing (u x).snd 0⟫ = 0 := by
      by_cases hx : x ∈ V
      · rw [h6 hx.1 (norm_ne_zero_iff.1 hx.2), inner_zero_left]
      · simp [MetricBundle.deriv_eq_zero_of_notMem_tsupport _ fun h => hx (hbV h)]
    rw [h7, SpincBundle.linearisation_eq (hvs.isDiffAt x), WithLp.prod_inner_apply]
    refine Eq.trans ?_ (congrArg (· + _) h9).symm
    simp [v, h8]

/-- **The function in the cokernel is zero** if the spinor is not zero on any component. -/
theorem SpincBundle.IsLinearisedOn.ae_fst_zero_eq_zero (h : S.IsLinearisedOn u B U)
    (hu : S.pairs.IsSmooth u) {C : ℝ} (hC : ∀ x, ‖(u x).snd‖ ≤ C)
    (hM : ∀ V : Set M, IsClopen V → V.Nonempty → ∃ x ∈ V, (u x).snd ≠ 0)
    {τ : M → ℝ} (hτ : PropertyP.IsExhaustion T.frame τ) {N : ℝ}
    (hN : S.targets.IsCurvatureBound N) {w : Lp PairSpace 2 T.volume}
    (hw : ∀ J, ⟪w, S.pairs.diracOperator pairSymbol B J⟫ = 0) :
    ∀ᵐ x ∂T.volume, (w x).fst 0 = 0 := by
  obtain ⟨K, rfl, -⟩ := S.isParallelSymbol_pairSymbol.exists_jet_of_weakSolution
    isDiracSymbol_pairSymbol hτ hN (q := 0) fun J => (hw J).trans (inner_zero_left _).symm
  obtain ⟨J, hJ, hJ'⟩ := exists_headPart h hu hw
  have h1 := MetricBundle.jetValue_eq_zero_of_integral
    ((MetricBundle.isSmooth_prod.1 hu).2.continuous_norm.pow 2) (fun x => sq_nonneg _)
      (fun x => pow_le_pow_left₀ (norm_nonneg _) (hC x) 2) (fun V hV hne => (hM V hV hne).imp
        fun x hx => ⟨hx.1, pow_ne_zero 2 (norm_ne_zero_iff.2 hx.2)⟩) hJ'
  filter_upwards [hJ, (h1 ▸ Lp.coeFn_zero ℝ 2 T.volume :
    (MetricBundle.trivial T ℝ).jetValue J =ᵐ[T.volume] 0)] with x h2 h3
  exact h2.symm.trans h3

/-- **Self-dual forms detect the cokernel** where the spinor is not zero. -/
theorem SpincBundle.IsLinearisedOn.ae_eq_zero (h : S.IsLinearisedOn u B U)
    (hu : S.pairs.IsSmooth u) {C : ℝ} (hC : ∀ x, ‖(u x).snd‖ ≤ C) {τ : M → ℝ}
    (hτ : PropertyP.IsExhaustion T.frame τ) {N : ℝ} (hN : S.targets.IsCurvatureBound N)
    (hU : IsOpen U) {w : Lp PairSpace 2 T.volume}
    (hw : ∀ J, ⟪w, S.pairs.diracOperator pairSymbol B J⟫ = 0)
    (hη : ∀ η : M → PairSpace, S.targets.IsSmooth η → HasCompactSupport η → tsupport η ⊆ U →
      (∀ x, (η x).fst 0 = 0 ∧ (η x).snd = 0) → ∫ x, ⟪w x, η x⟫ ∂T.volume = 0) :
    ∀ᵐ x ∂T.volume, x ∈ U → (u x).snd ≠ 0 → w x = 0 := by
  obtain ⟨K, rfl, -⟩ := S.isParallelSymbol_pairSymbol.exists_jet_of_weakSolution
    isDiracSymbol_pairSymbol hτ hN (q := 0) fun J => (hw J).trans (inner_zero_left _).symm
  have h1 : ∀ᵐ x ∂T.volume, x ∈ U → (u x).snd ≠ 0 → (S.targets.jetValue K x).fst = 0 := by
    filter_upwards [ae_headPart_eq_zero h hu hC hw, SpincBundle.ae_fst_succ_eq_zero hU hη]
      with x h1 h2 hx h0
    ext i
    exact Fin.cases (h1 h0) (h2 hx) i
  filter_upwards [h1, ae_snd_eq_zero h hu hU hw h1] with x h1 h2 hx h0
  exact ofLp_injective 2 (Prod.ext (h1 hx h0) (h2 hx h0))

end FurtherProofs.MonopoleKnot
