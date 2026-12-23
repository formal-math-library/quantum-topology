/-
Unique continuation from an open set for systems of Dirac type on framed manifolds.
-/
import Canon.Lemmas.Analysis.DiracUniqueContinuation.Continuation
import Canon.Lemmas.Manifold.Divergence.ChartDensity
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.DiracSymbol
import Mathlib.Analysis.Convex.PathConnected

/-!
# Unique continuation on framed manifolds

On a connected open set of a manifold with frame `e` a twice continuously differentiable map `u`
with `‖∑ i, γ i (e i u)‖ ≤ f ‖u‖`, where `γ` is a symbol of Dirac type and `f` is continuous, which
vanishes near one point vanishes.

## Main results

* `FurtherProofs.PropertyP.IsDiracSymbol.norm_sum_smul_sq`: the symbol multiplies norms by the
  norm of the covector.
* `FurtherProofs.PropertyP.IsDiracSymbol.eqOn_zero_of_norm_sum_le`,
  `FurtherProofs.PropertyP.IsDiracSymbol.eqOn_zero_of_sum_add_eq_zero`: unique continuation.
-/

open Set Filter Topology Module Manifold Metric
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {γ : ι → V →L[ℝ] W}

/-- The symbol at a covector multiplies all norms by the norm of the covector. -/
theorem IsDiracSymbol.norm_sum_smul_sq (h : IsDiracSymbol γ) (c : ι → ℝ) (v : V) :
    ‖∑ i, c i • γ i v‖ ^ 2 = (∑ i, c i ^ 2) * ‖v‖ ^ 2 := by
  have h1 : ‖∑ i, c i • γ i v‖ ^ 2 = ∑ i, ∑ j, c i * c j * ⟪γ i v, γ j v⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  have h2 : ∑ i, ∑ j, c i * c j * ⟪γ i v, γ j v⟫ = ∑ i, ∑ j, c i * c j * ⟪γ j v, γ i v⟫ :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [real_inner_comm]
  have h3 : ∑ i, ∑ j, c i * c j * ⟪γ i v, γ j v⟫ + ∑ i, ∑ j, c i * c j * ⟪γ j v, γ i v⟫ =
      2 * ((∑ i, c i ^ 2) * ‖v‖ ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    simp only [← mul_add, h.inner_add_inner, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, real_inner_self_eq_norm_sq]
    ring
  linarith

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {e : ι → (x : M) → TangentSpace I x}

/-- **Unique continuation.**  On a connected open set of a framed manifold a solution of
`‖∑ i, γ i (e i u)‖ ≤ f ‖u‖` which vanishes near one point vanishes. -/
theorem IsDiracSymbol.eqOn_zero_of_norm_sum_le [Nonempty ι] (hγ : IsDiracSymbol γ)
    (he : IsLocalFrameOn I E ∞ e univ) {U : Set M} (hU : IsOpen U) (hUc : IsPreconnected U)
    {u : M → V} (hu : ContMDiffOn I 𝓘(ℝ, V) 2 u U) {f : M → ℝ} (hf : ContinuousOn f U)
    (hle : ∀ x ∈ U, ‖∑ i, γ i (frameDeriv e i u x)‖ ≤ f x * ‖u x‖) {x₀ : M} (hx₀ : x₀ ∈ U)
    (h0 : ∀ᶠ x in 𝓝 x₀, u x = 0) : EqOn u 0 U := by
  set Z : Set M := {x | ∀ᶠ y in 𝓝 x, u y = 0}
  suffices hZ : U ⊆ Z from fun x hx => (hZ hx : ∀ᶠ y in 𝓝 x, u y = 0).self_of_nhds
  refine hUc.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨x₀, hx₀, h0⟩ ?_
  rintro p ⟨hp, hpU⟩
  set φ := extChartAt I p
  have hs := mem_extChartAt_source (I := I) p
  have hT := isOpen_extChartAt_target_of_boundaryless (I := I) p
  obtain ⟨b, -⟩ := exists_basis_chartVectorField he p (φ.map_source hs)
  obtain ⟨L⟩ : Nonempty (E ≃L[ℝ] EuclideanSpace ℝ ι) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
      (by rw [finrank_eq_card_basis b, finrank_euclideanSpace])
  have hTU : IsOpen (φ.target ∩ φ.symm ⁻¹' U) :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage hT hU
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hTU.preimage L.symm.continuous) (L (φ p))
    (by
      show L.symm (L (φ p)) ∈ φ.target ∩ φ.symm ⁻¹' U
      rw [L.symm_apply_apply]
      exact ⟨φ.map_source hs, by rw [mem_preimage, φ.left_inv hs]; exact hpU⟩)
  set B := ball (L (φ p)) r
  -- the fields and the system in the coordinates
  set c : ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun j y =>
    L (chartVectorField (e j) p (L.symm y))
  have hc : ∀ j, ContDiffOn ℝ 1 (c j) B := fun j =>
    (L.contDiff.comp_contDiffOn ((contDiffOn_chartVectorField
      (contMDiff_totalSpace_of_isLocalFrameOn he j) p).comp L.symm.contDiff.contDiffOn
        fun y hy => (hball hy).1)).of_le (by simp)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set σ : ι → V →L[ℝ] V := fun j => ContinuousLinearMap.adjoint (γ i₀) ∘L γ j
  have hσ : ∀ w, ‖ContinuousLinearMap.adjoint (γ i₀) w‖ = ‖w‖ := fun w => by
    rw [← hγ.norm_map i₀, hγ.apply_adjoint_apply]
  set β : ι → EuclideanSpace ℝ ι → V →L[ℝ] V := fun i y => ∑ j, c j y i • σ j
  have hβ : DiracUniqueContinuation.IsDiracType β B := by
    refine ⟨fun i => ContDiffOn.sum fun j _ => ?_, fun y hy ξ hξ => ?_⟩
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn (hc j)).smul contDiffOn_const
    · set η : ι → ℝ := fun j => ∑ i, ξ i * c j y i
      have hη : η ≠ 0 := fun h => by
        obtain ⟨b', hb', -⟩ := exists_basis_chartVectorField he p (hball hy).1
        set ξ' : EuclideanSpace ℝ ι := WithLp.toLp 2 ξ
        have hz : (innerSL ℝ ξ' ∘L (L : E →L[ℝ] EuclideanSpace ℝ ι)).toLinearMap = 0 :=
          b'.ext fun j => by
            have h1 := congrFun h j
            simp only [Pi.zero_apply, η, c] at h1
            simp [hb' j, ξ', PiLp.inner_apply, mul_comm, ← h1]
        have h2 := LinearMap.congr_fun hz (L.symm ξ')
        simp at h2
        exact hξ (by simpa [ξ'] using congrArg WithLp.ofLp h2)
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hη
      have hpos : 0 < ∑ j, η j ^ 2 := Finset.sum_pos' (fun j _ => sq_nonneg _)
        ⟨k, Finset.mem_univ k, sq_pos_iff.2 hk⟩
      refine ⟨√(∑ j, η j ^ 2), Real.sqrt_pos.2 hpos, fun v => ?_⟩
      have h1 : DiracUniqueContinuation.symbol β ξ y v =
          ContinuousLinearMap.adjoint (γ i₀) (∑ j, η j • γ j v) := by
        simp only [DiracUniqueContinuation.symbol_apply, β, σ, η, map_sum, map_smul,
          _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, Finset.smul_sum,
          smul_smul, Finset.sum_smul]
        exact Finset.sum_comm
      rw [h1, hσ, ← Real.sqrt_sq (norm_nonneg (∑ j, η j • γ j v)), hγ.norm_sum_smul_sq,
        Real.sqrt_mul hpos.le, Real.sqrt_sq (norm_nonneg v)]
  set w : EuclideanSpace ℝ ι → V := (u ∘ φ.symm) ∘ L.symm
  have hw : ContDiffOn ℝ 2 w B :=
    (contMDiffOn_iff_contDiffOn.1 (hu.comp (((contMDiffOn_extChartAt_symm (n := ∞) p).of_le
      (WithTop.coe_le_coe.2 le_top)).mono inter_subset_left) inter_subset_right)).comp
      L.symm.contDiff.contDiffOn hball
  have hsum : ∀ y ∈ B, ∑ i, β i y (DiracUniqueContinuation.dirDeriv
      (fun i => EuclideanSpace.basisFun ι ℝ i) w i y) =
      ContinuousLinearMap.adjoint (γ i₀)
        (∑ j, γ j (frameDeriv e j u (φ.symm (L.symm y)))) := fun y hy => by
    have hd : ∀ j, frameDeriv e j u (φ.symm (L.symm y)) = fderiv ℝ w y (c j y) := fun j => by
      simp only [w, L.symm.comp_right_fderiv, ContinuousLinearMap.comp_apply, c,
        ContinuousLinearEquiv.coe_coe, L.symm_apply_apply]
      exact (fderiv_comp_extChartAt_symm_chartVectorField (e j) p (hball hy).1
        ((hu.contMDiffAt (hU.mem_nhds (hball hy).2)).mdifferentiableAt (by simp))).symm
    have hexp : ∀ j, c j y = ∑ i, c j y i • EuclideanSpace.basisFun ι ℝ i := fun j => by
      conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr (c j y)]
      simp
    simp only [hd, β, σ, DiracUniqueContinuation.dirDeriv, map_sum, _root_.sum_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [hexp j]
    simp only [map_sum, map_smul]
  have hfB : ContinuousOn (fun y => f (φ.symm (L.symm y))) B :=
    hf.comp ((continuousOn_extChartAt_symm p).comp L.symm.continuous.continuousOn
      fun y hy => (hball hy).1) fun y hy => (hball hy).2
  have hN : φ.source ∩ (fun x => L (φ x)) ⁻¹' B ∈ 𝓝 p :=
    inter_mem (extChartAt_source_mem_nhds p)
      ((L.continuous.continuousAt.comp (continuousAt_extChartAt (I := I) p)).preimage_mem_nhds
        (ball_mem_nhds _ hr))
  obtain ⟨q, ⟨hqs, hqB⟩, hqZ⟩ := mem_closure_iff_nhds.1 hp _ hN
  have hq0 : ∀ᶠ y in 𝓝 (L (φ q)), w y = 0 := by
    have hcont : ContinuousAt (fun y => φ.symm (L.symm y)) (L (φ q)) :=
      ((continuousOn_extChartAt_symm p).continuousAt
        (hT.mem_nhds (φ.map_source hqs))).comp_of_eq L.symm.continuous.continuousAt (by simp)
    exact hcont.eventually (p := fun x => u x = 0)
      (by simpa [φ.left_inv hqs] using (show ∀ᶠ y in 𝓝 q, u y = 0 from hqZ))
  have hzero := DiracUniqueContinuation.eqOn_zero (e := fun i => EuclideanSpace.basisFun ι ℝ i) hβ
    (by rw [← OrthonormalBasis.coe_toBasis]
        exact (EuclideanSpace.basisFun ι ℝ).toBasis.span_eq) isOpen_ball
    (convex_ball _ _).isPreconnected hw hfB
    (fun y hy => by rw [hsum y hy, hσ]; exact hle _ (hball hy).2) hqB hq0
  filter_upwards [hN] with x hx
  simpa [w, φ.left_inv hx.1] using hzero hx.2

/-- **Unique continuation for equations.**  On a connected open set of a framed manifold a solution
of `∑ i, γ i (e i u) + B u = 0` with a continuous potential `B` which vanishes near one point
vanishes. -/
theorem IsDiracSymbol.eqOn_zero_of_sum_add_eq_zero [Nonempty ι] (hγ : IsDiracSymbol γ)
    (he : IsLocalFrameOn I E ∞ e univ) {U : Set M} (hU : IsOpen U) (hUc : IsPreconnected U)
    {u : M → V} (hu : ContMDiffOn I 𝓘(ℝ, V) 2 u U) {B : M → V →L[ℝ] W} (hB : ContinuousOn B U)
    (h : ∀ x ∈ U, ∑ i, γ i (frameDeriv e i u x) + B x (u x) = 0) {x₀ : M} (hx₀ : x₀ ∈ U)
    (h0 : ∀ᶠ x in 𝓝 x₀, u x = 0) : EqOn u 0 U :=
  hγ.eqOn_zero_of_norm_sum_le he hU hUc hu (f := fun x => ‖B x‖) hB.norm
    (fun x hx => by
      rw [eq_neg_of_add_eq_zero_left (h x hx), norm_neg]
      exact (B x).le_opNorm (u x)) hx₀ h0

end FurtherProofs.PropertyP
