/-
The linearised operator of a regular trajectory between non-degenerate points is onto.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PathOperatorTerm
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PathTerms
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SectionCokernel
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SectionsIndex
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.AdjointKernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EigenBasis
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FlowLinePaths
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.GaugeRow

/-!
# The linearised operator of a regular trajectory

Along a trajectory the Hessians converge exponentially to those of its ends, and against the
extended Hessian at a fixed connection those at the ends have eigenbases, with gaps around zero
where they are injective.  A functional killing all right hand sides of bounded solutions is then
the pairing with a decaying solution of the adjoint equation.  Its reversal in time is a smooth
section, orthogonal to the range of the linearised operator, so zero where the trajectory is
regular: the linearised operator is onto the decaying sections.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_hessianEnd_sub_le_of_ends`,
  `FarTopology.InstantonClosed.Cylinder.exists_hessianEnd_sub_le_of_isFlowLine`: the convergence.
* `FarTopology.InstantonClosed.Cylinder.exists_endBasis_hessian`: the ends.
* `FarTopology.InstantonClosed.Cylinder.exists_isEndGap_hessian`: their gaps around zero.
* `FarTopology.InstantonClosed.Cylinder.exists_linearizedData`: the linearised equation.
* `FarTopology.InstantonClosed.Cylinder.rightHandSides_eq_top_of_isRegular`: every bounded right
  hand side has a bounded solution.
* `FarTopology.InstantonClosed.Cylinder.exists_linearizedOperator_eq`: onto decaying sections.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} [ConnectedSpace M]

variable {P : PerturbationFamily e} {π : P.Element} {α β : Form M} {A : ℝ → Form M}

/-- **The Hessians along a path with ends converge exponentially** to those of the ends, as paths
of order zero against any fixed connection. -/
theorem exists_hessianEnd_sub_le_of_ends {A₀ : Form M} (hA₀ : IsConnection A₀)
    (hA : ∀ t, IsConnection (A t)) (hs : IsSmoothPath A)
    (hem : IsExpSmall e (Iic 0) fun t => (0, A t - α))
    (hep : IsExpSmall e (Ici 0) fun t => (0, A t - β)) (hα : IsConnection α)
    (hβ : IsConnection β) :
    (∃ B, IsZeroOrderPath hA₀ (fun t => hessianEnd P π (hA t) - hessianEnd P π hA₀) B) ∧
      ∃ κ > 0, ∃ C, 0 ≤ C ∧ (∀ t, 0 ≤ t → ∀ u : PairFields e,
          ‖hessianEnd P π (hA t) u - hessianEnd P π hβ u‖ ≤ C * Real.exp (-κ * t) * ‖u‖) ∧
        ∀ t, t ≤ 0 → ∀ u : PairFields e,
          ‖hessianEnd P π (hA t) u - hessianEnd P π hα u‖ ≤ C * Real.exp (κ * t) * ‖u‖ := by
  obtain ⟨B, hB, hBext, hw⟩ := exists_pathTerms P π hA₀ hA
    (isBddPairPath_sub_of_ends hA hs hem hep hα hβ hA₀)
  refine ⟨⟨B, hB⟩, ?_⟩
  obtain ⟨δ, hδ, hm, hp⟩ := exists_weight_sub_of_ends hA hs hem hep hα hβ
  obtain ⟨⟨Cm, hCm⟩, -⟩ := hw α hα _ _
    (fun t => ((contDiff_weightExponent (-δ) 0).differentiable (by simp) t).hasDerivAt)
    (isBddSmooth_deriv_weightExponent (-δ) 0) hm
  obtain ⟨⟨Cp, hCp⟩, -⟩ := hw β hβ _ _
    (fun t => ((contDiff_weightExponent 0 δ).differentiable (by simp) t).hasDerivAt)
    (isBddSmooth_deriv_weightExponent 0 δ) hp
  have key : ∀ {c : Form M} (hc : IsConnection c) {φ : ℝ → ℝ} {C : ℝ} (t : ℝ),
      ‖Real.exp (φ t) • (B t - (isJetBounded_hessianEnd_sub hA₀ P π hc).extension)‖ ≤ C →
      ∀ q ≤ φ t, ∀ u : PairFields e,
        ‖hessianEnd P π (hA t) u - hessianEnd P π hc u‖ ≤ |C| * Real.exp (-q) * ‖u‖ := by
    intro c hc φ C t hC q hq u
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp] at hC
    have h1 := (B t - (isJetBounded_hessianEnd_sub hA₀ P π hc).extension).le_opNorm
      (u : Completion (PairFields e))
    rw [sub_apply, hB.apply_coe, IsJetBounded.extension_coe, ← Completion.coe_sub,
      Completion.norm_coe, Completion.norm_coe, LinearMap.sub_apply, LinearMap.sub_apply,
      sub_sub_sub_cancel_right] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos q)]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hq) (norm_nonneg _)).trans
      (hC.trans (le_abs_self C))
  set C := max |Cm| |Cp| * Real.exp δ
  refine ⟨δ, hδ, C, by positivity, fun t ht u => ?_, fun t ht u => ?_⟩
  · have hq := abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := 0) (b := δ) ht)
    rw [abs_of_pos hδ] at hq
    refine (key hβ t (hCp t) (δ * t - δ) (by linarith) u).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [neg_sub, sub_eq_add_neg, Real.exp_add, ← mul_assoc, neg_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.exp_pos _).le) (Real.exp_pos _).le
  · have hq := abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := -δ) (b := 0) ht)
    rw [abs_neg, abs_of_pos hδ] at hq
    refine (key hα t (hCm t) (-δ * t - δ) (by linarith) u).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [neg_sub, sub_eq_add_neg, neg_mul, neg_neg, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.exp_pos _).le) (Real.exp_pos _).le

/-- **The Hessians along a trajectory converge exponentially** to those of the ends, as paths of
order zero against any fixed connection. -/
theorem exists_hessianEnd_sub_le_of_isFlowLine {A₀ : Form M} (hA₀ : IsConnection A₀)
    (h : IsFlowLine P π α β A) (hα : IsConnection α) (hβ : IsConnection β) :
    (∃ B, IsZeroOrderPath hA₀ (fun t => hessianEnd P π (h.1 t) - hessianEnd P π hA₀) B) ∧
      ∃ κ > 0, ∃ C, 0 ≤ C ∧ (∀ t, 0 ≤ t → ∀ u : PairFields e,
          ‖hessianEnd P π (h.1 t) u - hessianEnd P π hβ u‖ ≤ C * Real.exp (-κ * t) * ‖u‖) ∧
        ∀ t, t ≤ 0 → ∀ u : PairFields e,
          ‖hessianEnd P π (h.1 t) u - hessianEnd P π hα u‖ ≤ C * Real.exp (κ * t) * ‖u‖ :=
  exists_hessianEnd_sub_le_of_ends hA₀ h.1 h.2.1 h.2.2.2.1 h.2.2.2.2 hα hβ

variable (P π) in
omit [ConnectedSpace M] in
/-- **An end against the extended Hessian at a fixed connection.**  The Hessian at a connection has
an eigenbasis as a bounded symmetric term, without the eigenvalue zero where it is injective. -/
theorem exists_endBasis_hessian {A₀ c : Form M} (hA₀ : IsConnection A₀) (hc : IsConnection c)
    (hinj : Function.Injective (hessianEnd P π hc)) :
    ∃ Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      (∀ u : PairFields e, Bc u =
        ((extendedHessianEnd hA₀ u - hessianEnd P π hc u : PairFields e) :
          Completion (PairFields e))) ∧
      (∀ x y, ⟪Bc x, y⟫ = ⟪x, Bc y⟫) ∧
      ∃ (ι : Type) (b : HilbertBasis ι ℝ (Completion (PairFields e))) (ev : ι → PairFields e)
        (lam : ι → ℝ), (∀ k, toCompletion (ev k) = b k) ∧
          (∀ k, (-(toCompletion ∘ₗ extendedHessianEnd hA₀)) (ev k) + Bc (b k) = lam k • b k) ∧
          (∀ k, lam k ≠ 0) ∧ ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k| := by
  have hG := isJetBounded_gradientDerivEnd P π hA₀
  have hK : IsJetBounded (-(hessianEnd P π hc - hessianEnd P π hA₀ + gradientDerivEnd P π hA₀)) :=
    ((isJetBounded_hessianEnd_sub hA₀ P π hc).add hG).neg
  have hKu : ∀ u : PairFields e, hK.extension u =
      ((extendedHessianEnd hA₀ u - hessianEnd P π hc u : PairFields e) :
        Completion (PairFields e)) := fun u => by
    rw [IsJetBounded.extension_coe]
    congr 1
    simp only [hessianEnd, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sub_apply]
    abel
  have hs : (extendedHessianEnd hA₀ - hessianEnd P π hc : End ℝ (PairFields e)).IsSymmetric :=
    (isSymmetric_extendedHessianEnd hA₀).sub
      ((isSymmetric_extendedHessianEnd hc).add (isSymmetric_gradientDerivEnd P π hc))
  refine ⟨hK.extension, hKu, inner_extension (P := extendedHessianEnd hA₀ - hessianEnd P π hc)
    hKu hs, ?_⟩
  obtain ⟨ι, b, ev, lam, hb, heig, hfin⟩ :=
    exists_eigenBasis (solvableOperator_hessianEnd P π hc).toRegularOperator
  refine ⟨ι, b, ev, fun k => -lam k, hb, fun k => ?_, fun k h0 => ?_, fun N => by
    simpa using hfin N⟩
  · rw [← hb, hKu, LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply,
      ← Completion.coe_neg, ← Completion.coe_add, ← Completion.coe_smul]
    congr 1
    rw [heig, neg_smul]
    abel
  · refine b.orthonormal.ne_zero k ?_
    rw [← hb, show ev k = 0 from hinj (by rw [heig, neg_eq_zero.1 h0, zero_smul, map_zero]),
      Completion.coe_zero]

omit [ConnectedSpace M] in
/-- **The gap around zero at an end** with an injective Hessian, for its one bounded term. -/
theorem exists_isEndGap_hessian {A₀ c : Form M} (hA₀ : IsConnection A₀) (hc : IsConnection c)
    (hinj : Function.Injective (hessianEnd P π hc))
    {Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hBc : ∀ u : PairFields e, Bc u = ((extendedHessianEnd hA₀ u - hessianEnd P π hc u :
      PairFields e) : Completion (PairFields e))) :
    ∃ μ > 0, IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₀)) Bc μ := by
  obtain ⟨B', hB', hBs, ι, b, ev, lam, hb, hAe, hne, hfin⟩ :=
    exists_endBasis_hessian P π hA₀ hc hinj
  obtain rfl : B' = Bc := ContinuousLinearMap.coeFn_injective
    (eq_of_forall_coe B'.continuous Bc.continuous fun u => (hB' u).trans (hBc u).symm)
  obtain ⟨μ, hμ, hgap⟩ := exists_gap hne hfin
  refine ⟨μ, hμ, ?_⟩
  simpa using isEndGap_of_eigenbasis hb hAe (fun φ ψ => by
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, inner_neg_left,
      inner_neg_right, Completion.inner_coe, isSymmetric_extendedHessianEnd hA₀ φ ψ]) hBs hfin hμ 0
    fun k => by simpa using hgap k

/-- **The linearised equation of a trajectory** between points with injective Hessians. -/
theorem exists_linearizedData {A₀ : Form M} (hA₀ : IsConnection A₀) (h : IsFlowLine P π α β A)
    (hα : IsConnection α) (hβ : IsConnection β) :
    ∃ (K : ℝ → End ℝ (PairFields e))
      (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))),
      IsZeroOrderPath hA₀ K B ∧ (∀ t x y, ⟪B t x, y⟫ = ⟪x, B t y⟫) ∧
      (∀ (u : smoothPaths M) t, linearizedOperator P π A u t = timeDeriv (u : PairPath M) t +
        toPair (K t (smoothField e u t) - extendedHessianEnd hA₀ (smoothField e u t))) ∧
      ∃ κ > 0, ∃ C, 0 ≤ C ∧
        (∀ Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
          (∀ u : PairFields e, Bc u = ((extendedHessianEnd hA₀ u - hessianEnd P π hβ u :
            PairFields e) : Completion (PairFields e))) →
          ∀ t, 0 ≤ t → ‖B t - Bc‖ ≤ C * Real.exp (-κ * t)) ∧
        ∀ Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
          (∀ u : PairFields e, Bc u = ((extendedHessianEnd hA₀ u - hessianEnd P π hα u :
            PairFields e) : Completion (PairFields e))) →
          ∀ t, t ≤ 0 → ‖B t - Bc‖ ≤ C * Real.exp (κ * t) := by
  obtain ⟨hdiff, κ, hκ, C, hC, hp, hm⟩ := exists_hessianEnd_sub_le_of_isFlowLine hA₀ h hα hβ
  obtain ⟨B, hB, hD⟩ := exists_isZeroOrderPath_linearized P π h.1 hdiff
  have hs : ∀ t, (extendedHessianEnd hA₀ - hessianEnd P π (h.1 t) :
      End ℝ (PairFields e)).IsSymmetric := fun t => (isSymmetric_extendedHessianEnd hA₀).sub
    ((isSymmetric_extendedHessianEnd (h.1 t)).add (isSymmetric_gradientDerivEnd P π (h.1 t)))
  refine ⟨_, B, hB, fun t => inner_extension (fun u => hB.apply_coe t u) (hs t), hD, κ, hκ, C,
    hC, fun Bc hBc t ht => ?_, fun Bc hBc t ht => ?_⟩
  all_goals
    refine norm_le_of_forall_coe (by positivity) fun u => ?_
    rw [sub_apply, hB.apply_coe, hBc, ← Completion.coe_sub, Completion.norm_coe,
      LinearMap.sub_apply, sub_sub_sub_cancel_left, norm_sub_rev]
  exacts [hp t ht u, hm t ht u]

/-- **Solutions of the adjoint equation are sections reversed in time.**  A bounded solution of the
homogeneous equation reversed in time is the fields of a decaying section. -/
theorem exists_section_reverse {A₀ : Form M} {hA₀ : IsConnection A₀}
    {K : ℝ → End ℝ (PairFields e)}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {μp μm κ C : ℝ}
    (hK : IsZeroOrderPath hA₀ K B) (hκ : 0 < κ)
    (hp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * Real.exp (-κ * t))
    (hm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * Real.exp (κ * t))
    (hgp : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₀)) Bp μp)
    (hgm : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₀)) Bm μm)
    {g : ℝ →ᵇ Completion (PairFields e)}
    (hg : IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₀)) (fun t => B (-t)) 0
      (reverseTime (Completion (PairFields e)) g)) :
    ∃ c : smoothPaths M, (c : PairPath M) ∈ sections e ∧
      ∀ t, (smoothField e c t : Completion (PairFields e)) = g t := by
  obtain ⟨r, hr, -, hxr⟩ := exists_decay_of_bounded (δ := 1)
    (B := B.compContinuous ⟨fun t => -t, continuous_neg⟩) (C := C) hκ
    (fun t ht => (hm (-t) (neg_nonpos.2 ht)).trans_eq (by rw [mul_neg, neg_mul]))
    (fun t ht => (hp (-t) (neg_nonneg.2 ht)).trans_eq (by rw [neg_mul_neg])) hgm hgp hg one_pos
    (Submodule.zero_mem _)
  obtain ⟨w, hw, -, hwg⟩ := hK.exists_adjointPath hxr hg
  rw [neg_neg] at hw
  exact ⟨w, mem_sections_iff.2 ⟨r, hr, hw⟩,
    fun t => (hwg t).trans (by rw [reverseTime_apply, neg_neg])⟩

/-- A smooth section pairing as a functional which kills all right hand sides is orthogonal to the
range of the linearised operator. -/
theorem integral_pairInner_linearizedOperator {A₀ : Form M} {hA₀ : IsConnection A₀}
    {K : ℝ → End ℝ (PairFields e)}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hK : IsZeroOrderPath hA₀ K B)
    (hD : ∀ (u : smoothPaths M) t, linearizedOperator P π A u t = timeDeriv (u : PairPath M) t +
      toPair (K t (smoothField e u t) - extendedHessianEnd hA₀ (smoothField e u t)))
    {φ : (ℝ →ᵇ Completion (PairFields e)) →ₗ[ℝ] ℝ}
    (hkill : ∀ g v : ℝ →ᵇ Completion (PairFields e),
      IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₀)) B g v → φ g = 0)
    {g : ℝ →ᵇ Completion (PairFields e)} (hφg : ∀ f, φ f = ∫ t, ⟪f t, g t⟫) {c : smoothPaths M}
    (hcg : ∀ t, (smoothField e c t : Completion (PairFields e)) = g t) {u : PairPath M}
    (hu : u ∈ sections e) :
    ∫ t, ∫ x, pairInner (linearizedOperator P π A u t) ((c : PairPath M) t) x
      ∂Manifold.frameVolume e.toFun = 0 := by
  have hus : u ∈ sectionsSubmodule e := (Set.ext_iff.1 coe_sectionsSubmodule u).2 hu
  have hws := hK.maps_sections hA₀ hD u hus
  have h0 := hkill _ _ (hK.isWeak_boundedFields hA₀ hD (u := ⟨u, hus⟩) (f := ⟨_, hws⟩) rfl)
  rw [hφg] at h0
  refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans h0
  show _ = ⟪(smoothField e ⟨_, sectionsSubmodule_le_smoothPaths hws⟩ t :
    Completion (PairFields e)), g t⟫
  rw [← hcg, Completion.inner_coe, inner_eq_integral_pairInner, toPair_smoothField,
    toPair_smoothField]

omit [ConnectedSpace M] in
/-- The functionals killing the right hand sides are the pairings with solutions of the adjoint
equation. -/
theorem exists_adjoint_linearized {A₀ : Form M} (hA₀ : IsConnection A₀)
    (hα : IsConnection α) (hβ : IsConnection β)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ))
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hBs : ∀ t x y, ⟪B t x, y⟫ = ⟪x, B t y⟫) {κ C : ℝ} (hκ : 0 < κ)
    (hp : ∀ Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      (∀ u : PairFields e, Bc u = ((extendedHessianEnd hA₀ u - hessianEnd P π hβ u :
        PairFields e) : Completion (PairFields e))) →
      ∀ t, 0 ≤ t → ‖B t - Bc‖ ≤ C * Real.exp (-κ * t))
    (hm : ∀ Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      (∀ u : PairFields e, Bc u = ((extendedHessianEnd hA₀ u - hessianEnd P π hα u :
        PairFields e) : Completion (PairFields e))) →
      ∀ t, t ≤ 0 → ‖B t - Bc‖ ≤ C * Real.exp (κ * t))
    {φ : (ℝ →ᵇ Completion (PairFields e)) →ₗ[ℝ] ℝ}
    (hkill : ∀ g v : ℝ →ᵇ Completion (PairFields e),
      IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₀)) B g v → φ g = 0) :
    ∃ g : ℝ →ᵇ Completion (PairFields e),
      IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₀)) (fun t => B (-t)) 0
        (reverseTime (Completion (PairFields e)) g) ∧ ∀ f, φ f = ∫ t, ⟪f t, g t⟫ := by
  obtain ⟨Bp, hBp, hBps, ι, b, ev, lam, hb, hAe, hne, hfin⟩ :=
    exists_endBasis_hessian P π hA₀ hβ hinjβ
  obtain ⟨Bm, hBm, hBms, ι', b', ev', lam', hb', hAe', hne', hfin'⟩ :=
    exists_endBasis_hessian P π hA₀ hα hinjα
  obtain ⟨κ', -, hrep⟩ := exists_adjoint_of_annihilates (B := B) (C := C)
    (fun φ ψ => by
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply, inner_neg_left,
        inner_neg_right, Completion.inner_coe, isSymmetric_extendedHessianEnd hA₀ φ ψ])
    hBs hBps hBms hb hAe hne hfin hb' hAe' hne' hfin' hκ
    (fun t ht => by simpa [abs_of_nonneg ht] using hp Bp hBp t ht)
    (fun t ht => by simpa [abs_of_nonpos ht] using hm Bm hBm t ht)
  exact (hrep φ hkill).imp fun _ h => h.2

/-- **Every bounded right hand side has a bounded solution** along a regular trajectory between
points with injective Hessians. -/
theorem rightHandSides_eq_top_of_isRegular {A₀ : Form M} (hA₀ : IsConnection A₀)
    (h : IsFlowLine P π α β A) (hα : IsConnection α) (hβ : IsConnection β)
    (hreg : IsRegular P π A) (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ))
    {K : ℝ → End ℝ (PairFields e)}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hK : IsZeroOrderPath hA₀ K B) (hBs : ∀ t x y, ⟪B t x, y⟫ = ⟪x, B t y⟫)
    (hD : ∀ (u : smoothPaths M) t, linearizedOperator P π A u t = timeDeriv (u : PairPath M) t +
      toPair (K t (smoothField e u t) - extendedHessianEnd hA₀ (smoothField e u t)))
    {κ C : ℝ} (hκ : 0 < κ)
    (hp : ∀ Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      (∀ u : PairFields e, Bc u = ((extendedHessianEnd hA₀ u - hessianEnd P π hβ u :
        PairFields e) : Completion (PairFields e))) →
      ∀ t, 0 ≤ t → ‖B t - Bc‖ ≤ C * Real.exp (-κ * t))
    (hm : ∀ Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      (∀ u : PairFields e, Bc u = ((extendedHessianEnd hA₀ u - hessianEnd P π hα u :
        PairFields e) : Completion (PairFields e))) →
      ∀ t, t ≤ 0 → ‖B t - Bc‖ ≤ C * Real.exp (κ * t)) :
    rightHandSides toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₀)) B = ⊤ := by
  obtain ⟨Bp, hBp, -⟩ := exists_endBasis_hessian P π hA₀ hβ hinjβ
  obtain ⟨Bm, hBm, -⟩ := exists_endBasis_hessian P π hA₀ hα hinjα
  obtain ⟨μp, -, hgp⟩ := exists_isEndGap_hessian hA₀ hβ hinjβ hBp
  obtain ⟨μm, -, hgm⟩ := exists_isEndGap_hessian hA₀ hα hinjα hBm
  by_contra hne0
  obtain ⟨f, -, hf⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 hne0)
  obtain ⟨φ, hφf, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hf inferInstance
  have hkill : ∀ g v : ℝ →ᵇ Completion (PairFields e),
      IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₀)) B g v → φ g = 0 :=
    fun g v hgv => (Submodule.mem_bot ℝ).1 (hφ ▸ Submodule.mem_map_of_mem ⟨v, hgv⟩)
  obtain ⟨g, hgw, hφg⟩ := exists_adjoint_linearized hA₀ hα hβ hinjα hinjβ hBs hκ hp hm hkill
  obtain ⟨c, hc, hcg⟩ := exists_section_reverse hK hκ (hp Bp hBp) (hm Bm hBm) hgp hgm hgw
  have hc0 := eq_zero_of_orthogonal h hreg hc fun u hu =>
    integral_pairInner_linearizedOperator hK hD hkill hφg hcg hu
  refine hφf ?_
  rw [hφg]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
  show ⟪f t, g t⟫ = 0
  rw [← hcg, show smoothField e c t = 0 from toPair_injective (by
    rw [toPair_smoothField, hc0, map_zero]; rfl), Completion.coe_zero, inner_zero_right]

/-- **Onto the decaying sections.**  The linearised operator of a regular trajectory between points
with injective Hessians reaches every decaying section. -/
theorem exists_linearizedOperator_eq {hα : IsConnection α} {hβ : IsConnection β}
    (h : IsFlowLine P π α β A) (hreg : IsRegular P π A)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) :
    ∀ w ∈ sections e, ∃ u ∈ sections e, linearizedOperator P π A u = w := fun w hw => by
  obtain ⟨K, B, hK, hBs, hD, κ, hκ, C, -, hp, hm⟩ := exists_linearizedData hα h hα hβ
  obtain ⟨Bp, hBp, -⟩ := exists_endBasis_hessian P π hα hβ hinjβ
  obtain ⟨Bm, hBm, -⟩ := exists_endBasis_hessian P π hα hα hinjα
  obtain ⟨μp, -, hgp⟩ := exists_isEndGap_hessian hα hβ hinjβ hBp
  obtain ⟨μm, -, hgm⟩ := exists_isEndGap_hessian hα hα hinjα hBm
  have htop := rightHandSides_eq_top_of_isRegular hα h hα hβ hreg hinjα hinjβ hK hBs hD hκ hp hm
  let g : sectionsSubmodule e := ⟨w, (Set.ext_iff.1 coe_sectionsSubmodule w).2 hw⟩
  obtain ⟨x, hx⟩ : boundedFields hα g ∈
      rightHandSides toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hα)) B :=
    htop ▸ Submodule.mem_top
  obtain ⟨u, -, hu⟩ :=
    hK.exists_section_of_isWeak hα hD hκ (hp Bp hBp) (hm Bm hBm) hgp hgm g x hx
  exact ⟨u, mem_sections u, hu⟩

end FarTopology.InstantonClosed.Cylinder

end
