/-
Operators on sections over the cylinder which extend to Fredholm operators between Sobolev spaces.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PathOperatorTerm
import Canon.Lemmas.InstantonFloer.Closed.Fredholm.Gap
import Canon.Lemmas.InstantonFloer.Closed.Fredholm.Pairs
import Canon.Lemmas.InstantonFloer.Closed.Fredholm.PathSpaces
import Canon.Lemmas.InstantonFloer.Closed.Fredholm.Solutions
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus

/-!
# Fredholm operators over the cylinder

The decaying sections are square integrable over the cylinder, and so are the sections on which
orientations are taken after a small exponential weight.  Between connections with injective
Hessians the linearised equation is realised on decaying sections by a Fredholm operator on the
sections of class `L²_1`.  The operator which orients such a connection is realised likewise.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_realises_linearizedOperator`: trajectories.
* `FarTopology.InstantonClosed.Cylinder.exists_realises_endOperator`: orientations.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open FurtherProofs.InstantonKnot hiding hessianSymbol
open scoped Manifold ContDiff BoundedContinuousFunction RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {P : PerturbationFamily e} {π : P.Element} {α β : Form M}

variable (e) in
/-- The decaying sections are square integrable over the cylinder. -/
theorem isSquareSpace_sections : IsSquareSpace (pathsCongr (pairSections e)
    (pathField e (sectionsSubmodule_le_smoothPaths (e := e)))) 0 :=
  (isPathSpace_sections isConnection_trivial).isSquareSpace_pathsCongr
    (isPathSpace_sections isConnection_trivial).memLp

variable (e) in
/-- The sections on which orientations are taken are square integrable after a small weight. -/
theorem isSquareSpace_orientation {η : ℝ} {φ : ℝ → ℝ} (hη : 0 < η) (hφ : HasRates φ η 0) :
    IsSquareSpace (pathsCongr (pairSections e)
      (pathField e (orientationSubmodule_le_smoothPaths (e := e)))) φ :=
  (isSlowSpace_orientation isConnection_trivial).isSquareSpace_pathsCongr
    ((isSlowSpace_orientation isConnection_trivial).memLp hη hφ)

/-- **The linearised equation** along a trajectory between injective Hessians is realised by a
Fredholm operator. -/
theorem exists_realises_linearizedOperator {A : ℝ → Form M} (h : IsFlowLine P π α β A)
    {hα : IsConnection α} {hβ : IsConnection β} (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) : ∃ L, ContinuousLinearMap.IsFredholm L ∧
      ((isSquareSpace_sections e).weakSpaces contDiff_const).Realises
        (linearizedOperator P π A) L := by
  have h0 : IsConnection (0 : Form M) := isConnection_trivial
  have h1 := exists_linearizedData h0 h hα hβ
  have h2 := exists_hasGap_hessian h0 P π hα hinjα
  have h3 := exists_hasGap_hessian h0 P π hβ hinjβ
  obtain ⟨K, B, hK, -, hD, κ, hκ, C, -, hp, hm⟩ := h1
  obtain ⟨B₀, hB₀, g₀⟩ := h2
  obtain ⟨B₁, hB₁, g₁⟩ := h3
  have key {γ : Form M} {hγ : IsConnection γ} (hinj : Function.Injective (hessianEnd P π hγ)) :
      SpectralFlow.RegularOperator (extendedHessianEnd h0 - hessianEnd P π hγ -
        extendedHessianEnd h0) ∧ ∀ u : PairFields e, (extendedHessianEnd h0 - hessianEnd P π hγ -
          extendedHessianEnd h0 : End ℝ (PairFields e)) u = 0 → u = 0 := by
    rw [sub_sub_cancel_left]
    exact ⟨(solvableOperator_hessianEnd P π hγ).toRegularOperator.neg, fun u hu =>
      (injective_iff_map_eq_zero _).1 hinj u (neg_eq_zero.1 hu)⟩
  exact IsPathSpace.exists_realises_decaying (isParallelSymbol_framedBundle e) inner_framedSymbol
    framedSymbol_framedSymbol (neg_operator_pairSections e h0) (hasSmoothCore_extendedHessianEnd h0)
      hK.isOrderZero (tendsto_atBot_of_norm_sub_le hκ (hm B₀ hB₀))
        (tendsto_atTop_of_norm_sub_le hκ (hp B₁ hB₁))
          (hK.isPathOperator h0 mem_sectionsSubmodule_iff hD) (isPathSpace_sections h0) hB₀ hB₁
            (key hinjα).1 (key hinjβ).1 (key hinjα).2 (key hinjβ).2 g₀ g₁

omit [ConnectedSpace M] in
variable (P π) in
/-- **The operator which orients** a connection is `d/dt` and an extended Hessian up to terms of
order zero, which are constant at both ends. -/
theorem exists_isZeroOrderPath_endOperator (h0 : IsConnection (0 : Form M)) (hα : IsConnection α) :
    ∃ (K : ℝ → End ℝ (PairFields e))
      (B : ℝ →ᵇ Completion (PairFields e) →L[ℝ] Completion (PairFields e))
      (Q Q' : End ℝ (PairFields e)), IsZeroOrderPath h0 K B ∧
      (∀ (u : smoothPaths M) t, endOperator P π α u t = timeDeriv (u : PairPath M) t +
        toPair (K t (smoothField e u t) - extendedHessianEnd h0 (smoothField e u t))) ∧
      (∀ t, 0 ≤ t → K t = extendedHessianEnd h0 - hessianEnd P π hα) ∧ (∀ t, t ≤ -1 → K t = Q) ∧
      ∀ v w, ⟪Q v, w⟫ = ⟪v, Q' w⟫ := by
  set s : ℝ → ℝ := fun t => Real.smoothTransition (-t)
  have hs0 : ∀ t, 0 ≤ t → s t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 ht)
  have hs1 : ∀ t, t ≤ -1 → s t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (le_neg.1 ht)
  have hs : ∀ j, IsBddSmooth j s := isBddSmooth_of_eventually_const (p := 1) (q := 0)
    (Real.smoothTransition.contDiff.comp contDiff_neg) (fun t ht => hs1 t ht.le)
    fun t ht => hs0 t (zero_le_one.trans ht.le)
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_deformed P π (hA := h0) (fun _ => hα)
    ((isJetBounded_hessianEnd_sub h0 P π hα).exists_isZeroOrderPath h0) hs
  refine ⟨_, B, extendedHessianEnd h0 - complexPart (pairIEnd e) (hessianEnd P π hα) + pairIEnd e,
    extendedHessianEnd h0 - complexPart (pairIEnd e) (hessianEnd P π hα) - pairIEnd e, hB,
      pathOperator_eq_deformedTerm P π h0 (fun _ => hα) s, fun t ht => ?_, fun t ht => ?_,
        fun v w => ?_⟩
  · simp [deformedTerm, hs0 t ht]
  · simp only [deformedTerm, hs1 t ht, one_smul]
    abel
  · have h1 := (isSymmetric_extendedHessianEnd (e := e) h0).sub (isSymmetric_complexPart
      inner_pairIEnd (solvableOperator_hessianEnd P π hα).isSymmetric) v w
    rw [LinearMap.add_apply, inner_add_left, h1, inner_pairIEnd, ← sub_eq_add_neg,
      ← inner_sub_right]
    rfl

/-- **The operator which orients** a connection with an injective Hessian is realised by a Fredholm
operator after every small weight. -/
theorem exists_realises_endOperator {hα : IsConnection α}
    (hinj : Function.Injective (hessianEnd P π hα)) : ∃ η₀ > 0, ∀ {η : ℝ} {φ : ℝ → ℝ} (hη : 0 < η)
      (hφ : HasRates φ η 0), η ≤ η₀ → ∃ L, ContinuousLinearMap.IsFredholm L ∧
        ((isSquareSpace_orientation e hη hφ).weakSpaces hφ.contDiff).Realises
          (endOperator P π α) L := by
  have h0 : IsConnection (0 : Form M) := isConnection_trivial
  have h1 := exists_isZeroOrderPath_endOperator P π h0 hα
  have h2 := exists_hasGap_hessian h0 P π hα hinj
  obtain ⟨K, B, Q, Q', hK, hD, hK1, hK0, hQQ'⟩ := h1
  obtain ⟨B₁, hB₁, g₁⟩ := h2
  have e1 (t : ℝ) (ht : 0 ≤ t) : B t = B₁ := ContinuousLinearMap.coeFn_injective
    (eq_of_forall_coe (by fun_prop) (by fun_prop) fun u => by
      rw [hK.apply_coe, hK1 t ht, hB₁]
      rfl)
  have e0 (t : ℝ) (ht : t ≤ -1) : B t = B (-1) := ContinuousLinearMap.coeFn_injective
    (eq_of_forall_coe (by fun_prop) (by fun_prop) fun u => by
      rw [hK.apply_coe, hK.apply_coe, hK0 t ht, hK0 _ le_rfl])
  obtain ⟨R, R', hR, hR', -⟩ := hasGap_of_inner_eq (T := extendedHessianEnd h0) (η := -1)
    (B₀ := B (-1)) (fun v => (hK.apply_coe _ v).trans (by rw [hK0 _ le_rfl])) hQQ'
      fun m _ _ _ hm => absurd ((abs_nonneg m).trans hm) (by norm_num)
  exact IsSlowSpace.exists_realises_slow (isParallelSymbol_framedBundle e) inner_framedSymbol
    framedSymbol_framedSymbol (neg_operator_pairSections e h0) (hasSmoothCore_extendedHessianEnd h0)
      hK.isOrderZero
        (tendsto_const_nhds.congr' ((eventually_le_atBot (-1)).mono fun t ht => (e0 t ht).symm))
        (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht => (e1 t ht).symm))
          (hK.isPathOperator h0 mem_orientationSubmodule_iff hD) (isSlowSpace_orientation h0) hR hR'
            g₁

end FarTopology.InstantonClosed.Cylinder
