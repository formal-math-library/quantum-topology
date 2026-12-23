/-
Slow changes of an invertible operator over a cylinder are invertible.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowEstimate

/-!
# Slow changes of an operator over a cylinder

Let the constant slice terms of a compact convex family give invertible operators over a cylinder.
Then every slice term which moves slowly through this family gives an invertible operator, too.  It
is joined to a constant term by slow ones, and all their operators are bounded below together.

## Main results

* `FurtherProofs.InstantonKnot.exists_joined_of_slow`: slow changes are joined by slow ones.
* `FurtherProofs.InstantonKnot.MetricBundle.continuous_lineOperator`: the operators depend
  continuously on their slice terms.
* `FurtherProofs.InstantonKnot.exists_isInvertible_of_slow`: **slow changes of an invertible
  operator.**
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction NNReal
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.PropertyP

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {D : Set Z} [CompactSpace D] {c : ℝ≥0}

/-- **Slow changes** in a convex family are joined by slow ones. -/
theorem exists_joined_of_slow {X : Type*} [PseudoMetricSpace X] (hD : Convex ℝ D) (a : C(D, X))
    {φ ψ : ℝ → D} (hφ : LipschitzWith c φ) (hψ : LipschitzWith c ψ) :
    ∃ b : C(unitInterval, ℝ →ᵇ X), (∀ t, b 0 t = a (φ t)) ∧ (∀ t, b 1 t = a (ψ t)) ∧
      ∀ u, ∃ θ : ℝ → D, LipschitzWith c θ ∧ (∀ t, b u t = a (θ t)) ∧
        ∀ t, φ t = ψ t → θ t = φ t := by
  let f : C(unitInterval × D × D, D) := ⟨fun p => ⟨AffineMap.lineMap p.2.1.1 p.2.2.1 p.1.1,
    hD.lineMap_mem p.2.1.2 p.2.2.2 p.1.2⟩, by fun_prop⟩
  refine ⟨⟨fun u => (BoundedContinuousFunction.mkOfCompact ((a.comp f).curry u)).compContinuous
    ⟨fun t => (φ t, ψ t), hφ.continuous.prodMk hψ.continuous⟩, ?_⟩, fun t => ?_, fun t => ?_,
      fun u => ⟨fun t => f (u, φ t, ψ t), ?_, fun t => rfl, fun t ht => ?_⟩⟩
  · exact (BoundedContinuousFunction.continuous_compContinuous _).comp
      ((ContinuousMap.isometryEquivBoundedOfCompact _ _).continuous.comp
        ((a.comp f).curry).continuous)
  · exact congrArg a (Subtype.ext (AffineMap.lineMap_apply_zero _ _))
  · exact congrArg a (Subtype.ext (AffineMap.lineMap_apply_one _ _))
  · refine .of_dist_le_mul fun s t => ?_
    have h1 : dist (φ s : Z) (φ t) ≤ c * dist s t := hφ.dist_le_mul s t
    have h2 : dist (ψ s : Z) (ψ t) ≤ c * dist s t := hψ.dist_le_mul s t
    have h3 : dist (AffineMap.lineMap (φ s : Z) (ψ s) (u : ℝ))
        (AffineMap.lineMap (φ t : Z) (ψ t) (u : ℝ)) ≤ c * dist s t := by
      rw [dist_eq_norm] at h1 h2 ⊢
      have h3 : AffineMap.lineMap (φ s : Z) (ψ s) (u : ℝ) -
          AffineMap.lineMap (φ t : Z) (ψ t) (u : ℝ) =
            (1 - u : ℝ) • ((φ s : Z) - φ t) + (u : ℝ) • ((ψ s : Z) - ψ t) := by
        rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
        module
      rw [h3]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul_of_nonneg (sub_nonneg.2 u.2.2), norm_smul_of_nonneg u.2.1]
      linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 u.2.2),
        mul_le_mul_of_nonneg_left h2 u.2.1]
    exact h3
  · have h1 : AffineMap.lineMap (φ t : Z) (ψ t) (u : ℝ) = (φ t : Z) := by
      rw [← ht, AffineMap.lineMap_same_apply]
    exact Subtype.ext h1

/-- Invertible operators in a compact family are bounded below together. -/
private theorem exists_pos_forall_le_norm {Z X Y : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {K : Z → X →L[ℝ] Y} (hK : Continuous K) (hi : ∀ z, (K z).IsInvertible) :
    ∃ c > 0, ∀ z x, c * ‖x‖ ≤ ‖K z x‖ := by
  have h1 : Continuous fun z => (K z).inverse := continuous_iff_continuousAt.2 fun z => by
    obtain ⟨e, he⟩ := hi z
    exact ContinuousAt.comp (g := ContinuousLinearMap.inverse)
      (he ▸ (contDiffAt_map_inverse (n := 0) e).continuousAt) hK.continuousAt
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h1.continuousOn
  refine ⟨(max C 1)⁻¹, by positivity, fun z x => ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  have h2 := (K z).inverse.le_of_opNorm_le ((hC z trivial).trans (le_max_left C 1)) (K z x)
  rwa [(hi z).inverse_apply_self] at h2

/-- **The method of continuity.** -/
private theorem isInvertible_of_path {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : unitInterval → X →L[ℝ] Y}
    (hK : Continuous K) {η : ℝ} (hη : 0 < η) (h : ∀ u x, η * ‖x‖ ≤ ‖K u x‖)
    (h0 : (K 0).IsInvertible) : (K 1).IsInvertible := by
  refine (((IsLocallyConstant.iff_eventually_eq fun u => (K u).IsInvertible).2
    fun u => ?_).apply_eq_of_preconnectedSpace 1 0).mpr h0
  filter_upwards [hK.continuousAt.eventually (Metric.ball_mem_nhds _ hη)] with v hv
  rw [dist_eq_norm] at hv
  exact propext ⟨fun h' => isInvertible_of_norm_sub_lt h' (h v) (by rwa [norm_sub_rev]),
    fun h' => isInvertible_of_norm_sub_lt h' (h u) hv⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}

variable (F F' γ L L') in
omit [FiniteDimensional ℝ W] in
/-- The operators depend continuously on their slice terms. -/
theorem MetricBundle.continuous_lineOperator : Continuous (F.lineOperator F' γ L L') :=
  continuous_const.add ((continuous_const.clm_comp
    (F.sliceTerm.continuous.clm_comp continuous_const)).clm_comp continuous_const)

/-- The length of the intervals. -/
private theorem exists_length {κ : ℝ} (hκ : 0 < κ) :
    ∃ r > 0, 6 * (neckSlope / r) ^ 2 ≤ 3 / 16 * κ ^ 2 := by
  have h1 := neckSlope_nonneg
  refine ⟨6 * neckSlope / κ + 1, by positivity, ?_⟩
  have h2 : neckSlope / (6 * neckSlope / κ + 1) ≤ κ / 6 := by
    rw [div_le_iff₀ (by positivity)]
    field_simp
    linarith
  nlinarith [pow_le_pow_left₀ (by positivity) h2 2]

/-- **Slow changes of an invertible operator** over a cylinder are invertible. -/
theorem exists_isInvertible_of_slow (hγ : IsDiracSymbol γ) (hD : Convex ℝ D)
    (a : C(D, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)))
    (ha : ∀ x, (F.lineOperator F' γ L L' (.const ℝ (a x))).IsInvertible) :
    ∃ c > 0, ∀ ψ : ℝ → D, LipschitzWith c ψ →
      ∀ b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F),
        (∀ t, b t = a (ψ t)) → (F.lineOperator F' γ L L' b).IsInvertible := by
  have h1 : Continuous (BoundedContinuousFunction.const ℝ : _ →
      ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :=
    (LipschitzWith.mk_one fun _ _ => (BoundedContinuousFunction.dist_le dist_nonneg).2 fun _ =>
      le_rfl).continuous
  obtain ⟨κ, hκ, h2⟩ : ∃ κ > 0, ∀ x G, κ * ‖G‖ ≤ ‖F.lineOperator F' γ L L' (.const ℝ (a x)) G‖ :=
    exists_pos_forall_le_norm ((F.continuous_lineOperator F' γ L L').comp (h1.comp a.continuous)) ha
  obtain ⟨δ, hδ, h3⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous a.continuous)
      (κ / (2 * (‖L'‖ * ‖L‖ + 1))) (by positivity)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn a.continuous.continuousOn
  obtain ⟨r, hr, hr'⟩ := exists_length hκ
  obtain ⟨c, hc, hc'⟩ := exists_between (div_pos hδ hr)
  rw [lt_div_iff₀ hr] at hc'
  lift c to ℝ≥0 using hc.le
  refine ⟨c, hc, fun ψ hψ b hb => ?_⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (ψ 0) trivial)
  have h4 (θ : ℝ → D) (hθ : LipschitzWith c θ)
      (b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))
      (hb : ∀ t, b t = a (θ t)) (G : F'.jets) :
      κ / (1 + ‖L'‖ * (C + C) * ‖L‖ * (4 / κ)) * ‖G‖ ≤ ‖F.lineOperator F' γ L L' b G‖ := by
    have h5 := mul_norm_jetValue_le_of_near hγ hκ hr hr' (b := b)
      (fun s => ⟨a (θ s), h2 (θ s), fun t ht => ?_⟩) G
    · have h6 : ‖F.lineOperator F' γ L L' (.const ℝ (a (θ 0))) G - F.lineOperator F' γ L L' b G‖ ≤
          ‖L'‖ * (C + C) * ‖L‖ * ‖F'.jetValue G‖ := by
        rw [MetricBundle.lineOperator_sub_apply]
        exact MetricBundle.norm_compLpL_sliceTerm_le isOpen_empty (add_nonneg hC0 hC0)
          (fun t _ => hb t ▸ (norm_sub_le _ _).trans (add_le_add (hC _ trivial) (hC _ trivial)))
            (.of_forall fun _ h => absurd h (notMem_empty _))
      have h7 := norm_le_norm_add_norm_sub' (F.lineOperator F' γ L L' (.const ℝ (a (θ 0))) G)
        (F.lineOperator F' γ L L' b G)
      have h8 : ‖F'.jetValue G‖ ≤ 4 / κ * ‖F.lineOperator F' γ L L' b G‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
        linarith
      have h9 := mul_le_mul_of_nonneg_left h8
        (show 0 ≤ ‖L'‖ * (C + C) * ‖L‖ by positivity)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith [h2 (θ 0) G]
    · rw [hb, ← dist_eq_norm]
      refine (h3 ((hθ.dist_le_mul t s).trans_lt (lt_of_le_of_lt ?_ hc'))).le
      exact mul_le_mul_of_nonneg_left ht c.2
  obtain ⟨b', h5, h6, h7⟩ := exists_joined_of_slow hD a (LipschitzWith.const' (ψ 0)) hψ
  have h8 : b' 0 = .const ℝ (a (ψ 0)) := BoundedContinuousFunction.ext h5
  have h9 : b' 1 = b := BoundedContinuousFunction.ext fun t => (h6 t).trans (hb t).symm
  rw [← h9]
  refine isInvertible_of_path (K := fun u => F.lineOperator F' γ L L' (b' u))
    (η := κ / (1 + ‖L'‖ * (C + C) * ‖L‖ * (4 / κ)))
    ((F.continuous_lineOperator F' γ L L').comp b'.continuous) (by positivity) (fun u => ?_)
      (h8 ▸ ha (ψ 0))
  obtain ⟨θ, h10, h11, -⟩ := h7 u
  exact h4 θ h10 _ h11

end FurtherProofs.InstantonKnot
