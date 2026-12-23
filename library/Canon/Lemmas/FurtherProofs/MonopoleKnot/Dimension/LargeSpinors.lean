/-
The linearised Seiberg-Witten equations at large spinors.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.BoundedCalculus
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.LargeTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.SliceBundles
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Weitzenbock
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LineSlice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Limits

/-!
# Large spinors

On a four-manifold with cylindrical ends the linearised Seiberg-Witten equations without
perturbation are an isomorphism at every large multiple of a bounded spinor of length one.

## Main definition

* `FurtherProofs.MonopoleKnot.spinorPair`: a spinor as a pair with the form zero.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.isBounded_of_forall_eq`: fields which are constant far
  out are bounded with their covariant derivatives.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_forall_isInvertible`: the linearised equations.
-/

open scoped Manifold ContDiff Quaternion ENNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory MonopoleFloer Filter WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- A spinor as a pair. -/
def spinorPair : ℍ[ℝ] →ₗ[ℝ] PairSpace :=
  (WithLp.linearEquiv 2 ℝ (_ × ℍ[ℝ])).symm.toLinearMap ∘ₗ LinearMap.prod 0 LinearMap.id

theorem spinorPair_apply (p : ℍ[ℝ]) : spinorPair p = toLp 2 (0, p) := rfl

private theorem pairProduct_spinorPair (p : ℍ[ℝ]) (v : PairSpace) : pairProduct (spinorPair p) v =
    toLp 2 (spinorPairing p v.snd, clifford v.fst (phase Complex.I p)) := by
  rw [pairProduct_apply, spinorPair_apply]
  simp

/-- The product with a spinor multiplies the norm. -/
private theorem norm_pairProduct_spinorPair (p : ℍ[ℝ]) (v : PairSpace) :
    ‖pairProduct (spinorPair p) v‖ = ‖p‖ * ‖v‖ := by
  have h1 : ‖phase Complex.I p‖ = ‖p‖ := (phaseIsometry Complex.norm_I).norm_map p
  have h2 : ‖spinorPairing p v.snd‖ = ‖p‖ * ‖v.snd‖ := by
    rw [spinorPairing_apply, LinearIsometryEquiv.norm_map, norm_mul, h1, norm_star]
  have h3 : ‖pairProduct (spinorPair p) v‖ ^ 2 =
      ‖spinorPairing p v.snd‖ ^ 2 + ‖clifford v.fst (phase Complex.I p)‖ ^ 2 := by
    rw [pairProduct_spinorPair]
    exact prod_norm_sq_eq_of_L2 _
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [h3, h2, norm_clifford, h1, mul_pow _ ‖v‖, prod_norm_sq_eq_of_L2 v]
  ring

/-- The products with the symbol are symmetric. -/
private theorem inner_pairSymbol_pairProduct (i : Fin 4) (p : ℍ[ℝ]) (v w : PairSpace) :
    ⟪pairSymbol i v, pairProduct (spinorPair p) w⟫ =
      ⟪pairSymbol i w, pairProduct (spinorPair p) v⟫ := by
  have h (v w : PairSpace) : ⟪pairSymbol i v, pairProduct (spinorPair p) w⟫ =
      ⟪clifford v.fst (phase Complex.I p), cliffordSymbol i w.snd⟫ +
        ⟪cliffordSymbol i v.snd, clifford w.fst (phase Complex.I p)⟫ := by
    rw [pairProduct_spinorPair, cliffordSymbol_apply i w.snd, ← inner_valueSymbol_spinorPairing]
    exact prod_inner_apply _ _
  rw [h, h, add_comm, real_inner_comm, real_inner_comm (clifford v.fst _)]

namespace SpincBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {κ : Type*} [Finite κ] {τ : M → ℝ} {Φ : κ → S.End}

theorem isParallel_spinorPair : IsParallel S.plus S.pairs spinorPair :=
  .toLp_prod ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩ ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Fields which are constant far out are bounded with their covariant derivatives. -/
theorem isBounded_of_forall_eq (h : IsEndSystem τ fun k => (Φ k).toMetricEnd) {u : M → PairSpace}
    (hu : S.pairs.IsSmooth u) {x : ∀ k, MonopoleFloer.Field (Φ k).datum.Slice}
    (hx : ∀ k, IsSmoothField (x k)) {R : ℝ}
    (hux : ∀ k t, R < (Φ k).sign * t → (Φ k).time u t = 0 ∧ (Φ k).slice u t = x k) :
    S.pairs.IsBounded u := by
  choose C hC using fun k => (MetricBundle.isBounded_of_forall_eq
    (Φ k).datum.isIdentification_translate ((Φ k).datum.isSmooth_pathEquiv_const (hx k)) (R := 0)
      fun _ _ _ _ => rfl).1.exists_bound
  obtain ⟨C', hC'⟩ := (finite_range C).bddAbove
  have hg := MetricBundle.isSmooth_gradient hu
  obtain ⟨D, hD⟩ := (h.isCompact_le (max R 0)).exists_bound_of_continuousOn
    hu.continuous_norm.continuousOn
  obtain ⟨D', hD'⟩ := (h.isCompact_le (max R 0)).exists_bound_of_continuousOn
    hg.continuous_norm.continuousOn
  refine ⟨hu, max (max D D') C', fun y => ?_⟩
  rcases le_or_gt (τ y) (max R 0) with hy | hy
  · exact ⟨((norm_norm _).symm.trans_le (hD y hy)).trans
      ((le_max_left _ _).trans (le_max_left _ _)), ((norm_norm _).symm.trans_le (hD' y hy)).trans
        ((le_max_right _ _).trans (le_max_left _ _))⟩
  · obtain ⟨hyR, hy0⟩ := max_lt_iff.1 hy
    obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hy0
    rw [h.apply_map k p hp] at hyR
    have h1 : (fun q => u ((Φ k).map q)) =ᶠ[𝓝 p] (Φ k).datum.pathEquiv (0, fun _ => x k) := by
      filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds
        hyR] with q (hq : R < (Φ k).sign * q.1)
      obtain ⟨h2, h3⟩ := hux k q.1 hq
      refine ((Φ k).toPath_time_slice u q).symm.trans ?_
      simp only [toPath, h2, h3]
      rfl
    have h2 := (isIdentification_pairs (Φ k).isIdentification_plus).gradient_comp hp
      (hu.isDiffAt _)
    have h3 : (Φ k).datum.spinc.pairs.gradient (u ∘ (Φ k).map) p =
        (Φ k).datum.spinc.pairs.gradient ((Φ k).datum.pathEquiv (0, fun _ => x k)) p :=
      MetricBundle.gradient_congr h1
    have h4 := (hC' ⟨k, rfl⟩).trans (le_max_right (max D D') C')
    exact ⟨(congrArg norm h1.self_of_nhds).trans_le ((hC k p).1.trans h4),
      (congrArg norm (h2.symm.trans h3)).trans_le ((hC k p).2.trans h4)⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **At large spinors** the linearised equations without perturbation are an isomorphism. -/
theorem exists_forall_isInvertible (h : IsEndSystem τ fun k => (Φ k).toMetricEnd) {φ : M → ℍ[ℝ]}
    (hφ : S.plus.IsBounded φ) (h1 : ∀ y, ‖φ y‖ = 1) : ∃ t₀ : ℝ, ∀ t ≥ t₀,
      ∀ hm : MemLp (fun y => (pairProduct (spinorPair (t • φ y))).toContinuousLinearMap) ∞ T.volume,
        (S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm)).IsInvertible := by
  obtain ⟨R, hR⟩ := h.exists_isCurvatureBound fun k => (Φ k).isSliceBundle_pairs
  obtain ⟨R', hR'⟩ := h.exists_isCurvatureBound fun k => (Φ k).isSliceBundle_targets
  exact S.isParallelSymbol_pairSymbol.exists_forall_isInvertible isDiracSymbol_pairSymbol hR hR'
    h.isExhaustion (B := pairProduct ∘ₗ spinorPair)
      (S.isParallelPairing_pairProduct.comp isParallel_spinorPair)
      (fun i p v w => inner_pairSymbol_pairProduct i p v w) norm_pairProduct_spinorPair hφ h1

end SpincBundle

end FurtherProofs.MonopoleKnot
