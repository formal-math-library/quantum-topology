/-
Interior bounds for sections which satisfy inequalities of Dirac type.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PieceWeak
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Symbol
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Frame

/-!
# Interior bounds

In dimension four let `v` be a section of a metric bundle on an open set, and let an operator of
Dirac type map it to a section which is bounded by `v`.  Then `v` is bounded on compact subsets by
its norm in `L^q`.  If the bound is quadratic in `v`, this holds for sections which are small in
`L⁴`.  In a gauge these are the estimates for framed manifolds.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_enorm_le_eLpNorm`: linear inequalities.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_norm_le_of_eLpNorm_le`: quadratic
  inequalities.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.InstantonKnot.IsParallelSymbol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

section Gauge

variable {n : ℕ} {T : MetricFrame I M n} {F : MetricBundle T V} {F' : MetricBundle T W}
  {γ : Fin n → V →L[ℝ] W}

omit [FiniteDimensional ℝ W] in
/-- The operator with constant coefficients in a gauge. -/
private theorem norm_sum_frameDeriv_le (h : IsParallelSymbol F F' γ) {k : T.Index}
    {x : T.piece k} {v : M → V} (hv : F.IsDiffAt v x) :
    ‖∑ i, γ i (frameDeriv (T.gaugeFrame k) i (fun y => F.read k v y) x)‖ ≤
      ‖∑ i, γ i (F.deriv i v x)‖ + (∑ i, ‖γ i‖ * ‖F.piecePotential k i x‖) * ‖v x‖ := by
  have h1 := (isParallelSymbol_iff.1 h).turn x.2 (F.gradient v x)
  simp only [ContinuousLinearMap.coe_coe, symbolMap_apply, MetricBundle.gradient_apply] at h1
  have h2 : ∑ i, γ i (frameDeriv (T.gaugeFrame k) i (fun y => F.read k v y) x) =
      F'.turn k x (∑ i, γ i (F.deriv i v x)) -
        ∑ i, γ i (F.piecePotential k i x (F.read k v x)) := by
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_sub]
    exact congrArg _ (eq_sub_of_add_eq (MetricBundle.read_gradient hv i).symm)
  rw [h2]
  refine (norm_sub_le _ _).trans (add_le_add ((F'.turn k x).norm_map _).le ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine ((γ i).le_opNorm _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact ((F.piecePotential k i x).le_opNorm _).trans_eq
    (congrArg _ ((F.turn k x).norm_map (v x)))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ W] in
/-- Near each point the sections on an open set are functions on a framed manifold. -/
private theorem exists_piece (h : IsParallelSymbol F F' γ) {O : Set M} (hO : IsOpen O) {p : M}
    (hp : p ∈ O) : ∃ (k : T.Index) (K' O' : Set (T.piece k)) (a : ℝ), IsCompact K' ∧ IsOpen O' ∧
      K' ⊆ O' ∧ 0 ≤ a ∧ Subtype.val '' K' ∈ 𝓝 p ∧ ∀ v : M → V, (∀ x ∈ O, F.IsSmoothAt v x) →
        ContMDiffOn I 𝓘(ℝ, V) 1 (fun y : T.piece k => F.read k v y) O' ∧
        (∀ y ∈ O', (y : M) ∈ O ∧
          ‖∑ i, γ i (frameDeriv (T.gaugeFrame k) i (fun y => F.read k v y) y)‖ ≤
            ‖∑ i, γ i (F.deriv i v y)‖ + a * ‖v y‖) ∧
        ∀ q, eLpNorm (fun y : T.piece k => F.read k v y) q
          ((frameVolume (T.gaugeFrame k)).restrict O') ≤ eLpNorm v q (T.volume.restrict O) := by
  set k := T.index p
  have := Manifold.locallyCompact_of_finiteDimensional I (M := T.piece k)
  set x₀ : T.piece k := ⟨p, T.mem_source_index p⟩
  obtain ⟨L, hL, hxL, hLO⟩ := exists_compact_subset
    (hO.preimage (continuous_subtype_val (p := fun x => x ∈ T.piece k))) (show x₀ ∈ _ from hp)
  obtain ⟨K', hK', hxK', hK'L⟩ := exists_compact_subset isOpen_interior hxL
  have hc : Continuous fun x : T.piece k => ∑ i, ‖γ i‖ * ‖F.piecePotential k i x‖ :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul (F.contMDiff_piecePotential k i).continuous.norm
  obtain ⟨a, ha⟩ := hL.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨k, K', interior L, |a|, hK', isOpen_interior, hK'L, abs_nonneg a, ?_, fun v hv =>
    ⟨fun y hy => ?_, fun y hy => ?_, fun q => ?_⟩⟩
  · exact (T.isOpen_source k).isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds
      (mem_interior_iff_mem_nhds.1 hxK')
  · refine (contMDiffAt_subtype_iff.2 ?_).contMDiffWithinAt
    exact ((MetricBundle.isSmoothAt_iff y.2).1 (hv y (hLO (interior_subset hy)))).of_le (by simp)
  · have hyO : (y : M) ∈ O := hLO (interior_subset hy)
    refine ⟨hyO, (h.norm_sum_frameDeriv_le (hv y hyO).isDiffAt).trans (add_le_add le_rfl ?_)⟩
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((ha y (interior_subset hy)).trans
      (le_abs_self a))) (norm_nonneg _)
  · have h1 : eLpNorm (fun y : T.piece k => F.read k v y) q
        ((frameVolume (T.gaugeFrame k)).restrict (interior L)) =
          eLpNorm (fun y : T.piece k => v y) q
            ((frameVolume (T.gaugeFrame k)).restrict (interior L)) :=
      eLpNorm_congr_norm_ae (ae_of_all _ fun y => (F.turn k y).norm_map (v y))
    have h2 := T.measurableEmbedding_val k
    rw [h1]
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono (interior_subset.trans hLO)
      le_rfl)).trans ?_
    refine (h2.eLpNorm_map_measure (g := v)).symm.trans_le ?_
    rw [← h2.restrict_map, T.map_frameVolume_gaugeFrame]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono_measure Measure.restrict_le_self O)

end Gauge

variable {T : MetricFrame I M 4} {F : MetricBundle T V} {F' : MetricBundle T W}
  {γ : Fin 4 → V →L[ℝ] W} [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {K O : Set M} {B : ℝ}

/-- **The interior bound for linear inequalities.** -/
theorem exists_enorm_le_eLpNorm (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ)
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hB : 0 ≤ B) {q : ℝ≥0∞} (hq1 : 1 ≤ q)
    (hq : q ≠ ⊤) : ∃ C : ℝ≥0, ∀ v : M → V, (∀ x ∈ O, F.IsSmoothAt v x) → ∀ f : ℝ≥0,
      (∀ x ∈ O, ‖∑ i, γ i (F.deriv i v x)‖ ≤ B * ‖v x‖ + f) →
        ∀ x ∈ K, ‖v x‖ₑ ≤ C * (f + eLpNorm v q (T.volume.restrict O)) := by
  refine hK.induction_on (p := fun S => ∃ C : ℝ≥0, ∀ v : M → V, (∀ x ∈ O, F.IsSmoothAt v x) →
      ∀ f : ℝ≥0, (∀ x ∈ O, ‖∑ i, γ i (F.deriv i v x)‖ ≤ B * ‖v x‖ + f) →
        ∀ x ∈ S, ‖v x‖ₑ ≤ C * (f + eLpNorm v q (T.volume.restrict O)))
    ⟨0, fun _ _ _ _ _ hx => hx.elim⟩
    (fun S S' hS ⟨C, hC⟩ => ⟨C, fun v hv f hf x hx => hC v hv f hf x (hS hx)⟩)
    (fun S S' ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun v hv f hf x hx => ?_⟩) fun p hp => ?_
  · rcases hx with hx | hx
    · exact (hC v hv f hf x hx).trans (by gcongr; exact le_max_left _ _)
    · exact (hC' v hv f hf x hx).trans (by gcongr; exact le_max_right _ _)
  obtain ⟨k, K', O', a, hK', hO', hKO', ha, hmem, hv⟩ := h.exists_piece hO (hKO hp)
  obtain ⟨C, hC⟩ := hγ.exists_enorm_le_eLpNorm (T.isLocalFrameOn_gaugeFrame k) hK' hO' hKO'
    (add_nonneg hB ha) hq1 hq
  refine ⟨_, mem_nhdsWithin_of_mem_nhds hmem, C, fun v hvs f hf x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨h1, h2, h3⟩ := hv v hvs
  have h4 := hC _ h1 f (fun z hz => (h2 z hz).2.trans ?_) y hy
  · refine le_trans (le_of_eq ?_) (h4.trans (by gcongr; exact h3 q))
    exact enorm_eq_iff_norm_eq.2 ((F.turn k y).norm_map (v y)).symm
  · have h5 := hf z (h2 z hz).1
    rw [MetricBundle.read, LinearIsometryEquiv.norm_map]
    linarith

/-- **The interior bound for quadratic inequalities.** -/
theorem exists_norm_le_of_eLpNorm_le (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ)
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hB : 0 ≤ B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ v : M → V, (∀ x ∈ O, F.IsSmoothAt v x) →
      (∀ x ∈ O, ‖∑ i, γ i (F.deriv i v x)‖ ≤ B * (1 + ‖v x‖ + ‖v x‖ ^ 2)) →
        eLpNorm v 4 (T.volume.restrict O) ≤ ε → ∀ x ∈ K, ‖v x‖ ≤ δ := by
  refine hK.induction_on (p := fun S => ∃ ε : ℝ≥0, 0 < ε ∧ ∀ v : M → V,
      (∀ x ∈ O, F.IsSmoothAt v x) →
      (∀ x ∈ O, ‖∑ i, γ i (F.deriv i v x)‖ ≤ B * (1 + ‖v x‖ + ‖v x‖ ^ 2)) →
        eLpNorm v 4 (T.volume.restrict O) ≤ ε → ∀ x ∈ S, ‖v x‖ ≤ δ)
    ⟨1, one_pos, fun _ _ _ _ _ hx => hx.elim⟩
    (fun S S' hS ⟨ε, hε, hC⟩ => ⟨ε, hε, fun v hv hf hvε x hx => hC v hv hf hvε x (hS hx)⟩)
    (fun S S' ⟨ε, hε, hC⟩ ⟨ε', hε', hC'⟩ =>
      ⟨min ε ε', lt_min hε hε', fun v hv hf hvε x hx => ?_⟩) fun p hp => ?_
  · rcases hx with hx | hx
    · exact hC v hv hf (hvε.trans (by exact_mod_cast min_le_left _ _)) x hx
    · exact hC' v hv hf (hvε.trans (by exact_mod_cast min_le_right _ _)) x hx
  obtain ⟨k, K', O', a, hK', hO', hKO', ha, hmem, hv⟩ := h.exists_piece hO (hKO hp)
  obtain ⟨ε, hε, hC⟩ := hγ.exists_norm_le_of_eLpNorm_le (T.isLocalFrameOn_gaugeFrame k) hK' hO'
    hKO' (add_nonneg hB ha) hδ
  refine ⟨_, mem_nhdsWithin_of_mem_nhds hmem, ε, hε, fun v hvs hf hvε x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨h1, h2, h3⟩ := hv v hvs
  refine ((F.turn k y).norm_map (v y)).symm.trans_le
    (hC _ h1 (fun z hz => (h2 z hz).2.trans ?_) ((h3 4).trans hvε) y hy)
  have h5 := hf z (h2 z hz).1
  rw [MetricBundle.read, LinearIsometryEquiv.norm_map]
  nlinarith [norm_nonneg (v z), mul_nonneg ha (sq_nonneg ‖v z‖)]

end FurtherProofs.InstantonKnot.IsParallelSymbol
