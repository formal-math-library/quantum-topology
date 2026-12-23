/-
Interior bounds for nonlinear first-order equations on manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PieceWeak
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Symbol
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Frame
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Gradient

/-!
# Interior bounds with a small multiple of the gradient

Let `D` be a first-order operator with a parallel Clifford symbol on sections of a bundle over a
four-manifold.  If `D v` is at most quadratic in `v`, up to a small multiple of the gradient of `v`,
then sections whose fourth powers have small integrals are small.

## Main result

* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_norm_le_of_gradient`.
-/

open MeasureTheory Set Manifold Metric
open scoped Manifold ContDiff ENNReal NNReal Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : MetricBundle T V}
  {F' : MetricBundle T W} {γ : Fin 4 → V →L[ℝ] W}

/-- The derivatives in a gauge differ from the covariant derivative by a multiple of the section. -/
private theorem norm_read_gradient_sub_le {k : T.Index} {x : T.piece k} {v : M → V}
    (hv : F.IsDiffAt v x) (i : Fin 4) :
    ‖F.forms.read k (F.gradient v) x i - frameDeriv (T.gaugeFrame k) i (fun y => F.read k v y) x‖ ≤
      ‖F.piecePotential k i x‖ * ‖v x‖ := by
  rw [MetricBundle.read_gradient hv, add_sub_cancel_left]
  exact ((F.piecePotential k i x).le_opNorm _).trans_eq
    (congrArg _ ((F.turn k x).norm_map (v x)))

/-- The covariant derivative is bounded by the derivatives in a gauge. -/
private theorem sum_norm_deriv_le {k : T.Index} {x : T.piece k} {v : M → V}
    (hv : F.IsDiffAt v x) : ∑ i, ‖F.deriv i v x‖ ≤
      4 * (∑ i, ‖frameDeriv (T.gaugeFrame k) i (fun y => F.read k v y) x‖ +
        (∑ i, ‖F.piecePotential k i x‖) * ‖v x‖) := by
  have h1 : ‖F.gradient v x‖ ≤ ∑ i, ‖F.forms.read k (F.gradient v) x i‖ := by
    refine ((F.forms.turn k x).norm_map (F.gradient v x)).symm.trans_le ?_
    rw [PiLp.norm_eq_of_L2]
    exact Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩
  calc ∑ i, ‖F.deriv i v x‖ ≤ ∑ _i : Fin 4, ‖F.gradient v x‖ :=
        Finset.sum_le_sum fun i _ => PiLp.norm_apply_le (F.gradient v x) i
    _ = 4 * ‖F.gradient v x‖ := by simp
    _ ≤ _ := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine mul_le_mul_of_nonneg_left (h1.trans (Finset.sum_le_sum fun i _ => ?_)) (by norm_num)
        exact (norm_le_norm_add_norm_sub' _ _).trans
          (add_le_add le_rfl (norm_read_gradient_sub_le hv i))

/-- The operator with constant coefficients in a gauge. -/
private theorem norm_sum_frameDeriv_le (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ)
    {k : T.Index} {x : T.piece k} {v : M → V} (hv : F.IsDiffAt v x) :
    ‖∑ i, γ i (frameDeriv (T.gaugeFrame k) i (fun y => F.read k v y) x)‖ ≤
      ‖∑ i, γ i (F.deriv i v x)‖ + (∑ i, ‖F.piecePotential k i x‖) * ‖v x‖ := by
  have h1 := (isParallelSymbol_iff.1 h).turn x.2 (F.gradient v x)
  simp only [ContinuousLinearMap.coe_coe, symbolMap_apply, MetricBundle.gradient_apply] at h1
  rw [← (F'.turn k x).norm_map (∑ i, γ i (F.deriv i v x)), h1]
  refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl ?_)
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← map_sub, hγ.norm_map, norm_sub_rev]
  exact norm_read_gradient_sub_le hv i

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {K O : Set M} {p : M}

/-- The bound near a point. -/
private theorem exists_nhds_norm_le [FiniteDimensional ℝ W] (h : IsParallelSymbol F F' γ)
    (hγ : IsDiracSymbol γ) (hO : IsOpen O) (hp : p ∈ O) : ∃ S ∈ 𝓝 p, ∃ ν : ℝ, 0 < ν ∧
      ∀ B δ : ℝ, 0 ≤ B → 0 < δ → ∃ ε : ℝ≥0, 0 < ε ∧ ∀ v : M → V, (∀ x ∈ O, F.IsSmoothAt v x) →
        (∀ x ∈ O, ‖∑ i, γ i (F.deriv i v x)‖ ≤
          B * (1 + ‖v x‖ + ‖v x‖ ^ 2) + ν * ∑ i, ‖F.deriv i v x‖) →
        eLpNorm v 4 (T.volume.restrict O) ≤ ε → ∀ x ∈ S, ‖v x‖ ≤ δ := by
  set k := T.index p
  have := Manifold.locallyCompact_of_finiteDimensional I (M := T.piece k)
  set x₀ : T.piece k := ⟨p, T.mem_source_index p⟩
  obtain ⟨L, hL, hxL, hLO⟩ := exists_compact_subset
    (hO.preimage (continuous_subtype_val (p := fun x => x ∈ T.piece k))) (show x₀ ∈ _ from hp)
  have hc : Continuous fun x : T.piece k => ∑ i, ‖F.piecePotential k i x‖ :=
    continuous_finsetSum _ fun i _ => (F.contMDiff_piecePotential k i).continuous.norm
  obtain ⟨b, hb⟩ := hL.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨a, R, c, Λ, C, X, ψ, hR, hR1, hc, hc1, hX, hN, hψ, hw⟩ :=
    exists_coordinateBall V (T.isLocalFrameOn_gaugeFrame k) isOpen_interior hxL (q := 4) (by simp)
  obtain ⟨ν, hν, hsmall⟩ := hγ.exists_norm_le_of_small_of_gradient hc hc1
  refine ⟨Subtype.val '' (ψ '' closedBall a (R / 2)),
    (T.isOpen_source k).isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hN,
    c * ν / 16, by positivity, fun B δ hB hδ => ?_⟩
  obtain ⟨ε₀, hε₀, hC⟩ := hsmall Λ R (B + (1 + c * ν / 4) * |b|) δ hR hR1 (by positivity) hδ
  set η : ℝ≥0 := min 1 ε₀.toNNReal
  have hη : 0 < η := lt_min one_pos (Real.toNNReal_pos.2 hε₀)
  refine ⟨η / (C + 1), by positivity, fun v hv hD hvε x hx => ?_⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hx
  have hvs (x : T.piece k) (hx : x ∈ interior L) : F.IsSmoothAt v x :=
    hv x (hLO (interior_subset hx))
  obtain ⟨w, hwc, hwq, hwv⟩ := hw (fun y => F.read k v y) fun x hx =>
    (contMDiffAt_subtype_iff.2 (((MetricBundle.isSmoothAt_iff x.2).1 (hvs x hx)).of_le
      (by simp))).contMDiffWithinAt
  have hwn (z) (hz : z ∈ ball a R) : ‖w z‖ = ‖v (ψ z)‖ := by
    rw [(hwv z hz).1]
    exact (F.turn k (ψ z)).norm_map _
  rw [← hwn y (closedBall_subset_ball (by linarith) hy)]
  refine hC X w a hX hwc (fun z hz => ?_) ?_ y hy
  · have h1 := norm_sum_frameDeriv_le h hγ (hvs _ (hψ hz)).isDiffAt
    have h2 := sum_norm_deriv_le (hvs _ (hψ hz)).isDiffAt
    have h3 := hD _ (hLO (interior_subset (hψ hz)))
    have h4 := (le_abs_self _).trans ((hb _ (interior_subset (hψ hz))).trans (le_abs_self b))
    have h5 : ∑ j, ‖fderiv ℝ w z (X j z)‖ ≤ 4 * (c⁻¹ * ‖fderiv ℝ w z‖) := by
      refine (Finset.sum_le_sum fun j _ => ?_).trans_eq
        (show ∑ _j : Fin 4, c⁻¹ * ‖fderiv ℝ w z‖ = _ by simp)
      refine ((fderiv ℝ w z).le_opNorm _).trans ?_
      rw [mul_comm]
      gcongr
      simpa using hX.norm_sum_le z hz (EuclideanSpace.single j 1)
    simp only [(hwv z hz).2, hwn z hz] at h5 ⊢
    set q := ‖v (ψ z)‖
    have hq : 0 ≤ q := norm_nonneg _
    have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ c * ν / 16)
    have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ c * ν / 4)
    have h8 : c * ν / 4 * (4 * (c⁻¹ * ‖fderiv ℝ w z‖)) = ν * ‖fderiv ℝ w z‖ := by
      field_simp
    have h9 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hq)
      (by positivity : 0 ≤ 1 + c * ν / 4)
    have h10 : 0 ≤ (1 + c * ν / 4) * |b| * (1 + q ^ 2) := by positivity
    linarith
  · have h1 : eLpNorm (fun y : T.piece k => F.read k v y) 4
        ((frameVolume (T.gaugeFrame k)).restrict (interior L)) ≤
          eLpNorm v 4 (T.volume.restrict O) :=
      calc _ = eLpNorm (fun y : T.piece k => F.read k (O.indicator v) y) 4
              ((frameVolume (T.gaugeFrame k)).restrict (interior L)) := eLpNorm_congr_ae
            (ae_restrict_of_forall_mem isOpen_interior.measurableSet fun x hx =>
              congrArg (F.turn k x) (indicator_of_mem (s := O) (hLO (interior_subset hx)) v).symm)
        _ ≤ eLpNorm (O.indicator v) 4 T.volume :=
          (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (F.eLpNorm_read_le k _ 4)
        _ = _ := eLpNorm_indicator_eq_eLpNorm_restrict hO.measurableSet
    have h2 : eLpNorm w 4 (volume.restrict (ball a R)) ≤ η := by
      refine (hwq.trans (mul_le_mul_right (h1.trans hvε) _)).trans ?_
      rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, mul_div_assoc']
      refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
      rw [mul_comm]
      gcongr
      exact le_self_add
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)
      ⟨hwc.continuous.aestronglyMeasurable, h2.trans_lt ENNReal.coe_lt_top⟩,
      ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff η.coe_nonneg, ENNReal.toReal_ofNat,
      Real.rpow_inv_le_iff_of_pos (by positivity) η.coe_nonneg (by norm_num)] at h2
    norm_cast at h2
    refine h2.trans ?_
    push_cast
    have h3 : (η : ℝ) ≤ ε₀ := by
      rw [← Real.coe_toNNReal _ hε₀.le]
      exact_mod_cast min_le_right _ _
    exact (pow_le_of_le_one η.coe_nonneg (by exact_mod_cast min_le_left _ _) (by norm_num)).trans h3

/-- **The interior bound for quadratic inequalities** up to a small multiple of the derivatives. -/
theorem IsParallelSymbol.exists_norm_le_of_gradient [FiniteDimensional ℝ W]
    (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ) (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) : ∃ ν : ℝ, 0 < ν ∧ ∀ B δ : ℝ, 0 ≤ B → 0 < δ → ∃ ε : ℝ≥0, 0 < ε ∧ ∀ v : M → V,
      (∀ x ∈ O, F.IsSmoothAt v x) →
      (∀ x ∈ O, ‖∑ i, γ i (F.deriv i v x)‖ ≤
        B * (1 + ‖v x‖ + ‖v x‖ ^ 2) + ν * ∑ i, ‖F.deriv i v x‖) →
      eLpNorm v 4 (T.volume.restrict O) ≤ ε → ∀ x ∈ K, ‖v x‖ ≤ δ := by
  refine hK.induction_on (p := fun S => ∃ ν : ℝ, 0 < ν ∧ ∀ B δ : ℝ, 0 ≤ B → 0 < δ →
      ∃ ε : ℝ≥0, 0 < ε ∧ ∀ v : M → V, (∀ x ∈ O, F.IsSmoothAt v x) →
      (∀ x ∈ O, ‖∑ i, γ i (F.deriv i v x)‖ ≤
        B * (1 + ‖v x‖ + ‖v x‖ ^ 2) + ν * ∑ i, ‖F.deriv i v x‖) →
      eLpNorm v 4 (T.volume.restrict O) ≤ ε → ∀ x ∈ S, ‖v x‖ ≤ δ)
    ⟨1, one_pos, fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ _ _ hx => hx.elim⟩⟩
    (fun S S' hS ⟨ν, hν, h'⟩ => ⟨ν, hν, fun B δ hB hδ => ?_⟩)
    (fun S S' ⟨ν, hν, h'⟩ ⟨ν', hν', h''⟩ => ⟨min ν ν', lt_min hν hν', fun B δ hB hδ => ?_⟩)
    fun p hp => ?_
  · obtain ⟨ε, hε, hC⟩ := h' B δ hB hδ
    exact ⟨ε, hε, fun v hv hD hvε x hx => hC v hv hD hvε x (hS hx)⟩
  · obtain ⟨ε, hε, hC⟩ := h' B δ hB hδ
    obtain ⟨ε', hε', hC'⟩ := h'' B δ hB hδ
    have hmono (v : M → V) {m m' : ℝ} (hm : m ≤ m') (x : M) :
        B * (1 + ‖v x‖ + ‖v x‖ ^ 2) + m * ∑ i, ‖F.deriv i v x‖ ≤
          B * (1 + ‖v x‖ + ‖v x‖ ^ 2) + m' * ∑ i, ‖F.deriv i v x‖ := by gcongr
    refine ⟨min ε ε', lt_min hε hε', fun v hv hD hvε x hx => ?_⟩
    rcases hx with hx | hx
    · exact hC v hv (fun x hx => (hD x hx).trans (hmono v (min_le_left _ _) x))
        (hvε.trans (by exact_mod_cast min_le_left _ _)) x hx
    · exact hC' v hv (fun x hx => (hD x hx).trans (hmono v (min_le_right _ _) x))
        (hvε.trans (by exact_mod_cast min_le_right _ _)) x hx
  · obtain ⟨S, hS, h'⟩ := exists_nhds_norm_le h hγ hO (hKO hp)
    exact ⟨S, mem_nhdsWithin_of_mem_nhds hS, h'⟩

end FurtherProofs.InstantonKnot
