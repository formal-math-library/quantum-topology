/-
The metrics of a sum along a circle of latitude which is close to a vertex of the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CompositeIsometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Frozen
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.VertexMotion
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Core
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Filling

/-!
# Metrics near a vertex

A cylinder and the projective plane are joined along a circle of latitude, which shrinks to a vertex
of the plane.  Off the line opposite to the vertex the metrics of the sum stay nearly conformal to
each other.

## Main result

* `FurtherProofs.InstantonKnot.LatitudeSum.exists_condition_metric_le`
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Manifold Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot

open Circuit

/-- The metrics which are flat near the circles of latitude are nearly conformal to the metric of
Fubini and Study. -/
theorem exists_condition_le_of_isFrozen {R : ℝ} (hR : R < 1 / 32) :
    ∃ b, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ G, IsFrozen t R G → ∀ x, condition (G.toFun x) ≤ b := by
  have hy {y : EuclideanSpace ℝ (Fin 3)} (h : ‖y‖ ≤ 4 * R) : ‖y‖ < 1 / 8 := h.trans_lt (by linarith)
  have h1 : ContinuousOn
      (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => condition (latitudeMatrix z.1 z.2))
      (Icc 0 1 ×ˢ Metric.closedBall 0 (4 * R)) := fun z hz => by
    have h2 := hy (mem_closedBall_zero_iff.1 hz.2)
    refine (continuousAt_condition ((det_latitudeMatrix hz.1 h2).trans_ne
      one_ne_zero)).comp_continuousWithinAt
        (f := fun z : ℝ × EuclideanSpace ℝ (Fin 3) => latitudeMatrix z.1 z.2)
        (continuousWithinAt_pi.2 fun i => continuousWithinAt_pi.2 fun j => ?_)
    exact ((contDiffOn_latitudeMatrix i j).continuousOn z ⟨hz.1, h2⟩).mono fun w hw =>
      ⟨hw.1, hy (mem_closedBall_zero_iff.1 hw.2)⟩
  obtain ⟨b, hb⟩ := (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn h1
  refine ⟨max (b * b) (4 ^ 2), fun t ht G hG x => ?_⟩
  by_cases hx : x ∈ latitudeTube t (4 * R)
  · refine le_trans ?_ (le_max_left _ _)
    rw [← condition_mul_of_mem (latitudeFrame.turn_mem none x),
      ← condition_mul_transpose_of_mem (latitudeFrame.turn_mem none x)]
    refine (congrArg condition (hG.turned_eq hx)).trans_le ?_
    set y := latitudeCoord t x
    have hs := Real.smoothTransition.nonneg ((‖y‖ ^ 2 / (4 * R ^ 2) - 1) / 3)
    have hs' := Real.smoothTransition.le_one ((‖y‖ ^ 2 / (4 * R ^ 2) - 1) / 3)
    have h2 {y' : EuclideanSpace ℝ (Fin 3)} (h : ‖y'‖ ≤ 4 * R) :
        condition (latitudeMatrix t y') ≤ b :=
      (le_abs_self _).trans (hb (t, y') ⟨Ioo_subset_Icc_self ht, mem_closedBall_zero_iff.2 h⟩)
    have h3 : ‖Real.smoothTransition ((‖y‖ ^ 2 / (4 * R ^ 2) - 1) / 3) • y‖ ≤ 4 * R := by
      rw [norm_smul, Real.norm_of_nonneg hs]
      exact (mul_le_of_le_one_left (norm_nonneg y) hs').trans hx.2
    rw [frozenMatrix]
    refine (condition_mul_le _ _).trans ?_
    rw [condition_inv ((det_latitudeMatrix (Ioo_subset_Icc_self ht) (hy h3)).trans_ne one_ne_zero)]
    exact mul_le_mul (h2 h3) (h2 hx.2) (condition_nonneg _) ((condition_nonneg _).trans (h2 h3))
  · rw [hG.eq_one hx, condition_one]
    exact le_max_right _ _

namespace LatitudeSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {N : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} (D : LatitudeSum W) {j : Fin 3}

/-- Off the opposite line the metrics on the plane are nearly conformal to a fixed one. -/
theorem exists_condition_planeMetric_le (hj : j ≠ 2) {C : Set ProjectivePlane} (hC : IsCompact C)
    (hCj : ∀ p ∈ C, share j p ≠ 0) :
    ∃ b, ∀ᶠ s in comap Real.sigmoid (𝓝 ((j : ℕ) : ℝ)), ∀ p ∈ C,
      condition ((D.planeMetric s).toFun p) ≤ b := by
  obtain ⟨b, hb⟩ := D.isLatitudeMotion.exists_condition_derivMatrix_le hj hC hCj D.frame
  obtain ⟨b', hb'⟩ := exists_condition_le_of_isFrozen D.width_lt
  refine ⟨b' * b, eventually_comap.2 ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.1 hb] with t ht s hs p hp
  have hs0 : t ∈ Ioo 0 1 := hs ▸ ⟨s.sigmoid_pos, s.sigmoid_lt_one⟩
  obtain ⟨G₀, G, hG₀, hG, h⟩ := (D.isLatitude s).exists_isIsometry
  have h1 : 0 < latitudeScale t := mul_pos (mul_pos four_pos hs0.1) (sub_pos.2 hs0.2)
  refine (h.condition_le (mem_univ p)).trans (mul_le_mul ?_ ?_ (condition_nonneg _) ?_)
  · rw [hG, condition_smul (Real.sqrt_pos.2 (hs ▸ h1)).ne' (G₀.det_pos _).ne']
    exact hb' t hs0 G₀ (hs ▸ hG₀) _
  · exact hs ▸ ht hs0 p hp
  · exact (condition_nonneg _).trans (hb' t hs0 G₀ (hs ▸ hG₀) p)

/-- The part of a compact set off the opposite line which lies in the plane is compact. -/
theorem exists_isCompact_inner [T2Space M] {K : Set M} (hK : IsCompact K)
    (hKj : Disjoint K (D.line j)) : ∃ C, IsCompact C ∧ C ⊆ D.sum.inner.source ∧
      (∀ p ∈ C, share j p ≠ 0) ∧
        ∀ p ∉ (D.tube 0).core (2 * D.width), D.sum.inner p ∈ K → p ∈ C := by
  have h1 : D.sum.radius 0 < 2 * D.width := by
    linarith [D.radius_lt, D.sum.radius_pos, D.sum.strictMono_radius (by decide : (0 : Fin 3) < 2)]
  set B := (D.tube 0).map '' {v | v.2 ∈ Metric.ball 0 (2 * D.width)} with hB
  have hBs : Bᶜ ⊆ D.sum.inner.source := by
    rw [D.sum.source_inner, hB, D.map_tube, compl_subset_compl]
    exact image_mono fun v hv => mem_ball_zero_iff.2 (lt_of_le_of_lt hv h1)
  refine ⟨Bᶜ ∩ D.sum.inner ⁻¹' K, ((D.sum.inner.continuousOn.mono hBs).preimage_isClosed_of_isClosed
    ((D.tube 0).isOpen_image_ball one_ne_zero le_rfl).isClosed_compl hK.isClosed).isCompact,
    inter_subset_left.trans hBs, fun p hp h => disjoint_left.1 hKj hp.2 ⟨p, ⟨hBs hp.1, h⟩, rfl⟩,
    fun p hp hpK => ⟨fun ⟨v, hv, h⟩ => hp ⟨v, (mem_ball_zero_iff.1 hv).le, h⟩, hpK⟩⟩

/-- **Off the opposite line the metrics of the sum are nearly conformal** to a fixed one. -/
theorem exists_condition_metric_le [T2Space M] (hj : j ≠ 2) {K : Set M} (hK : IsCompact K)
    (hKj : Disjoint K (D.line j)) : ∃ b, ∀ᶠ s in comap Real.sigmoid (𝓝 ((j : ℕ) : ℝ)), ∀ x ∈ K,
      condition ((D.metric s).toFun x) ≤ b := by
  obtain ⟨C, hC, hCs, hCj, hCK⟩ := D.exists_isCompact_inner hK hKj
  obtain ⟨b₁, hb₁⟩ := (D.metric 0).exists_condition_le hK
  obtain ⟨b₂, hb₂⟩ := (D.planeMetric 0).exists_condition_le hC
  obtain ⟨b₃, hb₃⟩ := D.exists_condition_planeMetric_le hj hC hCj
  refine ⟨max b₁ (b₃ * (b₂ * b₁)), ?_⟩
  filter_upwards [hb₃] with s hs x hx
  by_cases hx' : x ∈ D.sum.inner '' ((D.tube 0).core (2 * D.width))ᶜ
  · refine le_trans ?_ (le_max_right _ _)
    obtain ⟨p, hp, rfl⟩ := hx'
    have hpC := hCK p hp hx
    have h1 (s : ℝ) :=
      (D.isSplit one_pos s).isIdentification_inner.isIsometry.exists_mul_derivMatrix_eq (hCs hpC)
    obtain ⟨R, hR, h2⟩ := h1 s
    obtain ⟨R₀, hR₀, h3⟩ := h1 0
    have h4 := ((D.planeMetric 0).det_pos p).ne'
    have h5 := congrArg (((D.planeMetric 0).toFun p)⁻¹ * ·) h3
    beta_reduce at h5
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h4.isUnit, one_mul] at h5
    have h6 := (condition_mul_le _ _).trans (mul_le_mul ((condition_inv h4).trans_le (hb₂ p hpC))
      ((condition_mul_of_mem hR₀ _).trans_le (hb₁ _ hx)) (condition_nonneg _)
        ((condition_nonneg _).trans (hb₂ p hpC)))
    rw [← h5] at h6
    rw [← condition_mul_of_mem hR, ← h2]
    exact (condition_mul_le _ _).trans (mul_le_mul (hs p hpC) h6 (condition_nonneg _)
      ((condition_nonneg _).trans (hs p hpC)))
  · rw [D.metric_congr s 0 hx']
    exact (hb₁ x hx).trans (le_max_left _ _)

end LatitudeSum

end FurtherProofs.InstantonKnot
