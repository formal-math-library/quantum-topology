/-
The links of a cube as walls in the turned metric.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Stretched
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.TurnedGraphs
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.WithSteps

/-!
# The links of a cube in the turned metric

## Main results

* `FurtherProofs.SingularCube.SaddleCube.Realization.IsTurned.exists_wall`: in the turned metric
  of a cube the links are walls along the graphs with the given steps.
* `FurtherProofs.SingularCube.SaddleCube.Realization.IsTurned.exists_isCompact`: the metric is
  only turned on a compact set, off the last links.
-/

open Manifold Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {N m : ℕ} {X : SaddleCube N} {R : X.Realization (m + 1)}
  {s : Fin N → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯} {α : ℝ} {κ : ℝ × S3 → ℝ} {G : R.frame.Stretch}
  {φ : ℝ × S3 → ℝ}

/-- Where a graph changes its side of the early sheet of a neck, it grows with the steps. -/
private theorem outerLevel_le_innerLevel (v : Fin N → Fin (m + 2)) {k : Fin N} {j : Fin m} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : |outerLevel v + t * (innerLevel v k - outerLevel v) -
      (eventTime k j.succ - 3)| < 4) : outerLevel v ≤ innerLevel v k := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  by_contra! h3
  have h4 : 0 ≤ (1 - t) * (outerLevel v - innerLevel v k) :=
    mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 h3.le)
  have h5 : 0 ≤ t * (outerLevel v - innerLevel v k) := mul_nonneg ht.1 (sub_nonneg.2 h3.le)
  obtain h6 | h6 := le_or_gt (v k) j.succ.castSucc
  · linarith [eventTime_add_ten_le h6]
  · linarith [outerLevel_add_nine_le (j := j.succ) (by simp) (Fin.castSucc_lt_iff_succ_le.1 h6)]

/-- **The links in the turned metric** of a cube are walls along the graphs with the steps `s`. -/
theorem SaddleCube.Realization.IsTurned.exists_wall (h : R.IsTurned s α κ G φ) (hs : X.AreSteps s)
    {r : ℝ} (hr : -4 < r) (v : Fin N → Fin (m + 2)) :
    ∃ K : Wall (R.bundle.stretch G) (R.slice (pictures v)).datum r,
      (∀ p : ℝ × S3, K.place p = 4 * (r + 4) * (p.1 - (R.withSteps hs).graph v p.2)) ∧
      (∀ p, K.map p = ((R.withSteps hs).graph v (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1,
        R.homeo _ p.2)) ∧
      ∀ p : ℝ × S3, p ∈ K.core → |p.1 - (R.withSteps hs).graph v p.2| < 1 := by
  let g := (R.withSteps hs).graph v
  have hgs {k : Fin N} {y : S3} (hy : s k y ∈ Ioo (0 : ℝ) 1) :
      g y = outerLevel v + s k y * (innerLevel v k - outerLevel v) :=
    R.withSteps_graph_eq hs v fun l hl hy' => hs.notMem_ball hy hl (image_mono
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))) hy')
  obtain ⟨A, c, hc, hcp, hA, -, hA'⟩ := h.exists_stretch_graph hs (v := v) (f := g)
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
    (fun p hp => (R.withSteps hs).mem_stillRegion v p hp.le) fun k j y hy hgy => by
      refine ⟨outerLevel v, innerLevel v k - outerLevel v, sub_nonneg.2
        (outerLevel_le_innerLevel v (j := j) (Ioo_subset_Icc_self hy) ?_), ?_⟩
      · rw [← hgs hy]
        linarith
      · filter_upwards [(s k).contMDiff.continuous.continuousAt.eventually
          (isOpen_Ioo.mem_nhds hy)] with z hz
        rw [mul_comm]
        exact hgs hz
  have hg : Continuous g := g.contMDiff.continuous
  obtain ⟨K, hK, hK', hKm⟩ := exists_wall_of_stretch (N := (R.slice (pictures v)).datum) two_pos hc
    hA hA' (f := fun p : ℝ × S3 => p.1 - g p.2) (by fun_prop) (fun p _ => by
      rw [hcp]
      exact add_sub_cancel_left _ _) (fun (p : ℝ × S3) hp => by
      have h1 : (p.1 - g p.2, (R.homeo (pictures v)).symm p.2) ∈ c.source := by
        rw [hc]
        exact ⟨abs_lt.1 hp, mem_univ _⟩
      have h2 := c.map_source h1
      rw [hcp] at h2
      simpa using h2) hr
  refine ⟨K, fun p => (hK p).trans ?_, fun p => (hKm p).trans ?_, fun p hp => ?_⟩
  · ring
  · rw [hcp, show 2 / (8 * (r + 4)) = 1 / (4 * (r + 4)) by
      rw [show 8 * (r + 4) = 2 * (4 * (r + 4)) by ring, ← div_div, div_self two_ne_zero]]
  · exact (hK' p hp).trans_eq (by norm_num)

/-- **The metric is only turned on a compact set**, which lies before the links that show the
pictures `0` and `1`. -/
theorem SaddleCube.Realization.IsTurned.exists_isCompact (h : R.IsTurned s α κ G φ)
    (hs : X.AreSteps s) : ∃ D : Set (ℝ × S3), IsCompact D ∧
      (∀ p ∉ D, G.toFun p = 1 + (κ p - 1) • Matrix.single 0 0 1) ∧
      ∀ v : Fin N → Fin (m + 2), (∀ i, (v i : ℕ) ≤ 1) → ∀ p ∈ D,
        p.1 + 1 < (R.withSteps hs).graph v p.2 := by
  refine ⟨⋃ z : Fin N × Fin m, Icc (eventTime z.1 z.2.succ - 4) (eventTime z.1 z.2.succ - 2) ×ˢ
    (X.ball z.1 '' Metric.closedBall 0 (3 / 2)), isCompact_iUnion fun z => isCompact_Icc.prod
      ((isCompact_closedBall _ _).image
        (X.isSaddleCube.isLocalDiffeomorph z.1).contMDiff.continuous), fun p hp =>
    h.toFun_eq_of_eq_zero (by_contra fun h0 => ?_), fun v hv p hp => ?_⟩
  · obtain ⟨k, j, hj, hk⟩ := h.exists_abs_lt h0
    obtain ⟨q, -, hq, hqp⟩ := hs.exists_ball_eq hk
    have h1 := abs_lt.1 hj
    exact hp (mem_iUnion.2 ⟨(k, j), ⟨by linarith, by linarith⟩, q,
      mem_closedBall_zero_iff.2 hq.le, hqp⟩)
  · obtain ⟨⟨k, j⟩, hp, hk⟩ := mem_iUnion.1 hp
    have h1 := hs.mem_Icc k p.2
    have h2 : v k ≤ j.succ.castSucc := Fin.le_def.2 ((hv k).trans (by simp))
    rw [R.withSteps_graph_eq hs v fun l hl hy => disjoint_left.1 (X.disjoint hl) (image_mono
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))) hy)
      (image_mono (Metric.closedBall_subset_closedBall (by norm_num)) hk)]
    linarith [hp.2, mul_nonneg h1.1 (sub_nonneg.2 (eventTime_add_ten_le h2)), mul_nonneg
      (sub_nonneg.2 h1.2) (sub_nonneg.2 (eventTime_add_le (fun i _ => hv i)
        (fun i _ => (hv i).trans one_le_two) h2))]

end FurtherProofs.SingularCube
