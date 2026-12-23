/-
Gauge transformations on an end which are stopped in time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.EndExtension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Transform
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.StopTime

/-!
# Gauge transformations which stop in time

A gauge transformation on a piece of an end is continued behind the piece so that it does not depend
on the time there.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_heldGauge`: the continuation.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The stopped times stay in an interval about `c`. -/
private theorem stopTime_mem_Ioo {c t : ℝ} (h : c - 1 < t) :
    stopTime (c + 3 / 4) (1 / 8) t ∈ Ioo (c - 1) (c + 1) := by
  rcases le_or_gt t (c + 3 / 4) with h1 | h1
  · rw [stopTime_of_le (by norm_num) h1]
    exact ⟨h, by linarith⟩
  · have h2 := stopTime_mem (d := 1 / 8) (by norm_num) h1.le
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M (n + 1)} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {e : T.End J} {F' : QuaternionBundle e.frame} {s : M → ℝ}
  {c d : ℝ}

/-- **Gauge transformations which stop in time.**  A gauge transformation on a piece of an end is
continued behind the piece so that it does not depend on the time there. -/
theorem QuaternionBundle.exists_heldGauge
    (hF : F'.toMetricBundle.cylinder.IsIdentification F.toMetricBundle e.map)
    (hs : ContMDiff I 𝓘(ℝ) ∞ s) (hd : 0 ≤ d)
    (hs1 : ∀ p, d < e.sign * p.1 → s (e.map p) = e.sign * p.1 - d)
    (hs2 : ∀ x, 0 < s x → ∃ p, d < e.sign * p.1 ∧ e.map p = x) (hc : 1 ≤ c) {w : M → ℍ[ℝ]}
    (hw : ∀ x, s x ∈ Ioo (c - 1) (c + 1) → F.IsSmoothAt w x ∧ ‖w x‖ = 1) :
    ∃ (u : M → ℍ[ℝ]) (v : e.Slice → ℍ[ℝ]), v ∈ F'.gaugeGroup ∧
      (∀ x, c - 1 < s x → F.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧ (∀ x, s x ≤ c + 3 / 4 → u x = w x) ∧
      ∀ x, c + 7 / 8 ≤ s x → u x = v (e.map.symm x).2 := by
  -- the point of the end at the time `t` over `y`
  set Q : ℝ → e.Slice → M := fun t y => e.map (e.sign * (t + d), y) with hQ
  have hsq (t : ℝ) : e.sign * (e.sign * t) = t := by rw [← mul_assoc, e.sign_mul_self, one_mul]
  have hmem {t : ℝ} (ht : 0 < t) (y : e.Slice) : (e.sign * (t + d), y) ∈ e.map.source := by
    rw [e.mem_source_map, hsq]
    linarith
  have hsQ {t : ℝ} (ht : 0 < t) (y : e.Slice) : s (Q t y) = t := by
    rw [hQ, hs1 _ (by rw [hsq]; linarith), hsq, add_sub_cancel_right]
  have hx {x : M} (h0 : 0 < s x) : x ∈ e.map.target ∧ Q (s x) (e.map.symm x).2 = x := by
    obtain ⟨p, hp, rfl⟩ := hs2 x h0
    have h1 : p ∈ e.map.source := (e.mem_source_map p).2 (hd.trans_lt hp)
    refine ⟨e.map.map_source h1, ?_⟩
    rw [e.map.left_inv h1, hs1 p hp]
    exact congrArg (fun t => e.map (t, p.2)) (by rw [sub_add_cancel, hsq])
  have hpos {t : ℝ} (ht : 0 < t) : 0 < stopTime (c + 3 / 4) (1 / 8) t := by
    rcases le_or_gt t (c + 3 / 4) with h1 | h1
    · rwa [stopTime_of_le (by norm_num) h1]
    · exact (sub_nonneg.2 hc).trans_lt (stopTime_mem_Ioo (by linarith)).1
  have hc0 {x : M} (h : c - 1 < s x) : 0 < s x := (sub_nonneg.2 hc).trans_lt h
  have hc34 : 0 < c + 3 / 4 := by linarith
  set R : M → M := fun x => Q (stopTime (c + 3 / 4) (1 / 8) (s x)) (e.map.symm x).2
  have hw1 (y : e.Slice) := hw (Q (c + 3 / 4) y) (by rw [hsQ hc34]; constructor <;> linarith)
  refine ⟨fun x => if 0 < s x then w (R x) else w x, fun y => w (Q (c + 3 / 4) y),
    ⟨fun k y hy => ?_, fun y => (hw1 y).2⟩, fun x hx' => ?_, fun x hx' => ?_, fun x hx' => ?_⟩
  · have h1 := (hF.contMDiffAt_read_comp_iff (f := w) (hmem hc34 y) (T.mem_source_index _)
      (show (e.sign * (c + 3 / 4 + d), y) ∈ e.frame.cylinder.source k from hy)).2 (hw1 y).1
    exact (h1.comp y (contMDiffAt_const.prodMk contMDiffAt_id)).contMDiffWithinAt
  · have h0 := hc0 hx'
    have h1 := hw (R x) (by rw [hsQ (hpos h0)]; exact stopTime_mem_Ioo hx')
    simp only [if_pos h0]
    refine ⟨?_, h1.2⟩
    have hR {y : M} (hy : 0 < s y) : (e.map.symm (R y)).2 = (e.map.symm y).2 := by
      show (e.map.symm (e.map _)).2 = _
      rw [e.map.left_inv (hmem (hpos hy) _)]
    have hl := e.frame.mem_source_index (e.map.symm x).2
    have h2 := (MetricFrame.End.isSmoothAt_iff hF (e.map.map_source (hmem (hpos h0) _))
      (l := e.frame.index (e.map.symm x).2) (by rw [hR h0]; exact hl) w).1 h1.1
    have h3 : ContMDiffAt I (𝓘(ℝ, ℝ).prod J) ∞
        (fun y => (e.sign * (stopTime (c + 3 / 4) (1 / 8) (s y) + d), (e.map.symm y).2)) x :=
      ((contDiff_const.mul ((contDiff_stopTime _ _).add contDiff_const)).contMDiff.comp hs x).prodMk
        (contMDiffAt_snd.comp x (e.isIdentification.contMDiffOn_symm.contMDiffAt
          (e.map.open_target.mem_nhds (hx h0).1)))
    have h4 := h2.comp x ((e.isIdentification.contMDiffAt (hmem (hpos h0) _)).comp x h3)
    refine (MetricFrame.End.isSmoothAt_iff hF (hx h0).1 hl _).2 (h4.congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_lt continuous_const hs.continuous).mem_nhds h0] with y hy
    simp only [if_pos (show 0 < s y from hy)]
    exact congrArg (fun z => F'.turn _ z (w (R y))) (hR hy).symm
  · by_cases h0 : 0 < s x
    · refine (if_pos h0).trans ?_
      show w (Q (stopTime (c + 3 / 4) (1 / 8) (s x)) _) = w x
      rw [stopTime_of_le (by norm_num) hx', (hx h0).2]
    · exact if_neg h0
  · refine (if_pos (hc0 (by linarith))).trans ?_
    show w (Q (stopTime (c + 3 / 4) (1 / 8) (s x)) _) = _
    rw [stopTime_of_ge (by norm_num) (by linarith)]

end FurtherProofs.InstantonKnot
