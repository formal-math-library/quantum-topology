/-
Infinite ends in necks of finite length.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TimeChange

/-!
# Ends in necks

A neck of finite length becomes an infinite end when a change of the time moves one of its
boundaries to infinity.

## Main definitions

* `FurtherProofs.Orbifold.endPlace r`: the place on a neck of the length `2 r + 7` at a time on
  the end.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace FurtherProofs.Orbifold

private theorem exists_endPlace {r : ℝ} (hr : 0 ≤ r) : ∃ φ : OpenPartialHomeomorph ℝ ℝ,
    φ.source = Ioi (-1) ∧ φ.target = Ioo (-(r + 4)) (r + 3) ∧ ContDiffOn ℝ ∞ φ φ.source ∧
      ContDiffOn ℝ ∞ φ.symm φ.target ∧ (∀ t ∈ φ.source, 0 < deriv φ t) ∧
        ∀ t ≤ 2 * r + 4, φ t = t - (r + 3) := by
  let f (v : ℝ) : ℝ := PropertyP.endTime (v - (r + 5 / 2)) + (2 * r + 5)
  have h0 {v : ℝ} (hv : v < r + 3) : v - (r + 5 / 2) < 1 / 2 := by linarith
  have h1 : ContDiffOn ℝ ∞ f (Iio (r + 3)) := (PropertyP.contDiffOn_endTime.comp
    (contDiffOn_id.sub contDiffOn_const) fun v hv => h0 hv).add contDiffOn_const
  have h2 {v : ℝ} (hv : v < r + 3) : 0 < deriv f v := by
    rw [deriv_add_const, deriv_comp_sub_const]
    exact one_pos.trans_le (PropertyP.one_le_deriv_endTime (h0 hv))
  obtain ⟨b, hs, ht, hb, hb'⟩ :=
    PropertyP.exists_smooth_inverse isOpen_Iio (convex_Iio _) h1 fun v hv => h2 hv
  have h3 {v : ℝ} (hv : v ≤ r + 2) : b v = v + (r + 3) := by
    rw [hb]
    show PropertyP.endTime (v - (r + 5 / 2)) + (2 * r + 5) = _
    rw [PropertyP.endTime_of_le (by linarith)]
    ring
  have h4 : b.target = univ := by
    refine ht ▸ eq_univ_of_forall fun w => ?_
    rcases le_or_gt w (2 * r + 5) with hw | hw
    · exact ⟨w - (r + 3), show w - (r + 3) < r + 3 by linarith, by
        rw [← hb, h3 (by linarith), sub_add_cancel]⟩
    · obtain ⟨s, hs, h⟩ := PropertyP.image_endTime.ge (show -1 / 2 < w - (2 * r + 5) by linarith)
      refine ⟨s + (r + 5 / 2), show s + (r + 5 / 2) < r + 3 by linarith [hs.2], ?_⟩
      show PropertyP.endTime (s + (r + 5 / 2) - (r + 5 / 2)) + (2 * r + 5) = w
      rw [add_sub_cancel_right, h, sub_add_cancel]
  have h5 : StrictMonoOn b (Iio (r + 3)) := hb ▸ strictMonoOn_of_deriv_pos (convex_Iio _)
    h1.continuousOn fun v hv => h2 (by simpa using hv)
  have h6 {t : ℝ} : t ∈ b.target := by rw [h4]; trivial
  have h7 : b (-(r + 4)) = -1 := by rw [h3 (by linarith)]; ring
  refine ⟨b.symm.restrOpen (Ioi (-1)) isOpen_Ioi, ?_, ?_, hb'.mono inter_subset_left,
    (hb ▸ hs ▸ h1 : ContDiffOn ℝ ∞ b b.source).mono inter_subset_left, fun t _ => ?_,
      fun t ht => ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source, b.symm_source, h4, univ_inter]
  · ext v
    show v ∈ b.source ∧ -1 < b v ↔ _
    rw [hs, and_comm]
    exact and_congr_left fun hv => by
      rw [← h7, h5.lt_iff_lt (show -(r + 4) < r + 3 by linarith) hv]
  · have h8 : b.symm t ∈ Iio (r + 3) := hs.subset (b.map_target h6)
    have h9 : HasDerivAt b (deriv f (b.symm t)) (b.symm t) := by
      rw [hb]
      exact ((h1.contDiffAt (isOpen_Iio.mem_nhds h8)).differentiableAt (by simp)).hasDerivAt
    exact (b.hasDerivAt_symm h6 (h2 h8).ne' h9).deriv ▸ inv_pos.2 (h2 h8)
  · have h8 := h3 (v := t - (r + 3)) (by linarith)
    rw [sub_add_cancel] at h8
    exact (congrArg b.symm h8.symm).trans
      (b.left_inv (hs ▸ show t - (r + 3) < r + 3 by linarith))

open Classical in
/-- The place at the time `t` on an end which lies in a neck of the length `2 r + 7`. -/
def endPlace (r : ℝ) : OpenPartialHomeomorph ℝ ℝ :=
  if hr : 0 ≤ r then (exists_endPlace hr).choose else .refl ℝ

variable {r : ℝ}

private theorem endPlace_spec (hr : 0 ≤ r) : (endPlace r).source = Ioi (-1) ∧
    (endPlace r).target = Ioo (-(r + 4)) (r + 3) ∧
      ContDiffOn ℝ ∞ (endPlace r) (endPlace r).source ∧
        ContDiffOn ℝ ∞ (endPlace r).symm (endPlace r).target ∧
          (∀ t ∈ (endPlace r).source, 0 < deriv (endPlace r) t) ∧
            ∀ t ≤ 2 * r + 4, endPlace r t = t - (r + 3) := by
  rw [endPlace, dif_pos hr]
  exact (exists_endPlace hr).choose_spec

theorem endPlace_source (hr : 0 ≤ r) : (endPlace r).source = Ioi (-1) := (endPlace_spec hr).1

theorem endPlace_target (hr : 0 ≤ r) : (endPlace r).target = Ioo (-(r + 4)) (r + 3) :=
  (endPlace_spec hr).2.1

theorem contDiffOn_endPlace (hr : 0 ≤ r) : ContDiffOn ℝ ∞ (endPlace r) (endPlace r).source :=
  (endPlace_spec hr).2.2.1

theorem contDiffOn_endPlace_symm (hr : 0 ≤ r) :
    ContDiffOn ℝ ∞ (endPlace r).symm (endPlace r).target :=
  (endPlace_spec hr).2.2.2.1

theorem deriv_endPlace_pos (hr : 0 ≤ r) {t : ℝ} (ht : -1 < t) : 0 < deriv (endPlace r) t :=
  (endPlace_spec hr).2.2.2.2.1 t (endPlace_source hr ▸ ht)

/-- Near the other boundary of the neck the time only moves. -/
theorem endPlace_of_le (hr : 0 ≤ r) {t : ℝ} (ht : t ≤ 2 * r + 4) :
    endPlace r t = t - (r + 3) :=
  (endPlace_spec hr).2.2.2.2.2 t ht

variable (hr : 0 ≤ r)
include hr

/-- The place grows with the time. -/
theorem strictMonoOn_endPlace : StrictMonoOn (endPlace r) (Ioi (-1)) :=
  strictMonoOn_of_deriv_pos (convex_Ioi _)
    (endPlace_source hr ▸ (contDiffOn_endPlace hr).continuousOn) fun t ht =>
      deriv_endPlace_pos hr (by simpa using ht)

/-- The end starts at the boundary of the neck. -/
theorem neg_lt_endPlace {t : ℝ} (ht : 0 < t) : -(r + 3) < endPlace r t := by
  have h := strictMonoOn_endPlace hr (show (-1 : ℝ) < 0 by norm_num) (show -1 < t by linarith) ht
  rwa [endPlace_of_le hr (by linarith), zero_sub] at h

/-- The places lie on the neck. -/
theorem endPlace_mem {t : ℝ} (ht : -1 < t) : endPlace r t ∈ Ioo (-(r + 4)) (r + 3) :=
  endPlace_target hr ▸ (endPlace r).map_source (endPlace_source hr ▸ ht)

/-- Each place on the neck is the place at a time on the end. -/
theorem exists_endPlace_eq {p : ℝ} (hp : -(r + 3) < p) (hp' : p < r + 3) :
    ∃ t, 0 < t ∧ endPlace r t = p := by
  have h1 : p ∈ (endPlace r).target := endPlace_target hr ▸ ⟨by linarith, hp'⟩
  have h2 := (endPlace r).right_inv h1
  refine ⟨_, not_le.1 fun h => ?_, h2⟩
  rw [endPlace_of_le hr (by linarith)] at h2
  linarith

end FurtherProofs.Orbifold
