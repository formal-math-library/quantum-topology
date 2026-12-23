/-
The part of a manifold with ends before a time on a neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LimitsBefore
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Joined

/-!
# The part before a time on a neck

Some ends of a four-manifold belong to a neck.  The time on the neck starts at the time three of
these ends, so what is before a time on the neck is before a time on these ends.

## Main results

* `FurtherProofs.InstantonKnot.IsEndTime.mem_beforeOn`,
  `FurtherProofs.InstantonKnot.IsEndTime.le_of_mem_beforeOn`: the part before a time on the neck.
* `FurtherProofs.InstantonKnot.IsEndTime.abs_sub_lt_iff`: slabs in the neck.
-/

open scoped Manifold ContDiff
open Set Manifold

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {L : Type*} [TopologicalSpace L] [ChartedSpace H L]
  [IsManifold I ∞ L] {T : MetricFrame I L 4} {F : QuaternionBundle T} {s : L → ℝ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}

/-- **The part before a time on the neck** is before a time on the ends which belong to it. -/
theorem IsEndTime.mem_beforeOn {f : η → κ} (hs : IsEndTime (fun k => (W.toEnd (f k)).toEnd) s)
    {t : ℝ} (ht : 3 ≤ t) {x : L} (hx : s x < t - 3) : x ∈ W.beforeOn (range f) t := by
  rintro _ ⟨k, rfl⟩ ⟨h1, h2⟩
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (W.endAt (f k)).map.source, (W.endAt (f k)).map p = x :=
    ⟨_, (W.endAt (f k)).map.map_target h1, (W.endAt (f k)).map.right_inv h1⟩
  have h3 : t ≤ ε (f k) * p.1 :=
    (show t ≤ W.time _ from h2).trans_eq (W.isEndSystem.apply_map _ p hp)
  have h4 : s ((W.endAt (f k)).map p) = PropertyP.lateTime (ε (f k) * p.1 - 1) :=
    hs.apply_map k p hp
  rw [h4, PropertyP.lateTime_of_ge (by linarith)] at hx
  linarith

/-- What is before a time on the ends is before this time on the neck. -/
theorem IsEndTime.le_of_mem_beforeOn {f : η → κ}
    (hs : IsEndTime (fun k => (W.toEnd (f k)).toEnd) s) {t : ℝ} (ht : 3 ≤ t) {x : L}
    (hx : x ∈ W.beforeOn (range f) t) : s x ≤ t - 3 := by
  by_cases h : x ∈ ⋃ k, (W.endAt (f k)).map.target
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    have h1 : W.time x < t := not_le.1 fun h1 => hx _ ⟨k, rfl⟩ ⟨hk, h1⟩
    obtain ⟨p, hp, rfl⟩ := (W.endAt (f k)).map.image_source_eq_target.ge hk
    have h2 : ε (f k) * p.1 < t := (W.isEndSystem.apply_map _ p hp).symm.trans_lt h1
    have h3 : s ((W.endAt (f k)).map p) = PropertyP.lateTime (ε (f k) * p.1 - 1) :=
      hs.apply_map k p hp
    rw [h3]
    refine (PropertyP.monotone_lateTime (by linarith : _ ≤ t - 1)).trans_eq ?_
    rw [PropertyP.lateTime_of_ge (by linarith)]
    ring
  · exact (hs.eq_neg_one x h).trans_le (by linarith)

/-- **A slab in the neck** consists of slabs in the ends which belong to it. -/
theorem IsEndTime.abs_sub_lt_iff {f : η → κ} (hs : IsEndTime (fun k => (W.toEnd (f k)).toEnd) s)
    {t : ℝ} (ht : 4 ≤ t) {x : L} :
    |s x - (t - 3)| < 1 ↔ ∃ k, x ∈ W.piece (f k) (Ioo (t - 1) (t + 1)) := by
  have h0 : Ioo (t - 1) (t + 1) ⊆ Ioi 0 := fun a ha => (show 0 < a by linarith [ha.1])
  have h1 (k : η) (p : ℝ × (N (f k)).Slice) (hp : 0 < ε (f k) * p.1) :
      s ((W.endAt (f k)).map p) = PropertyP.lateTime (ε (f k) * p.1 - 1) :=
    hs.apply_map k p (((W.endAt (f k)).mem_source_map p).2 hp)
  constructor
  · intro hx
    obtain ⟨h2, h3⟩ := abs_lt.1 hx
    have h4 : x ∈ ⋃ k, (W.endAt (f k)).map.target := by
      by_contra h
      linarith [hs.eq_neg_one x h]
    obtain ⟨k, hk⟩ := mem_iUnion.1 h4
    obtain ⟨p, hp, rfl⟩ := (W.endAt (f k)).map.image_source_eq_target.ge hk
    have hp0 := ((W.endAt (f k)).mem_source_map p).1 hp
    rw [h1 k p hp0] at h2 h3
    have h5 : 0 < PropertyP.lateTime (ε (f k) * p.1 - 1) := by linarith
    rw [PropertyP.lateTime_of_ge (PropertyP.lateTime_pos_iff.1 h5).le] at h2 h3
    exact ⟨k, (QuaternionBundle.Ends.mem_piece_iff h0).2 ⟨p, ⟨by linarith, by linarith⟩, rfl⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨p, hp, rfl⟩ := (QuaternionBundle.Ends.mem_piece_iff h0).1 hk
    rw [h1 k p (h0 hp), PropertyP.lateTime_of_ge (by linarith [hp.1]), abs_lt]
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩

end FurtherProofs.InstantonKnot
