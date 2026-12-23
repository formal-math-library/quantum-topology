/-
Points of positive time lie on the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Joined

/-!
# Points of positive time lie on the ends

* `FurtherProofs.InstantonKnot.IsEndTime.exists_map_eq`: a point of positive time has coordinates
  on an end.
-/

open scoped ContDiff
open Set
open FurtherProofs.PropertyP (lateTime_pos_iff lateTime_of_ge)

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H L] [IsManifold I ∞ L] {T' : MetricFrame I L 4} {s : L → ℝ}

/-- The points of positive time lie on the ends. -/
theorem IsEndTime.exists_map_eq {κ η : Type*} {Φ : κ → T'.End J} {f : η → κ} {τ : L → ℝ}
    (hs : IsEndTime (fun k => Φ (f k)) s) (hΦ : IsEndSystem τ Φ)
    {x : L} (hx : 0 < s x) : ∃ k t y, 3 < (Φ (f k)).sign * t ∧ (Φ (f k)).map (t, y) = x ∧
      s x = (Φ (f k)).sign * t - 3 ∧ τ x = (Φ (f k)).sign * t := by
  have h1 : x ∈ ⋃ k, (Φ (f k)).map.target := by
    by_contra h
    linarith [hs.eq_neg_one x h]
  obtain ⟨k, hk⟩ := mem_iUnion.1 h1
  obtain ⟨⟨t, y⟩, hp, rfl⟩ : ∃ p ∈ (Φ (f k)).map.source, (Φ (f k)).map p = x :=
    ⟨_, (Φ (f k)).map.map_target hk, (Φ (f k)).map.right_inv hk⟩
  rw [hs.apply_map k _ hp, lateTime_pos_iff] at hx
  refine ⟨k, t, y, by linarith, rfl, ?_, hΦ.apply_map _ _ hp⟩
  rw [hs.apply_map k _ hp, lateTime_of_ge hx.le]
  ring

end FurtherProofs.InstantonKnot
