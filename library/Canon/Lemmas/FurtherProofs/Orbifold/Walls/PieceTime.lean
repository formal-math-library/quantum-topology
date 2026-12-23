/-
The times of the ends of the parts of a four-orbifold between walls.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Joined
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Piece

/-!
# The times of the ends of a piece between walls

The time of the end at a wall is a function of the place on the neighbourhood of the wall.  It is
the same function for all walls with neighbourhoods of the same length.

## Main definition

* `FurtherProofs.Orbifold.placeTime r`: this function.

## Main result

* `FurtherProofs.Orbifold.IsPiece.endTime_eq`.
-/

open Set TopologicalSpace
open FurtherProofs.PropertyP (lateTime lateTime_lt_iff)

noncomputable section

namespace FurtherProofs.Orbifold

/-- The place on the neck before a time on the end. -/
theorem endPlace_lt_iff {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    endPlace r t < r ↔ t < 2 * r + 3 := by
  rw [← (strictMonoOn_endPlace hr.le).lt_iff_lt (show -1 < t by linarith)
    (show -1 < 2 * r + 3 by linarith), endPlace_of_le hr.le (t := 2 * r + 3) (by linarith),
    show 2 * r + 3 - (r + 3) = r by ring]

open Classical in
/-- The time of the end at a wall at the place `p`, if the neighbourhood of the wall has the length
`2 r + 8`. -/
def placeTime (r p : ℝ) : ℝ := if p ≤ -(r + 3) then -1 else lateTime ((endPlace r).symm p - 1)

theorem placeTime_of_le {r p : ℝ} (hp : p ≤ -(r + 3)) : placeTime r p = -1 := if_pos hp

/-- The times before the other boundary of the neck. -/
theorem placeTime_lt_iff {r p : ℝ} (hr : 0 < r) (hp : p < r + 3) :
    placeTime r p < 2 * r ↔ p < r := by
  rcases le_or_gt p (-(r + 3)) with h | h
  · rw [placeTime_of_le h]
    exact iff_of_true (by linarith) (by linarith)
  · obtain ⟨t, ht, rfl⟩ := exists_endPlace_eq hr.le h hp
    have h1 : t ∈ (endPlace r).source := (endPlace_source hr.le).superset (by
      linarith : (-1 : ℝ) < t)
    rw [endPlace_lt_iff hr ht, placeTime, if_neg h.not_ge, (endPlace r).left_inv h1,
      lateTime_lt_iff (by linarith)]
    constructor <;> intro <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

/-- **The time of the end at a wall** only depends on the place. -/
theorem IsPiece.endTime_eq {r : ℝ} (hr : 0 ≤ r) {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
    {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
    {w : ∀ k, Wall F (N k) r} {O : Opens M} {T₁ : MetricFrame I O 4} {F₁ : QuaternionBundle T₁}
    {W : F₁.Ends N ε} (h : IsPiece w W) (k : κ) {s : O → ℝ}
    (hs : IsEndTime (fun _ : Unit => (W.toEnd k).toEnd) s) (x : O) :
    s x = placeTime r (ε k * (w k).place x) := by
  have hε (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  rcases le_or_gt (ε k * (w k).place x) (-(r + 3)) with hx | hx
  · refine (hs.eq_neg_one x fun hx' => ?_).trans (if_pos hx).symm
    obtain ⟨-, hx' : x ∈ (W.endAt k).map.target⟩ := mem_iUnion.1 hx'
    exact ((h.mem_target_iff k hr).1 hx').not_ge hx
  · obtain ⟨t, ht, y, rfl⟩ := h.exists_map_eq k hr hx
    refine Eq.trans ?_ (if_neg hx.not_ge).symm
    rw [h.place_map k hr ht, (endPlace r).left_inv]
    · exact (hs.apply_map () (ε k * t, y) (((W.endAt k).mem_source_map _).2 (by rwa [hε]))).trans
        (congrArg (fun t => lateTime (t - 1)) (hε t))
    · rw [endPlace_source hr]
      exact (by linarith : -1 < t)

end FurtherProofs.Orbifold
