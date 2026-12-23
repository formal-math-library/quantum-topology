/-
The word of the disc with two positive punctures at the chords between the ellipse and a point.
-/
import Canon.KnotContact.LinkWord
import Canon.Lemmas.KnotContact.MixedStrip

/-!
# The word of the strip with two positive ends

* `KnotContact.hasKnotWord_mixedStrip`: for capping paths with `k` turns along the knot at the end
  of the arc on the torus, the class of this arc is `(-k, 0)`.
-/

noncomputable section

namespace KnotContact

open scoped Topology
open Filter

/-- The capping paths without turns along the knot. -/
def vertexCoord (c : LinkChord ellipse axisPoint) (b : Bool) : ℝ × ℝ :=
  vertexPoint 0 (c.endAt b)

theorem isEndCoordinates_vertexCoord :
    IsEndCoordinates ellipse vertexNormal axisPoint vertexCoord :=
  ⟨isSeifertNormal_vertexNormal, fun _ _ hb => torusPoint_vertexPoint 0 hb⟩

theorem arc_zero_mixedStrip (j : Fin (mixedStrip.arity + 1)) (hj : (j : ℕ) = 0) :
    mixedStrip.arc j = Set.Iio 0 := by
  ext s
  constructor
  · exact fun hs => (hs ⟨0, Nat.one_pos⟩).2 (by simp [hj])
  · exact fun hs i => ⟨fun h => absurd h (by omega), fun _ => hs⟩

theorem hasArcClass_mixedStrip (k : ℤ) (j : Fin (mixedStrip.arity + 1)) (hj : (j : ℕ) = 0) :
    mixedStrip.HasArcClass vertexNormal (fun c b => vertexPoint k (c.endAt b)) j (Multiplicative.ofAdd (-k, 0)) := by
  refine ⟨isSeifertNormal_vertexNormal, ⟨isSeifertNormal_vertexNormal, fun _ _ hb =>
    torusPoint_vertexPoint k hb⟩, mixedLift, ?_, ?_, ?_, ?_⟩
  · rw [arc_zero_mixedStrip j hj]
    exact continuousOn_mixedLift
  · rw [arc_zero_mixedStrip j hj]
    exact fun s hs => mixedLift_spec hs
  · simp only [LinkDisc.arcBegin, LinkDisc.arcSource, hj, lt_irrefl, dite_false]
    simpa [LinkChord.endAt, show mixedStrip.top = toVertex from rfl,
      (vertexPoint_apply k).1] using tendsto_mixedLift_atBot
  · simp only [LinkDisc.arcEnd, LinkDisc.arcTarget, hj,
      show 0 < mixedStrip.arity from Nat.one_pos, dite_true]
    have e : Real.pi / 2 + k * (2 * Real.pi) + -(2 * Real.pi * k) = Real.pi / 2 := by ring
    simpa [mixedStrip, LinkChord.endAt, (vertexPoint_apply k).2, e]
      using tendsto_mixedLift_zero

/-- The arc on the torus turns by the half turn that the capping paths undo. -/
theorem hasKnotWord_mixedStrip :
    mixedStrip.HasKnotWord vertexNormal vertexCoord 0 (m := 0) (fun _ => 1) Fin.elim0 := by
  refine ⟨Nat.zero_le _, fun i => i.elim0, fun i => ?_⟩
  have h := hasArcClass_mixedStrip 0 ⟨0 + i, Nat.lt_succ_of_le (by omega)⟩ (by simp)
  rwa [neg_zero, show ((0, 0) : ℤ × ℤ) = 0 from rfl, ofAdd_zero] at h

end KnotContact

end
