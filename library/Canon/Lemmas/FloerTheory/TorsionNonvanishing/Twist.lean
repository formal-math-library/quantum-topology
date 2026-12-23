/-
The order of winding of the circles of a frame and the turn points of the first directions.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Frame

/-!
# The first wound circles

The circles are wound in the order of their indices.  With the first `s` wound, the classes are
weighted at the left and the right turn point of each.

## Main definitions

* `FloerTheory.TorsionNonvanishing.firstIndices`: the first `s` indices.
* `FloerTheory.TorsionNonvanishing.WindFrame.leftPoints`, `rightPoints`, `twistPoints`: their turn
  points, in the order of `FloerTheory.TorsionNonvanishing.turnUnits`.

## Main results

* `FloerTheory.TorsionNonvanishing.firstIndices_succ_erase`: the step takes the last index away.
-/

open Set Function

noncomputable section

namespace FloerTheory.TorsionNonvanishing

/-- The first `s` of `k` indices. -/
def firstIndices (k s : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun i => i.val < s

theorem mem_firstIndices {k s : ℕ} {i : Fin k} : i ∈ firstIndices k s ↔ i.val < s := by
  simp [firstIndices]

/-- All indices are the first `k`. -/
theorem firstIndices_self (k : ℕ) : firstIndices k k = Finset.univ := by
  simp [firstIndices]

/-- No index is among the first `0`. -/
theorem firstIndices_zero (k : ℕ) : firstIndices k 0 = ∅ := by
  simp [firstIndices]

/-- One more index. -/
theorem firstIndices_succ {k s : ℕ} (hs : s < k) :
    firstIndices k (s + 1) = insert ⟨s, hs⟩ (firstIndices k s) := by
  ext i
  simp only [mem_firstIndices, Finset.mem_insert, Fin.ext_iff]
  omega

/-- The new index taken away. -/
theorem firstIndices_succ_erase {k s : ℕ} (hs : s < k) :
    (firstIndices k (s + 1)).erase ⟨s, hs⟩ = firstIndices k s := by
  rw [firstIndices_succ hs, Finset.erase_insert (by simp [mem_firstIndices])]

namespace WindFrame

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {d k : ℕ} (F : WindFrame X d k)

/-- The left turn points of the first `s` directions. -/
def leftPoints {s : ℕ} (hs : s ≤ k) : Fin s → X :=
  fun i => F.turnLeft (Fin.castLE hs i)

/-- The right turn points of the first `s` directions. -/
def rightPoints {s : ℕ} (hs : s ≤ k) : Fin s → X :=
  fun i => F.turnRight (Fin.castLE hs i)

/-- The turn points of the first `s` directions, left ones first. -/
def twistPoints {s : ℕ} (hs : s ≤ k) : Fin (s + s) → X :=
  Fin.append (F.leftPoints hs) (F.rightPoints hs)

end WindFrame

end FloerTheory.TorsionNonvanishing

end
