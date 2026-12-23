import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.SplitIfs

/-!
# The run of mutations along an oriented cycle

The palindromic list of mutations of an oriented cycle, and the arrows of the cycle that is left
when its last vertex is mutated.

## Main definitions

* `cycleNext`, `cycleArrows`: the oriented cycle on `0, …, N - 1`.
* `cycleRun`: the list of mutations.

## Main statements

* `cycleArrows_shrink`: leaving out the last vertex.
-/

namespace GarsideBaxter.DonaldsonThomas

variable {ι : Type*}

/-- The successor on the cycle with `N` vertices. -/
def cycleNext (N i : ℕ) : ℕ :=
  if i + 1 = N then 0 else i + 1

/-- The signed number of arrows from `i` to `j` on the oriented cycle with `N` vertices. -/
def cycleArrows (N i j : ℕ) : ℤ :=
  (if j = cycleNext N i then 1 else 0) - if i = cycleNext N j then 1 else 0

/-- The mutations along the cycle `v 0, …, v (n + 1)`: from the last vertex down to the third,
the first two, and back. -/
def cycleRun (v : ℕ → ι) : ℕ → List ι
  | 0 => [v 0, v 1]
  | n + 1 => v (n + 2) :: cycleRun v n ++ [v (n + 2)]

/-- The successor stays on the cycle. -/
theorem cycleNext_lt {N i : ℕ} (hi : i < N) : cycleNext N i < N := by
  unfold cycleNext
  split_ifs <;> omega

/-- The arrows from the last of at least three vertices. -/
theorem cycleArrows_last {n i : ℕ} (hi : i < n + 2) :
    cycleArrows (n + 3) (n + 2) i = (if i = 0 then 1 else 0) - if i = n + 1 then 1 else 0 := by
  simp only [cycleArrows, cycleNext]
  split_ifs <;> first | rfl | omega

/-- The arrows to the last of at least three vertices. -/
theorem cycleArrows_to_last {n i : ℕ} (hi : i < n + 2) :
    cycleArrows (n + 3) i (n + 2) = (if i = n + 1 then 1 else 0) - if i = 0 then 1 else 0 := by
  simp only [cycleArrows, cycleNext]
  split_ifs <;> first | rfl | omega

/-- Leaving out the last vertex of a cycle between the neighbours `n + 1` and `0`. -/
theorem cycleArrows_shrink {n i j : ℕ} (hi : i < n + 2) (hj : j < n + 2) :
    cycleArrows (n + 2) i j = cycleArrows (n + 3) i j +
      ((if i = n + 1 then 1 else 0) * (if j = 0 then 1 else 0) -
        (if i = 0 then 1 else 0) * if j = n + 1 then 1 else 0) := by
  simp only [cycleArrows, cycleNext]
  split_ifs <;> first | rfl | omega

/-- The image of the run along a cycle is the run along the image of the cycle. -/
theorem map_cycleRun {κ : Type*} (f : ι → κ) (v : ℕ → ι) :
    ∀ n, (cycleRun v n).map f = cycleRun (fun u => f (v u)) n
  | 0 => rfl
  | n + 1 => by simp [cycleRun, map_cycleRun f v n]

variable {v : ℕ → ι} {n : ℕ}

/-- The last vertex is none of the others. -/
theorem ne_last (hv : Set.InjOn v (Set.Iio (n + 3))) {i : ℕ} (hi : i < n + 2) :
    v i ≠ v (n + 2) := fun h =>
  absurd (hv (show i < n + 3 by omega) (show n + 2 < n + 3 by omega) h) (by omega)

end GarsideBaxter.DonaldsonThomas
