import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.UnitInterval

/-!
# The loop of the circle

The circle `ℝ / ℤ` as a graph with one vertex and one edge: the vertex is the class of `0`, and
the edge is the loop that goes once around the circle, the time `t` going to the class of `t`.

## Main definitions

* `FockGoncharov.circleLoop`: the loop of `ℝ / ℤ` going once around.

## Main results

* `FockGoncharov.circleLoop_eq_circleLoop`: a point that the loop reaches at a time other than
  its two ends is reached only then.
* `FockGoncharov.circleLoop_surjective`: the loop covers the circle.
* `FockGoncharov.ncard_circleLoop_end`: both ends of the loop lie at the vertex.
-/

open scoped unitInterval

noncomputable section

namespace FockGoncharov

/-- The loop of the circle `ℝ / ℤ` that goes once around: the time `t` goes to the class of
`t`. -/
def circleLoop : C(I, UnitAddCircle) :=
  ⟨fun t => ((t : ℝ) : UnitAddCircle), (AddCircle.continuous_mk' (1 : ℝ)).comp
    continuous_subtype_val⟩

/-- The loop of the circle `ℝ / ℤ` sends the time `t` to the class of `t`. -/
@[simp]
theorem circleLoop_apply (t : I) : circleLoop t = ((t : ℝ) : UnitAddCircle) :=
  rfl

/-- The loop of the circle `ℝ / ℤ` starts at the class of `0`. -/
theorem circleLoop_zero : circleLoop 0 = 0 := by
  simp

/-- The loop of the circle `ℝ / ℤ` ends at the class of `0`. -/
theorem circleLoop_one : circleLoop 1 = 0 := by
  have h : circleLoop 1 = ((1 : ℝ) : UnitAddCircle) := rfl
  rw [h]
  exact AddCircle.coe_period (1 : ℝ)

/-- A point that the loop reaches at a time other than its two ends is reached only then. -/
theorem circleLoop_eq_circleLoop {s t : I} (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (h : circleLoop s = circleLoop t) : s = t := by
  have h' : (((s : ℝ) - (t : ℝ) : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, ← circleLoop_apply, ← circleLoop_apply, h, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at h'
  obtain ⟨n, hn⟩ := h'
  rw [zsmul_eq_mul, mul_one] at hn
  have hs0' : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 fun h0 => hs0 (Subtype.ext h0.symm)
  have hs1' : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun h1 => hs1 (Subtype.ext h1)
  have h1 : (-1 : ℝ) < n := by rw [hn]; linarith [t.2.2]
  have h2 : (n : ℝ) < 1 := by rw [hn]; linarith [t.2.1]
  have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
  have h2' : n < (1 : ℤ) := by exact_mod_cast h2
  have hn0 : n = 0 := by omega
  rw [hn0, Int.cast_zero] at hn
  exact Subtype.ext (by linarith)

/-- The loop covers the circle. -/
theorem circleLoop_surjective : Function.Surjective circleLoop := by
  intro x
  have hx : x ∈ ((↑) '' Set.Icc (0 : ℝ) (0 + 1) : Set UnitAddCircle) := by
    rw [AddCircle.coe_image_Icc_eq]
    exact Set.mem_univ x
  obtain ⟨t, ht, rfl⟩ := hx
  exact ⟨⟨t, ht.1, by simpa using ht.2⟩, rfl⟩

/-- Both ends of the loop lie at the class of `0`. -/
theorem ncard_circleLoop_end :
    {p : Unit × Bool | circleLoop (cond p.2 1 0) = 0}.ncard = 2 := by
  have h : {p : Unit × Bool | circleLoop (cond p.2 1 0) = 0} = Set.univ := by
    ext ⟨_, b⟩
    cases b <;> simp
  rw [h, Set.ncard_univ]
  simp

end FockGoncharov

end
