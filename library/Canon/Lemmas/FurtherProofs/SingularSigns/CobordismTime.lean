/-
The time on a cobordism of singular instanton homology.
-/
import Canon.InstantonFloer.CobordismSign
import Canon.Lemmas.TopologicalTheories.Excision.SobolevEnds

/-!
# The time on a cobordism

The time on the two half cylinders of a cobordism with data of singular instanton homology is a
function on the whole cobordism, which is `0` between the ends.

## Main definition

* `FarTopology.Excision.CobordismData.time`: the time.

## Main results

* `FarTopology.Excision.CobordismData.time_left`,
  `FarTopology.Excision.CobordismData.time_right`: the time on the ends.
* `FarTopology.Excision.CobordismData.switch_eq`: the switch of a cobordism by its time.
-/

open Set SingularInstanton

noncomputable section

namespace FarTopology.Excision

namespace CobordismData

/-- The time on a cobordism: it is `0` between the ends. -/
def time {M M' W : Type*} (left : ℝ × M → W) (right : ℝ × M' → W) (w : W) : ℝ :=
  endTime left (Iio (-1)) w + endTime right (Ioi 1) w

section Ends

variable {M M' W : Type} {left : ℝ × M → W} {right : ℝ × M' → W}
  (h : Disjoint (left '' (Iio (-1) ×ˢ univ)) (right '' (Ioi 1 ×ˢ univ)))
include h

theorem time_left (hl : InjOn left (Iio (-1) ×ˢ univ)) {t : ℝ} (ht : t ≤ -2) (y : M) :
    time left right (left (t, y)) = t := by
  have ht' : t ∈ Iio (-1 : ℝ) := ht.trans_lt (by norm_num)
  have h1 : left (t, y) ∉ right '' (Ioi 1 ×ˢ univ) :=
    disjoint_left.1 h (mem_image_of_mem _ ⟨ht', mem_univ y⟩)
  rw [time, endTime_collar hl ht', endTime_of_notMem h1, Real.smoothTransition.one_of_one_le,
    mul_one, add_zero]
  rw [abs_of_neg (by linarith)]
  linarith

theorem time_right (hr : InjOn right (Ioi 1 ×ˢ univ)) {t : ℝ} (ht : 2 ≤ t) (y : M') :
    time left right (right (t, y)) = t := by
  have ht' : t ∈ Ioi (1 : ℝ) := (by norm_num : (1 : ℝ) < 2).trans_le ht
  have h1 : right (t, y) ∉ left '' (Iio (-1) ×ˢ univ) :=
    disjoint_right.1 h (mem_image_of_mem _ ⟨ht', mem_univ y⟩)
  rw [time, endTime_collar hr ht', endTime_of_notMem h1, Real.smoothTransition.one_of_one_le,
    mul_one, zero_add]
  rw [abs_of_pos (by linarith)]
  linarith

end Ends

/-- The switch by the time. -/
theorem switch_eq {X X' : TwistedLink} {W : Type} {left : ℝ × X.Y → W} {right : ℝ × X'.Y → W}
    (T r : ℝ) (w : W) : switch (left := left) (right := right) T r w =
      endTransition (time left right w + T * (1 - 2 * r)) := rfl

end CobordismData

end FarTopology.Excision
