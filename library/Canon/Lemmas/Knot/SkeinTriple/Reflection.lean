/-
The reflection of the standard crossing in the plane of height zero.
-/
import Canon.Knot.SkeinTriple
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.Kauffman.StandardCrossingBasic

/-!
# The reflection of the standard crossing in the plane of height zero

The reflection `Knot.mirrorMap` of `ℝ³` in the plane `z = 0` exchanges the standard crossing
(`Knot.crossingArcs`) with the crossing with the other strand on top
(`Skein.KauffmanSphere.oppositeArcs`), and fixes the points of the standard crossing outside the
box of half-side `5/2`, which lie in the plane `z = 0`.

## Main results

* `Knot.mirrorMap_mem_oppositeArcs`, `Knot.mirrorMap_mem_crossingArcs`: the reflection
  exchanges the two crossings.
* `Knot.mirrorMap_eq_self_of_notMem_crossBox`: outside the box the standard crossing is fixed.
-/

open Set Skein Skein.KauffmanSphere

namespace Knot

/-- The reflection in the plane `z = 0` carries the standard crossing to the crossing with the
other strand on top. -/
theorem mirrorMap_mem_oppositeArcs {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ crossingArcs) :
    mirrorMap p ∈ oppositeArcs := by
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by simpa [mirrorMap_apply] using h1, by simp [mirrorMap_apply, h2]⟩
  · exact Or.inr ⟨by simpa [mirrorMap_apply] using h1, by simp [mirrorMap_apply, h2]⟩

/-- The reflection in the plane `z = 0` carries the crossing with the other strand on top to the
standard crossing. -/
theorem mirrorMap_mem_crossingArcs {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ oppositeArcs) :
    mirrorMap p ∈ crossingArcs := by
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by simpa [mirrorMap_apply] using h1, by simp [mirrorMap_apply, h2]⟩
  · exact Or.inr ⟨by simpa [mirrorMap_apply] using h1, by simp [mirrorMap_apply, h2]⟩

/-- Outside the box the standard crossing lies in the plane `z = 0`: its points are fixed by the
reflection. -/
theorem mirrorMap_eq_self_of_notMem_crossBox {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ crossingArcs) (hb : p ∉ crossBox) : mirrorMap p = p := by
  have h2 : p 2 = 0 := by
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases h : 1 ≤ |p 0|
      · rw [h2, hill_of_one_le h]
      · refine absurd (fun k => ?_) hb
        have hh := abs_hill_le (p 0)
        fin_cases k
        · show |p 0| ≤ 5 / 2
          linarith
        · show |p 1| ≤ 5 / 2
          rw [h1, abs_zero]
          norm_num
        · show |p 2| ≤ 5 / 2
          rw [h2]
          linarith
    · by_cases h : 1 ≤ |p 1|
      · rw [h2, hill_of_one_le h, neg_zero]
      · refine absurd (fun k => ?_) hb
        have hh := abs_hill_le (p 1)
        fin_cases k
        · show |p 0| ≤ 5 / 2
          rw [h1, abs_zero]
          norm_num
        · show |p 1| ≤ 5 / 2
          linarith
        · show |p 2| ≤ 5 / 2
          rw [h2, abs_neg]
          linarith
  ext k
  fin_cases k <;> simp [mirrorMap_apply, h2]

end Knot
