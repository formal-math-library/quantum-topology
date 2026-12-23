/-
The ends of the components of a fixed stable map.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Components
import Canon.Lemmas.GromovWitten.FixedMaps.LineExistence

/-!
# The ends of the components of a fixed stable map

A stable map that the circle fixes contracts a component to `0` or `∞`, or has exactly one point
over each of them there, as `z ↦ z ^ k` does.

## Main results

* `GromovWitten.FixedMaps.StableMap.hasEnds`.
-/

open Function Set OnePoint

namespace GromovWitten.FixedMaps.StableMap

variable {g n d : ℕ} {f : StableMap g n d}

/-- Every component of a fixed stable map is contracted to `0` or `∞`, or has exactly one point over
each of them. -/
theorem hasEnds (hf : f.toModuli ∈ fixedLocus g n d) : HasEnds f.toFun := fun y => by
  by_cases hy : ∀ x ∈ connectedComponent y, f.toFun x = f.toFun y
  · refine Or.inl ?_
    rcases toFun_eq_of_contracted hf hy with h | h
    · exact ⟨true, fun x hx => (hy x hx).trans h⟩
    · exact ⟨false, fun x hx => (hy x hx).trans h⟩
  · push Not at hy
    obtain ⟨k, hk, j, -, hj, hr, hjf⟩ := exists_cover hf hy
    refine Or.inr fun b => ⟨j (framePole b), ⟨hr.le (mem_range_self _), ?_⟩, fun x ⟨hx, hxb⟩ => ?_⟩
    · rw [hjf]
      cases b <;> simp [framePole, hk.ne']
    · obtain ⟨q, rfl⟩ := hr.ge hx
      rw [hjf] at hxb
      refine congrArg j ?_
      cases b <;> induction q using OnePoint.rec <;> simp_all [framePole]

end GromovWitten.FixedMaps.StableMap
