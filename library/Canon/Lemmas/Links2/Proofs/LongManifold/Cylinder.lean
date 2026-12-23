/-
Families of long manifolds that are cylinders near a level.
-/
import Canon.Lemmas.CobordismProgram.LongManifold.Cylinder
import Canon.Published2.LongManifold.Cuts

/-!
# Families of long manifolds that are cylinders near a level

In the proofs a family is a cylinder near a level if, near the level, it contains a tangent vector
exactly when it contains its translate at the level.  Officially it is invariant under all
translations in time that stay near the level.  The two conditions agree, with the same margin.

## Main result

* `Published2.Links.LongManifold.isCylindricalAt_iff`
-/

open CobordismProgram CobordismProgram.LongManifold HigherBord

namespace Published2.Links.LongManifold

variable {X F : Type} {E : X → Type} {l : ℕ}

/-- **Cylinders near a level.**  A family of long manifolds is a cylinder near a level in the proofs
exactly when it is one officially. -/
theorem isCylindricalAt_iff {G : Set (GraphInf F E 1 l)} {a : ExtSimplex l → ℝ} :
    IsCylindricalAt G a ↔ Published2.LongManifold.IsCylindricalAt G a := by
  refine exists_congr fun ε => and_congr_right fun _ => and_congr_right fun hε =>
    ⟨fun h z hz hza c hc => ?_, fun h z hza => ?_⟩
  · rw [graphTranslate_eq_setTime]
    exact (h (setTime _ z) hc).2 ((h z hza).1 hz)
  · have h0 : |a (graphParam z) - a (graphParam z)| < ε (graphParam z) := by simpa using hε _
    constructor
    · intro hz
      have h1 := h z hz hza (a (graphParam z) - graphTime z)
      rw [graphTranslate_eq_setTime, add_sub_cancel] at h1
      exact h1 h0
    · intro hz
      have h1 := h _ hz h0 (graphTime z - a (graphParam z))
      rw [graphTranslate_eq_setTime, graphTime_setTime, add_sub_cancel, setTime_setTime,
        setTime_self] at h1
      exact h1 hza

end Published2.Links.LongManifold
