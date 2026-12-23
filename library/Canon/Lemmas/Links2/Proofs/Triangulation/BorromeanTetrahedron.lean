import Canon.Bridge.Proofs.TuraevViro.BorromeanGluing
import Canon.Topology.Triangulation.Ideal

/-!
# The tetrahedra of the exterior of the Borromean rings

The exterior of the Borromean rings is glued from tetrahedra all of whose corners are cut
(`Knot.BorromeanIdeal.cutTetrahedron`).  They are the official truncated tetrahedra with every
corner to be truncated, and the other choices of corners give different sets.

## Main result

* `Published2.Links.BorromeanTetrahedron.cutTetrahedron_eq_iff`
-/

namespace Published2.Links.BorromeanTetrahedron

/-- The tetrahedron with cut corners of the Borromean rings is the official truncated tetrahedron
with the corners `T` to be truncated exactly when `T` holds for all four corners. -/
theorem cutTetrahedron_eq_iff (T : Fin 4 → Prop) :
    Knot.BorromeanIdeal.cutTetrahedron = truncatedTetrahedron T ↔ ∀ k, T k := by
  refine ⟨fun h k => ?_, fun h => congrArg _ (funext fun k => (eq_true (h k)).symm)⟩
  by_contra hk
  have hmem : (Pi.single k 1 : Fin 4 → ℝ) ∈ truncatedTetrahedron T :=
    ⟨single_mem_stdSimplex ℝ k, fun l hl => by
      rw [Pi.single_eq_of_ne fun hlk : l = k => hk (hlk ▸ hl)]
      norm_num⟩
  have := (h ▸ hmem : (Pi.single k 1 : Fin 4 → ℝ) ∈ Knot.BorromeanIdeal.cutTetrahedron).2 k trivial
  norm_num at this

end Published2.Links.BorromeanTetrahedron
