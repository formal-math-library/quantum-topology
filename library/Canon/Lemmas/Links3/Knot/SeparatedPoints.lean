/-
Split links by spheres that separate two of their points.
-/
import Canon.Published2.SplittingSphere
import Canon.Published3.Knot.SplitLink

/-!
# Split links

`Published3.isSplitLink_iff_areSeparated`: a link is split when a sphere separates two of its points
from each other.
-/

namespace Published3

/-- A link is split exactly when a 2-sphere in its complement separates two of its points from each
other. -/
theorem isSplitLink_iff_areSeparated {M : Type*} [TopologicalSpace M] (L : Set M) :
    IsSplitLink L ↔
      ∃ x ∈ L, ∃ y ∈ L, Published2.SplittingSphere.AreSeparated L {x} {y} := by
  simp only [IsSplitLink, Published2.SplittingSphere.AreSeparated, Set.mem_singleton_iff, forall_eq,
    disjoint_comm (a := L)]
  exact ⟨fun ⟨c, hc, h, x, hx, y, hy, hxy⟩ => ⟨x, hx, y, hy, c, hc, h, hxy⟩,
    fun ⟨x, hx, y, hy, c, hc, h, hxy⟩ => ⟨c, hc, h, x, hx, y, hy, hxy⟩⟩

end Published3
