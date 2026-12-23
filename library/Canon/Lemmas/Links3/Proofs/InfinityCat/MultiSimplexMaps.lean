import Canon.Other.Proofs.HigherCategory.Morita.Composite
import Canon.Published3.InfinityCat.MultiSimplexMaps

/-!
# Active and cellular maps of multi-simplices

The two forms of each class of maps agree.

## Main results

* `Published3.Links.MultiSimplexMaps.isActive_iff`
* `Published3.Links.MultiSimplexMaps.isCellular_iff`
-/

namespace Published3.Links.MultiSimplexMaps

open CategoryTheory

variable {n : ℕ} {k l : Canon.MultiSimplex n} (g : k ⟶ l)

/-- The active maps. -/
theorem isActive_iff : Canon.MultiSimplex.IsActive g ↔ Published3.MultiSimplex.active n g :=
  Iff.rfl

/-- The cellular maps. -/
theorem isCellular_iff : Canon.MultiSimplex.IsCellular g ↔ Published3.MultiSimplex.cellular n g :=
  Iff.rfl

end Published3.Links.MultiSimplexMaps
