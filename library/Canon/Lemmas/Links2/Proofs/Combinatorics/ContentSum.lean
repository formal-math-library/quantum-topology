import Canon.Combinatorics.Young.ContentSum
import Canon.Lemmas.Hecke.Seminormal.TorusBundle

/-!
# The content sum of a Young diagram

The proofs on torus bundles of projections in the Hecke algebra use the sum of the contents of a
Young diagram, `HeckeAlgebraB.ContentRep.contentSum`.  It is the official `YoungDiagram.contentSum`.
-/

namespace Published2.Links.Combinatorics

/-- For every Young diagram the sum of the contents of the cells that the proofs use is the official
content sum. -/
theorem contentSum_eq (μ : YoungDiagram) :
    HeckeAlgebraB.ContentRep.contentSum μ = μ.contentSum := rfl

end Published2.Links.Combinatorics
