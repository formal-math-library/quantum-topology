/-
Relations between vertices that follow a page.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.PushVertex
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.FreePage
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.Proofs.GoodEdge

/-!
# Relations that follow a page

Vertices with a common free page are joined by moves on one surface, by diffeomorphisms that fix the
middles of the strips, and by stabilisations with long necks off the page.  A relation between the
vertices of a based manifold *follows* the page when it holds along these steps.

## Main definitions

* `FurtherProofs.ContactClass.FollowsPage Q G R`: the relation `R` follows the page.
-/

open FloerAnalysis HeegaardFloer FurtherProofs.FloerNaturality

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {κ : Type*}

/-- The relation `R` between vertices *follows the free page* `Q` with the strips `G`: it is
symmetric and transitive, holds for vertices on one surface that have this page and for images under
diffeomorphisms isotopic to the identity that fix the middles of the strips, and leads from each
disc with long necks to vertices that have the page to some vertex at their ends. -/
structure FollowsPage (Q : Set X.carrier) (G : κ → ℂ → X.carrier)
    (R : FloerVertex X f s → FloerVertex X f s → Prop) : Prop where
  symm : ∀ {n n'}, R n n' → R n' n
  trans : ∀ {n n' n''}, R n n' → R n' n'' → R n n''
  surface : ∀ {n n'}, HasFreePage n.diagram Q G → HasFreePage n'.diagram Q G →
    n'.diagram.lowerBody = n.diagram.lowerBody → R n n'
  diffeomorphism : ∀ {n} {d : BasedDiffeomorphism X X} (hs : d.PushesForward s s),
    d.IsIsotopicToId → (∀ k, d.toDiffeomorph (G k (1 / 2)) = G k (1 / 2)) → R n (n.push d hs)
  stabilisation : ∀ {n : FloerVertex X f s} {z : OpenPartialHomeomorph n.diagram.Surface ℂ}
    {P : FloerVertex X f s → Prop}, HasFreePage n.diagram Q G →
      (∀ n', P n' → HasFreePage n'.diagram Q G) → HasLongNecks n z P → ∃ n', P n' ∧ R n n'

end FurtherProofs.ContactClass
