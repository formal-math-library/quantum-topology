/-
Relations between vertices with points marked in the manifold.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.PushVertex
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.PageRelation

/-!
# Following marked points

Generators of diagrams are compared by the points of the manifold through which they pass.  When
the strips of a page move with an isotopy of the manifold, so do these points.  A relation between
vertices with marked points *follows the marks* when it follows each page whose strips have the
marks as their middles, and the isotopies of the manifold, which carry the marks along.

## Main definitions

* `FurtherProofs.ContactClass.FollowsMarks R`: the relation `R` follows the marks.
-/

open FloerAnalysis HeegaardFloer

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {κ : Type*}

/-- The relation `R` between vertices with points marked in the manifold *follows the marks*: it is
symmetric and transitive, follows each page with the marks as the middles of its strips, and holds
for diffeomorphisms isotopic to the identity, which carry the marks along. -/
structure FollowsMarks (R : FloerVertex X f s → (κ → X.carrier) → FloerVertex X f s →
    (κ → X.carrier) → Prop) : Prop where
  symm : ∀ {n p n' p'}, R n p n' p' → R n' p' n p
  trans : ∀ {n p n' p' n'' p''}, R n p n' p' → R n' p' n'' p'' → R n p n'' p''
  followsPage : ∀ {Q : Set X.carrier} {G : κ → ℂ → X.carrier},
    FollowsPage Q G fun n n' => R n (fun k => G k (1 / 2)) n' fun k => G k (1 / 2)
  push : ∀ (n p) (d : BasedDiffeomorphism X X) (hs : d.PushesForward s s), d.IsIsotopicToId →
    R n p (n.push d hs) (d.toDiffeomorph ∘ p)

end FurtherProofs.ContactClass
