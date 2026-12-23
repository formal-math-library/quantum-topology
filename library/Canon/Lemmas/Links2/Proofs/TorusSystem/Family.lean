/-
Families of incompressible tori in the proofs.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Tori.TorusFamily
import Canon.Published2.TorusSystem

/-!
# Families of tori

The families of tori along which the proofs cut a 3-manifold are the systems of incompressible tori
of the official notion.

## Main results

* `Published2.Links.TorusSystem.isTorusFamily_iff`.
-/

namespace Published2.Links.TorusSystem

/-- **Families of tori.**  For every family of subsets of every space, the family is one of
finitely many disjoint two-sided incompressible tori in the sense of the proofs exactly when it is
a system of incompressible tori in the official sense. -/
theorem isTorusFamily_iff {M : Type*} [TopologicalSpace M] (𝒯 : Set (Set M)) :
    LowDimensionalTopology.Tower.IsTorusFamily 𝒯 ↔ Published2.TorusSystem.IsTorusSystem 𝒯 :=
  Iff.rfl

end Published2.Links.TorusSystem
