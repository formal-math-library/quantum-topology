/-
The plus homology of a pointed diagram: two versions.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.PlusChain

/-!
# The plus homology of a pointed diagram

The proof that all admissible diagrams of a three-manifold compute one plus group writes the group
for a pointed Heegaard diagram, one of its basepoints and a path of almost complex structures.
It is the official Heegaard Floer homology of the flavour `+` for the two families of circles, that
basepoint and all generators.  For a diagram of a three-manifold with analytic data it is the
official group of the diagram.

## Main results

* `Published3.Links.plusHomology_eq_floerHomology`: for every pointed diagram.
* `Published3.Links.plusHomology_pointed_eq_homology`: for a diagram of a three-manifold.
-/

noncomputable section

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis Set

namespace Published3.Links

/-- **The plus homology** of a pointed diagram is the Heegaard Floer homology of flavour `+` of its
circles and of the chosen basepoint, on all generators. -/
theorem plusHomology_eq_floerHomology (D : PointedDiagram) (m : Fin D.k)
    (J : FlavourLevels.PlusPath D) :
    FlavourLevels.plusHomology D m J =
      floerHomology (range ∘ D.lower) (range ∘ D.upper) (D.w m) J .plus univ :=
  rfl

/-- For a diagram of a three-manifold with analytic data the plus homology of the underlying
pointed diagram is the official group of the diagram, of flavour `+`. -/
theorem plusHomology_pointed_eq_homology {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (E : AnalyticDiagram o) (hd : 0 < E.genus + 1 - 1)
    (J : E.StructurePath) :
    FlavourLevels.plusHomology (AnalyticBridge.pointed E hd) 0 J = E.homology J .plus univ :=
  FlavourLevels.plusHomology_pointed E hd J

end Published3.Links
